// SPDX-License-Identifier: Apache-2.0
//! E2E Profile 1 framing, header checks, and protect/verify entry points.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Profile` (`Kind`, `headerSize`, `stored`,
//! `responseTuple`, `methodOK`, `integrity`, `classifyID`, `verifySerialized`, `stamp`,
//! `echoes`, `originHeader`, `checkResponseFields`, `replyHeader`).

use crate::checksum::{
    encode_u16_big_endian, encode_u32_big_endian, encode_u48_big_endian, encode_u64_big_endian,
    encode_u80_big_endian, read_big_endian_field, Crc64Xz,
};
use crate::data_id::{write_slice, DataId};
use crate::replay::{SequenceStamp, COUNTER_BOUND, INCARNATION_BOUND};

/// Largest outer frame extent (`u32::MAX`), widened to `u128` for the overflow check.
///
/// Spelled as a literal for the same reason as `checksum::U64_ALL_ONES`.
const MAX_EXTENT: u128 = 0xffff_ffff;

/// Route-selected E2E Profile 1 frame header layout (`Wires.E2E.Kind`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum FrameKind {
    /// Publish or notification header (32 bytes, CRC at offsets `24..32`).
    Topic,
    /// RPC request header (48 bytes, CRC at offsets `40..48`).
    Request,
    /// RPC response header (48 bytes, CRC at offsets `40..48`).
    Response,
}

impl FrameKind {
    /// Total header length in octets including the eight stored CRC octets (`E2E.headerSize`).
    #[must_use]
    #[inline]
    pub fn header_size(self) -> usize {
        match self {
            FrameKind::Topic => 32,
            FrameKind::Request | FrameKind::Response => 48,
        }
    }

    /// Byte offset of the stored 8-byte CRC-64/XZ field (`headerSize - 8`).
    #[must_use]
    #[inline]
    pub fn crc_offset(self) -> usize {
        match self {
            FrameKind::Topic => 24,
            FrameKind::Request | FrameKind::Response => 40,
        }
    }
}

/// Named Profile 1 verification and framing error taxonomy (`E2E.Fault` / `E2E.SendError`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum E2eError {
    /// Bad framing, length, method fields, response tuple, or CRC-64/XZ mismatch.
    Corrupt,
    /// Wire numerical Data-ID absent from the declared sender set.
    UndeclaredId,
    /// Declared wire numerical Data-ID disagrees with the expected source ID.
    IdentityMismatch,
    /// Outer frame length (`header + payload`) exceeds `u32::MAX`.
    ExtentOverflow,
    /// Sequence counter exceeds the 48-bit wire bound (`>= 2^48`).
    CounterOutOfRange,
    /// Start timestamp exceeds the 48-bit wire bound (`>= 2^48`).
    StartOutOfRange,
    /// Echoed incarnation exceeds the 80-bit wire bound (`>= 2^80`).
    IncarnationOutOfRange,
    /// Response result octet outside `0..=3`.
    InvalidResultCode,
    /// Response status field illegal for the result row.
    InvalidStatusCode,
    /// Response refusal-kind octet illegal for the result row.
    InvalidRefusalCode,
}

/// Sealed E2E Profile 1 wire header (`32` bytes for topics, `48` bytes for RPC frames).
///
/// Constructed solely by [`E2eProfile1::protect_origin`] and [`E2eProfile1::protect_reply`].
/// Storing the sealed [`FrameKind`] guarantees `byte_len() in {32, 48}` by type; trailing
/// storage bytes past `32` are zero-padded for [`FrameKind::Topic`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ProtectedHeader {
    raw_octets: [u8; 48],
    header_kind: FrameKind,
}

impl ProtectedHeader {
    /// Route frame kind for which this header was sealed.
    #[must_use = "use the sealed header frame kind"]
    #[inline]
    pub fn frame_kind(&self) -> FrameKind {
        self.header_kind
    }

    /// Active wire header byte length (`32` for [`FrameKind::Topic`], `48` for RPC).
    #[must_use]
    #[inline]
    pub fn byte_len(&self) -> usize {
        self.header_kind.header_size()
    }

    /// Borrow the active wire header octets without copying.
    #[must_use]
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self.raw_octets.get(..self.header_kind.header_size()) {
            Some(slice) => slice,
            None => &[],
        }
    }

    /// Read the big-endian 32-bit Data-ID at offsets `0..4`.
    #[must_use = "use the decoded DataId"]
    #[inline]
    pub fn data_id(&self) -> DataId {
        DataId::new(read_big_endian_field(&self.raw_octets, 0, 4) as u32)
    }

    /// Read the big-endian 32-bit declared frame extent at offsets `4..8`.
    #[must_use]
    #[inline]
    pub fn declared_extent(&self) -> u32 {
        read_big_endian_field(&self.raw_octets, 4, 4) as u32
    }

    /// Extract the 48-bit counter and 80-bit incarnation stamp at offsets `8..24`.
    #[must_use = "use the extracted sequence stamp"]
    #[inline]
    pub fn stamp(&self) -> SequenceStamp {
        E2eProfile1::extract_stamp(&self.raw_octets)
    }

    /// Read the stored 64-bit CRC-64/XZ field at the header's sealed [`FrameKind`] offset.
    #[must_use]
    #[inline]
    pub fn stored_crc(&self) -> u64 {
        E2eProfile1::stored_crc(self.header_kind, &self.raw_octets)
    }
}

/// Unvalidated RPC request expectation checked by [`E2eProfile1::echoes_request`] (`E2E.Call`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ReplyExpectation {
    /// Originating client Data-ID echoed at offsets `24..28`.
    pub client_id: DataId,
    /// Stamp of the originating request echoed at offsets `8..24`.
    pub sent_stamp: SequenceStamp,
    /// Lossless signed 32-bit effective outer `commstatus` (absence is `0`).
    pub outer_commstatus: i32,
}

/// Unvalidated inputs for constructing a Profile 1 RPC response header (`E2E.Reply`),
/// validated by [`E2eProfile1::protect_reply`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ReplyDescriptor {
    /// Server method Data-ID at offsets `0..4`.
    pub server_id: DataId,
    /// Echoed client source Data-ID at offsets `24..28`.
    pub client_id: DataId,
    /// Echoed request stamp at offsets `8..24`.
    pub sent_stamp: SequenceStamp,
    /// Response result octet at offset `29`.
    pub result_code: u8,
    /// Response status field at offsets `30..32`.
    pub status_code: u16,
    /// Response refusal-kind octet at offset `32`.
    pub refusal_code: u8,
}

/// Stateless entry-point namespace for E2E Profile 1 framing, verification, and protection.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct E2eProfile1;

fn contains_data_id(declared: &[DataId], target: DataId) -> bool {
    let mut idx: usize = 0;
    while let Some(entry) = declared.get(idx) {
        if entry.raw == target.raw {
            return true;
        }
        idx = idx.saturating_add(1);
    }
    false
}

#[inline(always)]
fn header_crc(octets: &[u8; 48], front_len: usize, payload: &[u8]) -> u64 {
    let slice: &[u8] = octets;
    match slice.get(..front_len) {
        Some(front) => Crc64Xz::compute_pair(front, payload),
        None => 0,
    }
}

/// Seal `header` in place: store the big-endian CRC-64/XZ of its covered octets and `payload`
/// at the CRC offset of its frame kind (`E2E` CRC field).
///
/// The header is built and sealed in one `ProtectedHeader` value, so returning it is a copy of
/// equal size that LLVM elides; with every helper inlined no `memcpy` is linked.
#[inline(always)]
fn seal_header(header: &mut ProtectedHeader, payload: &[u8]) {
    let front_len = header.header_kind.crc_offset();
    let tag = encode_u64_big_endian(header_crc(&header.raw_octets, front_len, payload));
    write_slice(&mut header.raw_octets, front_len, &tag);
}

impl E2eProfile1 {
    /// Read the stored CRC-64/XZ field from the last eight octets of the header (`E2E.stored`).
    #[must_use]
    #[inline]
    pub fn stored_crc(kind: FrameKind, frame: &[u8]) -> u64 {
        read_big_endian_field(frame, kind.crc_offset(), 8) as u64
    }

    /// Extract the counter (`8..14`) and incarnation (`14..24`) stamp (`E2E.stamp`).
    #[must_use = "use the extracted sequence stamp"]
    #[inline]
    pub fn extract_stamp(frame: &[u8]) -> SequenceStamp {
        SequenceStamp::new(
            read_big_endian_field(frame, 8, 6) as u64,
            read_big_endian_field(frame, 14, 10),
        )
    }

    /// Check the four legal response `(result, status, refusal)` rows (`E2E.responseTuple`).
    #[must_use]
    pub fn is_valid_response_tuple(
        result_code: u128,
        status_code: u128,
        refusal_code: u128,
    ) -> bool {
        match result_code {
            0 => status_code == 0 && refusal_code == 0,
            1 => 1 <= status_code && status_code <= 16 && refusal_code == 0,
            2 | 3 => status_code == 10 && 1 <= refusal_code && refusal_code <= 7,
            _ => false,
        }
    }

    /// Validate response `(result, status, refusal)` components individually by name
    /// (`E2E.checkResponseFields`).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::{E2eError, E2eProfile1};
    ///
    /// assert!(E2eProfile1::check_response_fields(0, 0, 0).is_ok());
    /// assert!(E2eProfile1::check_response_fields(1, 16, 0).is_ok());
    /// assert!(E2eProfile1::check_response_fields(2, 10, 7).is_ok());
    /// assert!(matches!(E2eProfile1::check_response_fields(1, 17, 0), Err(E2eError::InvalidStatusCode)));
    /// assert!(matches!(E2eProfile1::check_response_fields(3, 10, 0), Err(E2eError::InvalidRefusalCode)));
    /// assert!(matches!(E2eProfile1::check_response_fields(4, 0, 0), Err(E2eError::InvalidResultCode)));
    /// ```
    #[must_use = "handle the response field validation result"]
    pub fn check_response_fields(
        result_code: u8,
        status_code: u16,
        refusal_code: u8,
    ) -> Result<(), E2eError> {
        // Unknown result octets first: the `match` then has two constant arms (`0`, `1`) and a
        // default (`2 | 3`), so no target gets a jump table.
        if result_code > 3 {
            return Err(E2eError::InvalidResultCode);
        }
        match result_code {
            0 if status_code != 0 => Err(E2eError::InvalidStatusCode),
            0 if refusal_code != 0 => Err(E2eError::InvalidRefusalCode),
            0 => Ok(()),
            1 if !(1 <= status_code && status_code <= 16) => Err(E2eError::InvalidStatusCode),
            1 if refusal_code != 0 => Err(E2eError::InvalidRefusalCode),
            1 => Ok(()),
            _ if status_code != 10 => Err(E2eError::InvalidStatusCode),
            _ if !(1 <= refusal_code && refusal_code <= 7) => Err(E2eError::InvalidRefusalCode),
            _ => Ok(()),
        }
    }

    /// Check route-specific method header fields and reserved zero bytes (`E2E.methodOK`).
    #[must_use]
    pub fn check_method_fields(kind: FrameKind, frame: &[u8]) -> bool {
        match kind {
            FrameKind::Topic => true,
            FrameKind::Request => {
                read_big_endian_field(frame, 24, 4) == read_big_endian_field(frame, 0, 4)
                    && read_big_endian_field(frame, 28, 1) == 2
                    && read_big_endian_field(frame, 29, 11) == 0
            }
            FrameKind::Response => {
                read_big_endian_field(frame, 28, 1) == 3
                    && read_big_endian_field(frame, 33, 7) == 0
                    && Self::is_valid_response_tuple(
                        read_big_endian_field(frame, 29, 1),
                        read_big_endian_field(frame, 30, 2),
                        read_big_endian_field(frame, 32, 1),
                    )
            }
        }
    }

    /// Common integrity gate: length, declared extent, method fields, composition row, and CRC
    /// (`E2E.integrity`).
    #[must_use]
    pub fn check_integrity(kind: FrameKind, frame: &[u8], payload: &[u8], row_valid: bool) -> bool {
        if frame.len() < kind.header_size()
            || read_big_endian_field(frame, 4, 4) != frame.len() as u128
            || !Self::check_method_fields(kind, frame)
            || !row_valid
        {
            return false;
        }
        match frame.get(..kind.crc_offset()) {
            Some(covered_header) => {
                Crc64Xz::compute_pair(covered_header, payload) == Self::stored_crc(kind, frame)
            }
            None => false,
        }
    }

    /// Classify numerical wire identity after framing and CRC verification (`E2E.classifyID`).
    #[must_use = "handle the numerical identity classification result"]
    pub fn classify_id(
        expected: DataId,
        declared: &[DataId],
        wire_id: DataId,
    ) -> Result<(), E2eError> {
        if !contains_data_id(declared, wire_id) {
            Err(E2eError::UndeclaredId)
        } else if wire_id.raw != expected.raw {
            Err(E2eError::IdentityMismatch)
        } else {
            Ok(())
        }
    }

    /// Verify a contiguous serialized E2E Profile 1 frame (`E2E.verifySerialized`), returning
    /// its verified [`SequenceStamp`] on success.
    #[must_use = "handle the Profile 1 frame verification result"]
    pub fn verify_serialized(
        kind: FrameKind,
        expected: DataId,
        declared: &[DataId],
        frame: &[u8],
    ) -> Result<SequenceStamp, E2eError> {
        let Some(payload) = frame.get(kind.header_size()..) else {
            return Err(E2eError::Corrupt);
        };
        if !Self::check_integrity(kind, frame, payload, true) {
            return Err(E2eError::Corrupt);
        }
        let wire_id = DataId::new(read_big_endian_field(frame, 0, 4) as u32);
        match Self::classify_id(expected, declared, wire_id) {
            Ok(()) => Ok(Self::extract_stamp(frame)),
            Err(err) => Err(err),
        }
    }

    /// Verify that a response frame echoes the client ID, stamp, and lossless outer `commstatus`
    /// (`E2E.echoes`).
    #[must_use]
    pub fn echoes_request(expectation: &ReplyExpectation, frame: &[u8]) -> bool {
        let observed = Self::extract_stamp(frame);
        read_big_endian_field(frame, 24, 4) == expectation.client_id.raw as u128
            && observed.counter == expectation.sent_stamp.counter
            && observed.incarnation == expectation.sent_stamp.incarnation
            && expectation.outer_commstatus >= 0
            && read_big_endian_field(frame, 30, 2) == (expectation.outer_commstatus as u32) as u128
    }

    /// Construct and seal a Profile 1 topic (`32`-byte) or request (`48`-byte) header
    /// (`E2E.originHeader` + CRC-64/XZ).
    #[must_use = "handle the sealed origin header result"]
    #[inline(always)]
    pub fn protect_origin(
        origin_id: DataId,
        counter: u64,
        start_millis: u64,
        entropy: u32,
        is_request: bool,
        payload: &[u8],
    ) -> Result<ProtectedHeader, E2eError> {
        if counter >= COUNTER_BOUND {
            return Err(E2eError::CounterOutOfRange);
        }
        if start_millis >= COUNTER_BOUND {
            return Err(E2eError::StartOutOfRange);
        }
        let header_len: usize = if is_request { 48 } else { 32 };
        let extent = (header_len as u128).saturating_add(payload.len() as u128);
        if extent > MAX_EXTENT {
            return Err(E2eError::ExtentOverflow);
        }
        let header_kind = if is_request {
            FrameKind::Request
        } else {
            FrameKind::Topic
        };
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind,
        };
        let id_bytes = encode_u32_big_endian(origin_id.raw);
        write_slice(&mut header.raw_octets, 0, &id_bytes);
        write_slice(
            &mut header.raw_octets,
            4,
            &encode_u32_big_endian(extent as u32),
        );
        write_slice(&mut header.raw_octets, 8, &encode_u48_big_endian(counter));
        write_slice(
            &mut header.raw_octets,
            14,
            &encode_u48_big_endian(start_millis),
        );
        write_slice(&mut header.raw_octets, 20, &encode_u32_big_endian(entropy));
        if is_request {
            write_slice(&mut header.raw_octets, 24, &id_bytes);
            write_slice(&mut header.raw_octets, 28, &[2]);
        }
        seal_header(&mut header, payload);
        Ok(header)
    }

    /// Construct and seal a Profile 1 RPC response (`48`-byte) header
    /// (`E2E.replyHeader` + CRC-64/XZ).
    #[must_use = "handle the sealed reply header result"]
    #[inline(always)]
    pub fn protect_reply(
        reply: &ReplyDescriptor,
        payload: &[u8],
    ) -> Result<ProtectedHeader, E2eError> {
        let extent = 48u128.saturating_add(payload.len() as u128);
        if extent > MAX_EXTENT {
            return Err(E2eError::ExtentOverflow);
        }
        if reply.sent_stamp.counter >= COUNTER_BOUND {
            return Err(E2eError::CounterOutOfRange);
        }
        if reply.sent_stamp.incarnation >= INCARNATION_BOUND {
            return Err(E2eError::IncarnationOutOfRange);
        }
        match Self::check_response_fields(reply.result_code, reply.status_code, reply.refusal_code)
        {
            Ok(()) => {}
            Err(err) => return Err(err),
        }
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind: FrameKind::Response,
        };
        write_slice(
            &mut header.raw_octets,
            0,
            &encode_u32_big_endian(reply.server_id.raw),
        );
        write_slice(
            &mut header.raw_octets,
            4,
            &encode_u32_big_endian(extent as u32),
        );
        write_slice(
            &mut header.raw_octets,
            8,
            &encode_u48_big_endian(reply.sent_stamp.counter),
        );
        write_slice(
            &mut header.raw_octets,
            14,
            &encode_u80_big_endian(reply.sent_stamp.incarnation),
        );
        write_slice(
            &mut header.raw_octets,
            24,
            &encode_u32_big_endian(reply.client_id.raw),
        );
        let [st0, st1] = encode_u16_big_endian(reply.status_code);
        write_slice(
            &mut header.raw_octets,
            28,
            &[3, reply.result_code, st0, st1, reply.refusal_code],
        );
        seal_header(&mut header, payload);
        Ok(header)
    }
}
