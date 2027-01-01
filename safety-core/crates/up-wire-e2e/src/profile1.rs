// SPDX-License-Identifier: Apache-2.0
//! E2E Profile 1 framing, header checks, and protect/verify entry points.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Profile` (`Kind`, `headerSize`, `stored`,
//! `methodOK`, `integrity`, `classifyID`, `verifySerialized`, `stamp`, `echoes`,
//! `originHeader`, `replyHeader`).

use crate::checksum::{
    encode_u16_big_endian, encode_u32_big_endian, encode_u48_big_endian, encode_u64_big_endian,
    encode_u80_big_endian, read_big_endian_field, u128_low_u16, u128_low_u32, u128_low_u64,
    u128_low_u8, u64_low_u32, usize_to_u64, Crc64Xz,
};
use crate::data_id::{write_slice, DataId};
use crate::response::{
    u16_to_i32, EchoError, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields,
};
use crate::stamp::{Incarnation, SequenceCounter, SequenceStamp};
use up_core::UStatusCode;

/// Largest outer frame extent (`u32::MAX`), widened to `u64` for the overflow check.
const MAX_EXTENT: u64 = 0xffff_ffff;

/// Header length that holds a complete stamp (offsets `8..24`).
const STAMP_END: usize = 24;

/// Route-selected E2E Profile 1 frame header layout (`Wires.E2E.Kind`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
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
    pub const fn header_size(self) -> usize {
        match self {
            FrameKind::Topic => 32,
            FrameKind::Request | FrameKind::Response => 48,
        }
    }

    /// Byte offset of the stored 8-byte CRC-64/XZ field (`headerSize - 8`).
    #[must_use]
    #[inline]
    pub const fn crc_offset(self) -> usize {
        match self {
            FrameKind::Topic => 24,
            FrameKind::Request | FrameKind::Response => 40,
        }
    }
}

/// Kind of frame a sender originates. Responses are built by
/// [`E2eProfile1::protect_reply`] instead.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum OriginKind {
    /// Publish or notification.
    Topic,
    /// RPC request.
    Request,
}

impl OriginKind {
    /// Header layout of this frame.
    #[inline]
    pub const fn frame_kind(self) -> FrameKind {
        match self {
            OriginKind::Topic => FrameKind::Topic,
            OriginKind::Request => FrameKind::Request,
        }
    }
}

/// Named Profile 1 verification and framing error taxonomy (`E2E.Fault` / `E2E.SendError`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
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
    /// Incarnation exceeds the 80-bit wire bound (`>= 2^80`).
    IncarnationOutOfRange,
    /// Response result octet outside `0..=3`.
    InvalidResultCode,
    /// Response status field illegal for the result row.
    InvalidStatusCode,
    /// Response refusal-kind octet illegal for the result row.
    InvalidRefusalCode,
    /// Covered span is out of bounds of the payload or not in ascending non-overlapping order.
    InvalidSpan,
}

impl E2eError {
    /// Canonical non-success [`UStatusCode`] corresponding to this Profile 1 error.
    #[inline]
    pub const fn to_status_code(self) -> UStatusCode {
        match self {
            Self::Corrupt => UStatusCode::DATA_LOSS,
            Self::UndeclaredId => UStatusCode::PERMISSION_DENIED,
            Self::IdentityMismatch
            | Self::InvalidResultCode
            | Self::InvalidStatusCode
            | Self::InvalidRefusalCode
            | Self::InvalidSpan => UStatusCode::INVALID_ARGUMENT,
            Self::ExtentOverflow
            | Self::CounterOutOfRange
            | Self::StartOutOfRange
            | Self::IncarnationOutOfRange => UStatusCode::OUT_OF_RANGE,
        }
    }
}

/// Sealed E2E Profile 1 wire header (`32` bytes for topics, `48` bytes for RPC frames).
///
/// Constructed solely by [`E2eProfile1::protect_origin`] and [`E2eProfile1::protect_reply`].
/// Storing the sealed [`FrameKind`] guarantees `byte_len() in {32, 48}` by type; trailing
/// storage bytes past `32` are zero-padded for [`FrameKind::Topic`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct ProtectedHeader {
    raw_octets: [u8; 48],
    header_kind: FrameKind,
}

impl ProtectedHeader {
    /// Route frame kind for which this header was sealed.
    #[inline]
    pub const fn frame_kind(&self) -> FrameKind {
        self.header_kind
    }

    /// Active wire header byte length (`32` for [`FrameKind::Topic`], `48` for RPC).
    #[must_use]
    #[inline]
    pub const fn byte_len(&self) -> usize {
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
    #[inline]
    pub fn data_id(&self) -> DataId {
        read_data_id(&self.raw_octets, 0)
    }

    /// Read the big-endian 32-bit declared frame extent at offsets `4..8`.
    #[must_use]
    #[inline]
    pub fn declared_extent(&self) -> u32 {
        u128_low_u32(read_big_endian_field(&self.raw_octets, 4, 4))
    }

    /// Extract the 48-bit counter and 80-bit incarnation stamp at offsets `8..24`.
    #[inline]
    pub fn stamp(&self) -> SequenceStamp {
        read_stamp(&self.raw_octets)
    }

    /// Read the stored 64-bit CRC-64/XZ field at the header's sealed [`FrameKind`] offset.
    #[must_use]
    #[inline]
    pub fn stored_crc(&self) -> u64 {
        read_crc(self.header_kind, &self.raw_octets)
    }
}

/// A frame that passed [`E2eProfile1::verify_serialized`], borrowed from the received octets.
///
/// Only `verify_serialized` builds one, so holding a value is evidence that length, method
/// fields, CRC-64/XZ and numerical identity were checked. It cannot be forged:
///
/// ```compile_fail,E0451
/// use up_wire_e2e::{FrameKind, VerifiedPayload};
///
/// let forged = VerifiedPayload { frame_octets: &[], header_kind: FrameKind::Topic };
/// ```
///
/// and it cannot outlive the frame:
///
/// ```compile_fail,E0597
/// use up_wire_e2e::{DataId, E2eProfile1, FrameKind};
///
/// let verified = {
///     let frame = [0u8; 40];
///     E2eProfile1::verify_serialized(FrameKind::Topic, DataId::new(1), &[], &frame)
/// };
/// assert!(verified.is_err());
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct VerifiedPayload<'a> {
    frame_octets: &'a [u8],
    header_kind: FrameKind,
}

impl<'a> VerifiedPayload<'a> {
    /// The octets after the header. May be empty.
    #[must_use]
    #[inline]
    pub fn payload(&self) -> &'a [u8] {
        match self.frame_octets.get(self.header_kind.header_size()..) {
            Some(payload) => payload,
            // Unreachable: verification checked the header length.
            None => &[],
        }
    }

    /// Header layout the frame was verified against.
    #[inline]
    pub const fn frame_kind(&self) -> FrameKind {
        self.header_kind
    }

    /// The sender's Data-ID.
    #[inline]
    pub fn data_id(&self) -> DataId {
        read_data_id(self.frame_octets, 0)
    }

    /// The frame's counter and incarnation. A response carries the stamp of its request.
    #[inline]
    pub fn stamp(&self) -> SequenceStamp {
        read_stamp(self.frame_octets)
    }

    /// What a response says, or `None` for a topic or request frame.
    #[must_use]
    pub fn reply_outcome(&self) -> Option<ReplyOutcome> {
        match self.header_kind {
            FrameKind::Response => match read_response_fields(self.frame_octets).decode() {
                Ok(outcome) => Some(outcome),
                // Unreachable: verification checked the row.
                Err(_) => None,
            },
            _ => None,
        }
    }

    /// Checks that this response answers the outstanding request (`E2E.echoes`).
    ///
    /// # Errors
    ///
    /// The first problem found, in this order: [`EchoError::NotAResponse`],
    /// [`EchoError::ClientMismatch`], [`EchoError::StampMismatch`],
    /// [`EchoError::StatusMismatch`].
    pub fn check_echo(&self, expectation: &ReplyExpectation) -> Result<(), EchoError> {
        match self.header_kind {
            FrameKind::Response => {}
            _ => return Err(EchoError::NotAResponse),
        }
        if read_data_id(self.frame_octets, 24).raw != expectation.client_id.raw {
            return Err(EchoError::ClientMismatch);
        }
        let observed = read_stamp(self.frame_octets);
        let sent = expectation.sent_stamp;
        if observed.counter.raw != sent.counter.raw
            || observed.incarnation.raw != sent.incarnation.raw
        {
            return Err(EchoError::StampMismatch);
        }
        let status = read_response_fields(self.frame_octets).status;
        if u16_to_i32(status) != expectation.outer_commstatus.raw_code() {
            return Err(EchoError::StatusMismatch);
        }
        Ok(())
    }
}

/// A received frame and the payload octets its CRC covers after the header.
///
/// Both are byte slices, so they are named here rather than passed side by side.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct CoveredFrame<'a> {
    /// The complete outer frame, starting with the header.
    pub frame: &'a [u8],
    /// The payload octets covered by the CRC.
    pub payload: &'a [u8],
}

/// Half-open byte span `[offset, offset + len)` within a frame's post-header payload
/// covered by E2E Profile 1 CRC-64/XZ (`Native.Span` / non-contiguous field coverage).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct CoveredSpan {
    /// Byte offset relative to the start of the post-header payload (`header_size`).
    pub offset: usize,
    /// Number of covered octets starting at `offset`.
    pub len: usize,
}

/// A frame whose header and declared [`CoveredSpan`]s passed [`E2eProfile1::verify_spans`],
/// borrowed from the received octets.
///
/// Only [`E2eProfile1::verify_spans`] builds one, so holding a value is evidence that frame
/// length, declared extent, method fields, CRC-64/XZ over the header front and covered spans,
/// and numerical identity were checked. Octets outside the verified spans (such as alignment
/// gaps or struct padding) are not exposed; read verified span slices via [`Self::span`].
///
/// It cannot be forged:
///
/// ```compile_fail,E0451
/// use up_wire_e2e::{FrameKind, VerifiedSpans};
///
/// let forged = VerifiedSpans {
///     frame_octets: &[],
///     covered_spans: &[],
///     header_kind: FrameKind::Topic,
/// };
/// ```
///
/// and it cannot outlive the frame:
///
/// ```compile_fail,E0597
/// use up_wire_e2e::{DataId, E2eProfile1, FrameKind};
///
/// let verified = {
///     let frame = [0u8; 40];
///     E2eProfile1::verify_spans(FrameKind::Topic, DataId::new(1), &[], &frame, &[])
/// };
/// assert!(verified.is_err());
/// ```
#[must_use]
#[derive(Copy, Clone)]
// Manual `PartialEq`, `Eq`, and `Hash` impls below inspect verified state only.
pub struct VerifiedSpans<'a, 's> {
    frame_octets: &'a [u8],
    covered_spans: &'s [CoveredSpan],
    header_kind: FrameKind,
}

impl<'a, 's> VerifiedSpans<'a, 's> {
    /// Header layout the frame was verified against.
    #[inline]
    pub const fn frame_kind(&self) -> FrameKind {
        self.header_kind
    }

    /// The sender's Data-ID.
    #[inline]
    pub fn data_id(&self) -> DataId {
        read_data_id(self.frame_octets, 0)
    }

    /// The frame's counter and incarnation. A response carries the stamp of its request.
    #[inline]
    pub fn stamp(&self) -> SequenceStamp {
        read_stamp(self.frame_octets)
    }

    /// What a response says, or `None` for a topic or request frame.
    #[must_use]
    pub fn reply_outcome(&self) -> Option<ReplyOutcome> {
        match self.header_kind {
            FrameKind::Response => match read_response_fields(self.frame_octets).decode() {
                Ok(outcome) => Some(outcome),
                // Unreachable: verification checked the row.
                Err(_) => None,
            },
            _ => None,
        }
    }

    /// Checks that this response answers the outstanding request (`E2E.echoes`).
    ///
    /// # Errors
    ///
    /// The first problem found, in this order: [`EchoError::NotAResponse`],
    /// [`EchoError::ClientMismatch`], [`EchoError::StampMismatch`],
    /// [`EchoError::StatusMismatch`].
    pub fn check_echo(&self, expectation: &ReplyExpectation) -> Result<(), EchoError> {
        match self.header_kind {
            FrameKind::Response => {}
            _ => return Err(EchoError::NotAResponse),
        }
        if read_data_id(self.frame_octets, 24).raw != expectation.client_id.raw {
            return Err(EchoError::ClientMismatch);
        }
        let observed = read_stamp(self.frame_octets);
        let sent = expectation.sent_stamp;
        if observed.counter.raw != sent.counter.raw
            || observed.incarnation.raw != sent.incarnation.raw
        {
            return Err(EchoError::StampMismatch);
        }
        let status = read_response_fields(self.frame_octets).status;
        if u16_to_i32(status) != expectation.outer_commstatus.raw_code() {
            return Err(EchoError::StatusMismatch);
        }
        Ok(())
    }

    /// Number of verified covered spans declared for this frame.
    #[must_use]
    #[inline]
    pub const fn span_count(&self) -> usize {
        self.covered_spans.len()
    }

    /// Borrow the verified octets of covered span `index`, or `None` if out of range.
    ///
    /// The returned slice borrows the received frame directly without exposing any
    /// unverified padding bytes outside the declared spans.
    #[must_use]
    #[inline]
    pub fn span(&self, index: usize) -> Option<&'a [u8]> {
        let &span = match self.covered_spans.get(index) {
            Some(span) => span,
            None => return None,
        };
        let payload = match self.frame_octets.get(self.header_kind.header_size()..) {
            Some(payload) => payload,
            None => return None,
        };
        span_slice(payload, span)
    }
}

/// Stateless entry-point namespace for E2E Profile 1 framing, verification, and protection.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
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

/// Data-ID field at `offset`. The caller has checked the length.
#[inline]
fn read_data_id(frame: &[u8], offset: usize) -> DataId {
    DataId::new(u128_low_u32(read_big_endian_field(frame, offset, 4)))
}

/// Stamp field at offsets `8..24`. The caller has checked the length.
#[inline]
fn read_stamp(frame: &[u8]) -> SequenceStamp {
    // Six and ten octets always fit the checked types.
    SequenceStamp {
        counter: SequenceCounter {
            raw: u128_low_u64(read_big_endian_field(frame, 8, 6)),
        },
        incarnation: Incarnation {
            raw: read_big_endian_field(frame, 14, 10),
        },
    }
}

/// Stored CRC field of `kind`. The caller has checked the length.
#[inline]
fn read_crc(kind: FrameKind, frame: &[u8]) -> u64 {
    u128_low_u64(read_big_endian_field(frame, kind.crc_offset(), 8))
}

/// Response row at offsets `29..33`. The caller has checked the length.
#[inline]
fn read_response_fields(frame: &[u8]) -> ResponseFields {
    ResponseFields {
        result: u128_low_u8(read_big_endian_field(frame, 29, 1)),
        status: u128_low_u16(read_big_endian_field(frame, 30, 2)),
        refusal: u128_low_u8(read_big_endian_field(frame, 32, 1)),
    }
}

/// Route-specific method fields and reserved zero octets (`E2E.methodOK`).
fn check_method_fields(kind: FrameKind, frame: &[u8]) -> bool {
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
                && read_response_fields(frame).decode().is_ok()
        }
    }
}

#[inline(always)]
fn header_crc(octets: &[u8; 48], front_len: usize, payload: &[u8]) -> u64 {
    let slice: &[u8] = octets;
    match slice.get(..front_len) {
        Some(front) => Crc64Xz::compute_pair(front, payload),
        None => 0,
    }
}

/// Borrow the octets of `span` within `payload`, or `None` if out of bounds.
#[inline]
fn span_slice(payload: &[u8], span: CoveredSpan) -> Option<&[u8]> {
    let tail = match payload.get(span.offset..) {
        Some(tail) => tail,
        None => return None,
    };
    tail.get(..span.len)
}

/// Single shared Profile 1 multi-span CRC-64/XZ coverage fold over `front`
/// (`header[..crc_offset]`) and each ascending, non-overlapping [`CoveredSpan`]
/// within `payload` (`frame[header_size..]`), with zero flattening and zero
/// heap allocation.
///
/// Shared by both protect (`protect_origin_spans`, `protect_reply_spans`) and
/// verify (`check_integrity_spans`, `verify_spans`) so coverage is defined once.
///
/// Returns `None` if any span overlaps or precedes an earlier span or extends
/// past `payload.len()`.
fn fold_covered_spans(front: &[u8], payload: &[u8], spans: &[CoveredSpan]) -> Option<u64> {
    let mut crc = Crc64Xz::initial().update(front);
    let mut cursor: usize = 0;
    let mut idx: usize = 0;
    while let Some(&span) = spans.get(idx) {
        if span.offset < cursor {
            return None;
        }
        let bytes = match span_slice(payload, span) {
            Some(bytes) => bytes,
            None => return None,
        };
        crc = crc.update(bytes);
        cursor = span.offset.saturating_add(span.len);
        idx = idx.saturating_add(1);
    }
    Some(crc.finalize())
}

#[inline(always)]
fn header_crc_spans(
    octets: &[u8; 48],
    front_len: usize,
    payload: &[u8],
    spans: &[CoveredSpan],
) -> Option<u64> {
    let slice: &[u8] = octets;
    match slice.get(..front_len) {
        Some(front) => fold_covered_spans(front, payload, spans),
        None => None,
    }
}

/// Write the fields every header starts with: Data-ID, extent, counter and incarnation.
#[inline(always)]
fn write_common(octets: &mut [u8; 48], id: DataId, extent: u32, stamp: SequenceStamp) {
    write_slice(octets, 0, &encode_u32_big_endian(id.raw));
    write_slice(octets, 4, &encode_u32_big_endian(extent));
    write_slice(octets, 8, &encode_u48_big_endian(stamp.counter.raw));
    write_slice(octets, 14, &encode_u80_big_endian(stamp.incarnation.raw));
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

/// Seal `header` in place over the ascending non-overlapping `spans` within `payload`
/// using the shared [`fold_covered_spans`] coverage fold.
#[inline(always)]
fn seal_header_spans(
    header: &mut ProtectedHeader,
    payload: &[u8],
    spans: &[CoveredSpan],
) -> Result<(), E2eError> {
    let front_len = header.header_kind.crc_offset();
    let crc = match header_crc_spans(&header.raw_octets, front_len, payload, spans) {
        Some(crc) => crc,
        None => return Err(E2eError::InvalidSpan),
    };
    let tag = encode_u64_big_endian(crc);
    write_slice(&mut header.raw_octets, front_len, &tag);
    Ok(())
}

/// Outer frame length, or `None` above `u32::MAX`.
#[inline(always)]
const fn frame_extent(kind: FrameKind, payload_len: usize) -> Option<u32> {
    let extent = usize_to_u64(kind.header_size()).saturating_add(usize_to_u64(payload_len));
    if extent > MAX_EXTENT {
        None
    } else {
        Some(u64_low_u32(extent))
    }
}

impl E2eProfile1 {
    /// Read the CRC-64/XZ field of an unverified frame (`E2E.stored`).
    ///
    /// `None` if the frame is shorter than its header.
    #[must_use]
    #[inline]
    pub fn stored_crc(kind: FrameKind, frame: &[u8]) -> Option<u64> {
        if frame.len() < kind.header_size() {
            return None;
        }
        Some(read_crc(kind, frame))
    }

    /// Read the counter (`8..14`) and incarnation (`14..24`) of an unverified frame (`E2E.stamp`).
    ///
    /// `None` if the frame is shorter than 24 octets. Use [`VerifiedPayload::stamp`] for a stamp
    /// that can be trusted.
    ///
    /// ```
    /// use up_wire_e2e::E2eProfile1;
    ///
    /// assert!(E2eProfile1::extract_stamp(&[0; 24]).is_some_and(|s| s.counter.get() == 0));
    /// assert!(E2eProfile1::extract_stamp(&[0; 23]).is_none());
    /// ```
    #[must_use]
    #[inline]
    pub fn extract_stamp(frame: &[u8]) -> Option<SequenceStamp> {
        if frame.len() < STAMP_END {
            return None;
        }
        Some(read_stamp(frame))
    }

    /// Integrity gate for a frame whose covered payload is not its contiguous tail: length,
    /// declared extent, method fields and CRC (`E2E.integrity`).
    ///
    /// This does not check numerical identity, so follow it with [`Self::classify_id`]. For a
    /// contiguous frame call [`Self::verify_serialized`], which does both.
    ///
    /// # Errors
    ///
    /// [`E2eError::Corrupt`] if any check fails.
    pub fn check_integrity(kind: FrameKind, covered: CoveredFrame<'_>) -> Result<(), E2eError> {
        let frame = covered.frame;
        if frame.len() < kind.header_size()
            || u128_low_u64(read_big_endian_field(frame, 4, 4)) != usize_to_u64(frame.len())
            || !check_method_fields(kind, frame)
        {
            return Err(E2eError::Corrupt);
        }
        match frame.get(..kind.crc_offset()) {
            Some(front) => {
                if Crc64Xz::compute_pair(front, covered.payload) == read_crc(kind, frame) {
                    Ok(())
                } else {
                    Err(E2eError::Corrupt)
                }
            }
            None => Err(E2eError::Corrupt),
        }
    }

    /// Classify numerical wire identity after framing and CRC verification (`E2E.classifyID`).
    ///
    /// # Errors
    ///
    /// * [`E2eError::UndeclaredId`]: `wire_id` is not in `declared`.
    /// * [`E2eError::IdentityMismatch`]: `wire_id` is declared but is not `expected`.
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

    /// Verify a contiguous serialized E2E Profile 1 frame (`E2E.verifySerialized`).
    ///
    /// The returned view borrows `frame`. It does not check for replays: see
    /// [`ReplayWindow::admit`](crate::ReplayWindow::admit).
    ///
    /// # Errors
    ///
    /// The first problem found, in this order:
    ///
    /// * [`E2eError::Corrupt`]: length, extent, method fields or CRC.
    /// * [`E2eError::UndeclaredId`]: the wire Data-ID is not in `declared`.
    /// * [`E2eError::IdentityMismatch`]: the wire Data-ID is not `expected`.
    pub fn verify_serialized<'a>(
        kind: FrameKind,
        expected: DataId,
        declared: &[DataId],
        frame: &'a [u8],
    ) -> Result<VerifiedPayload<'a>, E2eError> {
        let payload = match frame.get(kind.header_size()..) {
            Some(payload) => payload,
            None => return Err(E2eError::Corrupt),
        };
        match Self::check_integrity(kind, CoveredFrame { frame, payload }) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match Self::classify_id(expected, declared, read_data_id(frame, 0)) {
            Ok(()) => Ok(VerifiedPayload {
                frame_octets: frame,
                header_kind: kind,
            }),
            Err(error) => Err(error),
        }
    }

    /// Construct and seal a Profile 1 topic (`32`-byte) or request (`48`-byte) header
    /// (`E2E.originHeader` + CRC-64/XZ).
    ///
    /// Every argument has its own type, so arguments in the wrong order do not compile:
    ///
    /// ```compile_fail,E0308
    /// use up_wire_e2e::{DataId, E2eError, E2eProfile1, Incarnation, OriginKind};
    /// use up_wire_e2e::{SequenceCounter, SequenceStamp};
    ///
    /// let stamp = SequenceStamp::new(SequenceCounter::new(1)?, Incarnation::new(2)?);
    /// let _ = E2eProfile1::protect_origin(OriginKind::Topic, stamp, DataId::new(3), b"");
    /// # Ok::<(), E2eError>(())
    /// ```
    ///
    /// # Errors
    ///
    /// [`E2eError::ExtentOverflow`] if header and payload together exceed `u32::MAX` octets.
    #[inline(always)]
    pub fn protect_origin(
        kind: OriginKind,
        origin_id: DataId,
        stamp: SequenceStamp,
        payload: &[u8],
    ) -> Result<ProtectedHeader, E2eError> {
        let header_kind = kind.frame_kind();
        let extent = match frame_extent(header_kind, payload.len()) {
            Some(extent) => extent,
            None => return Err(E2eError::ExtentOverflow),
        };
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind,
        };
        write_common(&mut header.raw_octets, origin_id, extent, stamp);
        match kind {
            OriginKind::Topic => {}
            OriginKind::Request => {
                write_slice(
                    &mut header.raw_octets,
                    24,
                    &encode_u32_big_endian(origin_id.raw),
                );
                write_slice(&mut header.raw_octets, 28, &[2]);
            }
        }
        seal_header(&mut header, payload);
        Ok(header)
    }

    /// Construct and seal a Profile 1 RPC response (`48`-byte) header
    /// (`E2E.replyHeader` + CRC-64/XZ).
    ///
    /// # Errors
    ///
    /// [`E2eError::ExtentOverflow`] if header and payload together exceed `u32::MAX` octets.
    #[inline(always)]
    pub fn protect_reply(
        reply: &ReplyDescriptor,
        payload: &[u8],
    ) -> Result<ProtectedHeader, E2eError> {
        let extent = match frame_extent(FrameKind::Response, payload.len()) {
            Some(extent) => extent,
            None => return Err(E2eError::ExtentOverflow),
        };
        let fields = reply.outcome.to_fields();
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind: FrameKind::Response,
        };
        write_common(
            &mut header.raw_octets,
            reply.server_id,
            extent,
            reply.sent_stamp,
        );
        write_slice(
            &mut header.raw_octets,
            24,
            &encode_u32_big_endian(reply.client_id.raw),
        );
        let [st0, st1] = encode_u16_big_endian(fields.status);
        write_slice(
            &mut header.raw_octets,
            28,
            &[3, fields.result, st0, st1, fields.refusal],
        );
        seal_header(&mut header, payload);
        Ok(header)
    }

    /// Integrity gate for a frame whose covered payload consists of ascending non-overlapping
    /// [`CoveredSpan`]s within `frame[header_size..]` (`E2E.integrity` over released spans,
    /// zero flattening and zero heap allocation).
    ///
    /// Bytes outside the declared spans (such as alignment gaps or struct padding) are ignored
    /// while outer frame length (`frame.len()`), declared extent, method fields, and CRC-64/XZ
    /// over the header front and covered spans are enforced.
    ///
    /// # Errors
    ///
    /// [`E2eError::Corrupt`] if frame length, declared extent, method fields, span bounds/order,
    /// or CRC-64/XZ fail.
    pub fn check_integrity_spans(
        kind: FrameKind,
        frame: &[u8],
        spans: &[CoveredSpan],
    ) -> Result<(), E2eError> {
        if frame.len() < kind.header_size()
            || u128_low_u64(read_big_endian_field(frame, 4, 4)) != usize_to_u64(frame.len())
            || !check_method_fields(kind, frame)
        {
            return Err(E2eError::Corrupt);
        }
        let front = match frame.get(..kind.crc_offset()) {
            Some(front) => front,
            None => return Err(E2eError::Corrupt),
        };
        let payload = match frame.get(kind.header_size()..) {
            Some(payload) => payload,
            None => return Err(E2eError::Corrupt),
        };
        match fold_covered_spans(front, payload, spans) {
            Some(computed) => {
                if computed == read_crc(kind, frame) {
                    Ok(())
                } else {
                    Err(E2eError::Corrupt)
                }
            }
            None => Err(E2eError::Corrupt),
        }
    }

    /// Verify a Profile 1 frame whose covered payload consists of ascending non-overlapping
    /// [`CoveredSpan`]s within `frame[header_size..]` with zero flattening and zero allocation.
    ///
    /// Shares the same multi-span CRC-64/XZ coverage fold as
    /// [`Self::protect_origin_spans`] and [`Self::protect_reply_spans`].
    ///
    /// # Errors
    ///
    /// The first problem found, in this order:
    ///
    /// * [`E2eError::Corrupt`]: length, extent, method fields, span bounds/order, or CRC.
    /// * [`E2eError::UndeclaredId`]: the wire Data-ID is not in `declared`.
    /// * [`E2eError::IdentityMismatch`]: the wire Data-ID is not `expected`.
    pub fn verify_spans<'a, 's>(
        kind: FrameKind,
        expected: DataId,
        declared: &[DataId],
        frame: &'a [u8],
        spans: &'s [CoveredSpan],
    ) -> Result<VerifiedSpans<'a, 's>, E2eError> {
        match Self::check_integrity_spans(kind, frame, spans) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        match Self::classify_id(expected, declared, read_data_id(frame, 0)) {
            Ok(()) => Ok(VerifiedSpans {
                frame_octets: frame,
                covered_spans: spans,
                header_kind: kind,
            }),
            Err(error) => Err(error),
        }
    }

    /// Construct and seal a Profile 1 topic (`32`-byte) or request (`48`-byte) header whose
    /// CRC-64/XZ covers the header front and each ascending non-overlapping [`CoveredSpan`]
    /// within `payload` with zero flattening and zero allocation.
    ///
    /// The declared outer frame extent (`offsets 4..8`) is `header_size + payload.len()`,
    /// covering the full physical payload including any gaps between spans, while the CRC-64/XZ
    /// folds only over the header front and the declared `spans`.
    ///
    /// # Errors
    ///
    /// * [`E2eError::ExtentOverflow`]: `header_size + payload.len()` exceeds `u32::MAX`.
    /// * [`E2eError::InvalidSpan`]: a span extends past `payload.len()` or overlaps/precedes an
    ///   earlier span.
    #[inline(always)]
    pub fn protect_origin_spans(
        kind: OriginKind,
        origin_id: DataId,
        stamp: SequenceStamp,
        payload: &[u8],
        spans: &[CoveredSpan],
    ) -> Result<ProtectedHeader, E2eError> {
        let header_kind = kind.frame_kind();
        let extent = match frame_extent(header_kind, payload.len()) {
            Some(extent) => extent,
            None => return Err(E2eError::ExtentOverflow),
        };
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind,
        };
        write_common(&mut header.raw_octets, origin_id, extent, stamp);
        match kind {
            OriginKind::Topic => {}
            OriginKind::Request => {
                write_slice(
                    &mut header.raw_octets,
                    24,
                    &encode_u32_big_endian(origin_id.raw),
                );
                write_slice(&mut header.raw_octets, 28, &[2]);
            }
        }
        match seal_header_spans(&mut header, payload, spans) {
            Ok(()) => Ok(header),
            Err(error) => Err(error),
        }
    }

    /// Construct and seal a Profile 1 RPC response (`48`-byte) header whose CRC-64/XZ covers
    /// the header front and each ascending non-overlapping [`CoveredSpan`] within `payload`
    /// with zero flattening and zero allocation.
    ///
    /// The declared outer frame extent (`offsets 4..8`) is `48 + payload.len()`, covering the
    /// full physical payload including any gaps between spans, while the CRC-64/XZ folds only
    /// over the header front and the declared `spans`.
    ///
    /// # Errors
    ///
    /// * [`E2eError::ExtentOverflow`]: `48 + payload.len()` exceeds `u32::MAX`.
    /// * [`E2eError::InvalidSpan`]: a span extends past `payload.len()` or overlaps/precedes an
    ///   earlier span.
    #[inline(always)]
    pub fn protect_reply_spans(
        reply: &ReplyDescriptor,
        payload: &[u8],
        spans: &[CoveredSpan],
    ) -> Result<ProtectedHeader, E2eError> {
        let extent = match frame_extent(FrameKind::Response, payload.len()) {
            Some(extent) => extent,
            None => return Err(E2eError::ExtentOverflow),
        };
        let fields = reply.outcome.to_fields();
        let mut header = ProtectedHeader {
            raw_octets: [0u8; 48],
            header_kind: FrameKind::Response,
        };
        write_common(
            &mut header.raw_octets,
            reply.server_id,
            extent,
            reply.sent_stamp,
        );
        write_slice(
            &mut header.raw_octets,
            24,
            &encode_u32_big_endian(reply.client_id.raw),
        );
        let [st0, st1] = encode_u16_big_endian(fields.status);
        write_slice(
            &mut header.raw_octets,
            28,
            &[3, fields.result, st0, st1, fields.refusal],
        );
        match seal_header_spans(&mut header, payload, spans) {
            Ok(()) => Ok(header),
            Err(error) => Err(error),
        }
    }
}

// Without the CRC: it would fingerprint a short payload, which may be a credential.
#[cfg(not(charon))]
impl core::fmt::Debug for ProtectedHeader {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ProtectedHeader")
            .field("kind", &self.header_kind)
            .field("data_id", &self.data_id())
            .field("extent", &self.declared_extent())
            .field("stamp", &self.stamp())
            .finish()
    }
}

// Lengths only: a payload may carry a credential.
#[cfg(not(charon))]
impl core::fmt::Debug for VerifiedPayload<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VerifiedPayload")
            .field("kind", &self.header_kind)
            .field("data_id", &self.data_id())
            .field("stamp", &self.stamp())
            .field("payload_len", &self.payload().len())
            .finish()
    }
}

#[cfg(not(charon))]
impl core::fmt::Debug for CoveredFrame<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CoveredFrame")
            .field("frame_len", &self.frame.len())
            .field("payload_len", &self.payload.len())
            .finish()
    }
}

// Lengths and span count only: covered octets may carry a credential.
#[cfg(not(charon))]
impl core::fmt::Debug for VerifiedSpans<'_, '_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VerifiedSpans")
            .field("kind", &self.header_kind)
            .field("data_id", &self.data_id())
            .field("stamp", &self.stamp())
            .field("span_count", &self.covered_spans.len())
            .field("frame_len", &self.frame_octets.len())
            .finish()
    }
}

#[cfg(not(charon))]
impl VerifiedSpans<'_, '_> {
    #[inline]
    fn verified_header(&self) -> &[u8] {
        match self.frame_octets.get(..self.header_kind.header_size()) {
            Some(header) => header,
            None => &[],
        }
    }
}

// Compare and hash verified state only (header layout, verified wire header octets,
// declared span layout, and each verified span octet slice); unverified gap octets
// outside `covered_spans` are never read or passed to a `Hasher`.
#[cfg(not(charon))]
impl core::cmp::PartialEq for VerifiedSpans<'_, '_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if self.header_kind != other.header_kind
            || self.verified_header() != other.verified_header()
            || self.covered_spans != other.covered_spans
        {
            return false;
        }
        let mut idx: usize = 0;
        while idx < self.span_count() {
            if self.span(idx) != other.span(idx) {
                return false;
            }
            idx = idx.saturating_add(1);
        }
        true
    }
}

#[cfg(not(charon))]
impl core::cmp::Eq for VerifiedSpans<'_, '_> {}

#[cfg(not(charon))]
impl core::hash::Hash for VerifiedSpans<'_, '_> {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        core::hash::Hash::hash(&self.header_kind, state);
        core::hash::Hash::hash(self.verified_header(), state);
        core::hash::Hash::hash(self.covered_spans, state);
        let mut idx: usize = 0;
        while idx < self.span_count() {
            core::hash::Hash::hash(&self.span(idx), state);
            idx = idx.saturating_add(1);
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for FrameKind {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Topic => "topic",
            Self::Request => "request",
            Self::Response => "response",
        })
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for OriginKind {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.frame_kind(), f)
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for E2eError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Corrupt => "frame failed its length, method-field or CRC check",
            Self::UndeclaredId => "wire Data-ID is not in the declared sender set",
            Self::IdentityMismatch => "wire Data-ID is declared but is not the expected source",
            Self::ExtentOverflow => "header and payload together exceed 2^32 - 1 octets",
            Self::CounterOutOfRange => "sequence counter does not fit in 48 bits",
            Self::StartOutOfRange => "start time does not fit in 48 bits",
            Self::IncarnationOutOfRange => "incarnation does not fit in 80 bits",
            Self::InvalidResultCode => "response result octet is not in 0..=3",
            Self::InvalidStatusCode => "response status is illegal for its result",
            Self::InvalidRefusalCode => "response refusal kind is illegal for its result",
            Self::InvalidSpan => {
                "covered span is out of bounds or not in ascending non-overlapping order"
            }
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for E2eError {}
