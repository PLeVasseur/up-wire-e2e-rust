// SPDX-License-Identifier: Apache-2.0
//! [`up_core::WireEnvelope`] adapter for E2E Profile 1 framing (`32 B` topic / `48 B` RPC
//! header, `0 B` trailer).

use crate::data_id::{write_slice, DataId};
use crate::profile1::{E2eProfile1, FrameKind, OriginKind};
use crate::response::ReplyDescriptor;
use crate::stamp::SequenceStamp;
use up_core::{UStatusCode, WireEnvelope};

/// Framing mode carried by an [`E2eEnvelope`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum EnvelopeMode {
    /// Originating publish/notification (`32 B`) or RPC request (`48 B`) frame.
    Origin {
        /// Topic or RPC request header layout.
        kind: OriginKind,
        /// Sender Data-ID sealed at offsets `0..4` and expected on verification.
        sender_id: DataId,
        /// Sequence counter and incarnation stamp sealed at offsets `8..24`.
        stamp: SequenceStamp,
    },
    /// RPC response (`48 B`) frame sealed with [`E2eProfile1::protect_reply`].
    Reply(ReplyDescriptor),
}

/// Allocation-free [`WireEnvelope`] adapter binding E2E Profile 1 protection and
/// verification to [`up_core::wire::encode_framed`] and [`up_core::wire::decode_framed`].
///
/// # Examples
///
/// ```
/// use up_core::wire::{decode_framed, encode_framed, WireCodec};
/// use up_core::{UStatusCode, WireFormatId};
/// use up_wire_e2e::{
///     DataId, E2eEnvelope, Incarnation, OriginKind, SequenceCounter, SequenceStamp, StartMillis,
/// };
///
/// struct U32BeCodec;
/// impl WireCodec for U32BeCodec {
///     type Message = u32;
///     fn wire_format(&self) -> WireFormatId {
///         WireFormatId(1)
///     }
///     fn encode(&self, msg: &u32, out: &mut [u8]) -> Result<usize, UStatusCode> {
///         let bytes = msg.to_be_bytes();
///         let dst = out.get_mut(..4).ok_or(UStatusCode::RESOURCE_EXHAUSTED)?;
///         dst.copy_from_slice(&bytes);
///         Ok(4)
///     }
///     fn decode_into(&self, bytes: &[u8], out: &mut u32) -> Result<(), UStatusCode> {
///         let raw: [u8; 4] = bytes.try_into().map_err(|_| UStatusCode::INVALID_ARGUMENT)?;
///         *out = u32::from_be_bytes(raw);
///         Ok(())
///     }
/// }
///
/// let id = DataId::new(0x1122_3344);
/// let declared = [id];
/// let started = Incarnation::from_start(StartMillis::new(1_000).expect("start"), 0xabcd);
/// let stamp = SequenceStamp::new(SequenceCounter::new(7).expect("counter"), started);
/// let env = E2eEnvelope::origin(OriginKind::Topic, id, &declared, stamp);
///
/// let mut buf = [0u8; 40];
/// let len = encode_framed(&U32BeCodec, &env, &0xCAFE_BABEu32, &mut buf)?;
/// assert_eq!(len, 36);
/// let mut decoded = 0u32;
/// decode_framed(&U32BeCodec, &env, &buf[..len], &mut decoded)?;
/// assert_eq!(decoded, 0xCAFE_BABE);
/// # Ok::<(), UStatusCode>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct E2eEnvelope<'d> {
    mode: EnvelopeMode,
    declared: &'d [DataId],
}

impl<'d> E2eEnvelope<'d> {
    /// Create a topic (`32 B` header) or RPC request (`48 B` header) envelope.
    #[inline]
    pub const fn origin(
        kind: OriginKind,
        sender_id: DataId,
        declared: &'d [DataId],
        stamp: SequenceStamp,
    ) -> Self {
        Self {
            mode: EnvelopeMode::Origin {
                kind,
                sender_id,
                stamp,
            },
            declared,
        }
    }

    /// Create an RPC reply (`48 B` header) envelope.
    #[inline]
    pub const fn reply(reply: ReplyDescriptor, declared: &'d [DataId]) -> Self {
        Self {
            mode: EnvelopeMode::Reply(reply),
            declared,
        }
    }

    /// Configured framing mode.
    #[inline]
    pub const fn mode(&self) -> EnvelopeMode {
        self.mode
    }

    /// Declared sender Data-ID set checked during [`WireEnvelope::verify`].
    #[inline]
    #[must_use]
    pub const fn declared(&self) -> &'d [DataId] {
        self.declared
    }

    /// Header layout corresponding to this envelope's mode.
    #[inline]
    pub const fn frame_kind(&self) -> FrameKind {
        match self.mode {
            EnvelopeMode::Origin { kind, .. } => kind.frame_kind(),
            EnvelopeMode::Reply(_) => FrameKind::Response,
        }
    }

    /// Expected sender Data-ID checked during [`WireEnvelope::verify`].
    #[inline]
    pub const fn expected_id(&self) -> DataId {
        match self.mode {
            EnvelopeMode::Origin { sender_id, .. } => sender_id,
            EnvelopeMode::Reply(reply) => reply.server_id,
        }
    }
}

impl WireEnvelope for E2eEnvelope<'_> {
    #[inline]
    fn header_len(&self) -> usize {
        self.frame_kind().header_size()
    }

    #[inline]
    fn trailer_len(&self) -> usize {
        0
    }

    fn seal(
        &self,
        header: &mut [u8],
        payload: &[u8],
        trailer: &mut [u8],
    ) -> Result<(), UStatusCode> {
        if header.len() != self.header_len() || !trailer.is_empty() {
            return Err(UStatusCode::INVALID_ARGUMENT);
        }
        match self.mode {
            EnvelopeMode::Origin {
                kind,
                sender_id,
                stamp,
            } => match E2eProfile1::protect_origin(kind, sender_id, stamp, payload) {
                Ok(protected) => {
                    write_slice(header, 0, protected.as_bytes());
                    Ok(())
                }
                Err(error) => Err(error.to_status_code()),
            },
            EnvelopeMode::Reply(reply) => match E2eProfile1::protect_reply(&reply, payload) {
                Ok(protected) => {
                    write_slice(header, 0, protected.as_bytes());
                    Ok(())
                }
                Err(error) => Err(error.to_status_code()),
            },
        }
    }

    fn verify<'a>(&self, frame: &'a [u8]) -> Result<&'a [u8], UStatusCode> {
        match E2eProfile1::verify_serialized(
            self.frame_kind(),
            self.expected_id(),
            self.declared,
            frame,
        ) {
            Ok(verified) => Ok(verified.payload()),
            Err(error) => Err(error.to_status_code()),
        }
    }
}
