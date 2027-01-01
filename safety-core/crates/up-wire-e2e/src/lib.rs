// SPDX-License-Identifier: Apache-2.0
//! Allocation-free End-to-End Protection Profile 1 wire core.
//!
//! * Send: [`E2eProfile1::protect_origin`] and [`E2eProfile1::protect_reply`]
//!   seal a header for a payload.
//! * Receive: [`E2eProfile1::verify_serialized`] returns a [`VerifiedPayload`]
//!   that borrows the frame. [`ReplayWindow::admit`] also checks for replays,
//!   and only a verified frame can move the window.
//! * Framing: [`E2eEnvelope`] implements [`up_core::WireEnvelope`] so
//!   [`up_core::wire::encode_framed`] and [`up_core::wire::decode_framed`]
//!   compose directly with Profile 1 protection and verification.
//! * Identity: [`DataId`] and [`DataIdTuple`] derive the numerical Data-ID.
//!
//! # Examples
//!
//! Protect a topic payload and verify the serialized frame on the receiving side:
//!
//! ```
//! use up_wire_e2e::{
//!     DataId, E2eError, E2eProfile1, FrameKind, Incarnation, OriginKind, SequenceCounter,
//!     SequenceStamp, StartMillis,
//! };
//!
//! let id = DataId::new(0x1234_5678);
//! let started = Incarnation::from_start(StartMillis::new(1_000)?, 0xabcd);
//! let stamp = SequenceStamp::new(SequenceCounter::new(42)?, started);
//! let header = E2eProfile1::protect_origin(OriginKind::Topic, id, stamp, b"hello")?;
//! assert_eq!(header.byte_len(), 32);
//!
//! let mut frame = [0u8; 37];
//! frame[..32].copy_from_slice(header.as_bytes());
//! frame[32..].copy_from_slice(b"hello");
//! let verified = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &frame)?;
//! assert_eq!(verified.payload(), b"hello");
//! assert_eq!(verified.stamp(), stamp);
//!
//! // A single corrupted octet fails the CRC-64/XZ check.
//! frame[33] ^= 0x01;
//! let refused = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &frame);
//! assert_eq!(refused, Err(E2eError::Corrupt));
//! # Ok::<(), E2eError>(())
//! ```
#![no_std]
#![forbid(unsafe_code)]
// `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

#[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
compile_error!("up-wire-e2e requires a 32-bit or 64-bit target pointer width");

mod checksum;
mod data_id;
mod envelope;
mod profile1;
mod replay;
mod response;
mod stamp;

pub use checksum::{sha256, Crc64Block, Crc64Xz, CRC64_XZ_POLYNOMIAL, SHA256_MAX_BYTES};
pub use data_id::{
    CanonicalEndpoint, DataId, DataIdError, DataIdTuple, DataIdTupleBytes, EncodedEndpoint,
    EndpointError, RouteResources, DERIVATION_TAG, MAX_TUPLE_OCTETS,
};
pub use envelope::{E2eEnvelope, EnvelopeMode};
pub use profile1::{
    CoveredFrame, CoveredSpan, E2eError, E2eProfile1, FrameKind, OriginKind, ProtectedHeader,
    VerifiedPayload, VerifiedSpans,
};
pub use replay::{
    AdmitError, AdmittedFrame, ReplayDelivery, ReplayRefusal, ReplayRoute, ReplayWindow,
    SlotExpectation, WINDOW_WIDTH,
};
pub use response::{
    EchoError, RefusalKind, ReplyDescriptor, ReplyExpectation, ReplyOutcome, ResponseFields,
};
pub use stamp::{
    Incarnation, SequenceCounter, SequenceStamp, StartMillis, COUNTER_BOUND, INCARNATION_BOUND,
};

#[cfg(test)]
mod tests;
