// SPDX-License-Identifier: Apache-2.0
//! Allocation-free End-to-End Protection Profile 1 wire core.
//!
//! # Examples
//!
//! Protect a topic payload and verify the serialized frame on the receiving side:
//!
//! ```
//! use up_wire_e2e::{DataId, E2eError, E2eProfile1, FrameKind};
//!
//! let id = DataId::new(0x1234_5678);
//! let payload = b"hello";
//! let Ok(header) = E2eProfile1::protect_origin(id, 42, 1_000, 0xabcd, false, payload) else {
//!     panic!("inputs are in range");
//! };
//! assert_eq!(header.byte_len(), 32);
//!
//! let mut frame = [0u8; 37];
//! frame[..32].copy_from_slice(header.as_bytes());
//! frame[32..].copy_from_slice(payload);
//! let stamp = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &frame);
//! assert!(matches!(stamp, Ok(s) if s.counter == 42));
//!
//! // A single corrupted octet fails the CRC-64/XZ check.
//! frame[33] ^= 0x01;
//! let refused = E2eProfile1::verify_serialized(FrameKind::Topic, id, &[id], &frame);
//! assert!(matches!(refused, Err(E2eError::Corrupt)));
//! ```

#![no_std]
#![forbid(unsafe_code)]

pub mod checksum;
pub mod data_id;
pub mod profile1;
pub mod replay;

pub use checksum::{Crc64Block, Crc64Xz};
pub use data_id::{DataId, DataIdTuple};
pub use profile1::{E2eError, E2eProfile1, FrameKind, ProtectedHeader};
pub use replay::{ReplayDecision, ReplayRefusal, ReplayRoute, ReplayWindow, SequenceStamp};

#[cfg(test)]
mod tests;
