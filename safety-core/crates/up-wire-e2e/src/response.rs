// SPDX-License-Identifier: Apache-2.0
//! RPC response rows, refusal kinds, and the inputs that build or check a reply.
//!
//! Corresponds to `responseTuple`, `checkResponseFields`, `Reply` and `Call` in
//! `UPProtocol.Spec.Wires.Profile`.

use crate::data_id::DataId;
use crate::profile1::E2eError;
use crate::stamp::SequenceStamp;
use up_core::{RefusalCode, UCode, UStatusCode};

/// Status field of both refusal rows (`UCode::Aborted`).
const REFUSED_STATUS: u16 = 10;

/// Lossless `const` widening from `u16` to `i32` without a raw cast.
pub(crate) const fn u16_to_i32(value: u16) -> i32 {
    let [b0, b1] = value.to_be_bytes();
    i32::from_be_bytes([0, 0, b0, b1])
}

/// Wire status number (`0..=16`) of a canonical [`UCode`] without a narrowing cast.
const fn ucode_wire_status(code: UCode) -> u16 {
    match code {
        UCode::Ok => 0,
        UCode::Cancelled => 1,
        UCode::Unknown => 2,
        UCode::InvalidArgument => 3,
        UCode::DeadlineExceeded => 4,
        UCode::NotFound => 5,
        UCode::AlreadyExists => 6,
        UCode::PermissionDenied => 7,
        UCode::ResourceExhausted => 8,
        UCode::FailedPrecondition => 9,
        UCode::Aborted => 10,
        UCode::OutOfRange => 11,
        UCode::Unimplemented => 12,
        UCode::Internal => 13,
        UCode::Unavailable => 14,
        UCode::DataLoss => 15,
        UCode::Unauthenticated => 16,
    }
}

/// Protected replay-refusal kind carried in a refusal answer (`1..=7`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum RefusalKind {
    /// Ineligible or incomplete restart run (`1`).
    Stale,
    /// Counter already delivered (`2`).
    Duplicate,
    /// Counter at least 64 behind the high-water mark (`3`).
    OutOfWindow,
    /// Counter below the join floor (`4`).
    BelowFloor,
    /// Sender slot contended (`5`).
    Contended,
    /// Retired incarnation (`6`).
    Retired,
    /// Older incarnation (`7`).
    Older,
}

impl RefusalKind {
    /// The octet at offset 32 of a refusal answer.
    #[must_use]
    pub const fn wire_code(self) -> u8 {
        match self {
            RefusalKind::Stale => 1,
            RefusalKind::Duplicate => 2,
            RefusalKind::OutOfWindow => 3,
            RefusalKind::BelowFloor => 4,
            RefusalKind::Contended => 5,
            RefusalKind::Retired => 6,
            RefusalKind::Older => 7,
        }
    }

    /// Reads a refusal-kind octet. `None` outside `1..=7`.
    ///
    /// ```
    /// use up_wire_e2e::RefusalKind;
    ///
    /// assert_eq!(RefusalKind::from_wire_code(2), Some(RefusalKind::Duplicate));
    /// assert_eq!(RefusalKind::from_wire_code(0), None);
    /// ```
    #[must_use]
    pub const fn from_wire_code(code: u8) -> Option<Self> {
        match code {
            1 => Some(RefusalKind::Stale),
            2 => Some(RefusalKind::Duplicate),
            3 => Some(RefusalKind::OutOfWindow),
            4 => Some(RefusalKind::BelowFloor),
            5 => Some(RefusalKind::Contended),
            6 => Some(RefusalKind::Retired),
            7 => Some(RefusalKind::Older),
            _ => None,
        }
    }
}

/// Meaning of a protected RPC response. Every value has a legal wire row, so an
/// illegal `(result, status, refusal)` combination cannot be sent.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum ReplyOutcome {
    /// The method succeeded and the payload is its value (result `0`).
    Value,
    /// The method failed with a status that is never success (result `1`).
    Failed(RefusalCode),
    /// The request was refused and the call is over (result `2`).
    FinalRefusal(RefusalKind),
    /// The request was refused but the call stays open (result `3`).
    AdvisoryRefusal(RefusalKind),
}

impl ReplyOutcome {
    /// The legal wire row for this outcome.
    pub const fn to_fields(self) -> ResponseFields {
        // Field by field, so that no `match` does different work for four
        // variants and no target gets a jump table.
        ResponseFields {
            result: match self {
                ReplyOutcome::Value => 0,
                ReplyOutcome::Failed(_) => 1,
                ReplyOutcome::FinalRefusal(_) => 2,
                ReplyOutcome::AdvisoryRefusal(_) => 3,
            },
            status: match self {
                ReplyOutcome::Value => 0,
                ReplyOutcome::Failed(code) => ucode_wire_status(code.code()),
                _ => REFUSED_STATUS,
            },
            refusal: match self {
                ReplyOutcome::FinalRefusal(kind) | ReplyOutcome::AdvisoryRefusal(kind) => {
                    kind.wire_code()
                }
                _ => 0,
            },
        }
    }
}

/// Raw, unchecked response row as it appears at offsets `29..33`.
///
/// Send a [`ReplyOutcome`] instead. This type is for reading a row whose
/// legality is not known yet.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct ResponseFields {
    /// Result octet at offset `29`.
    pub result: u8,
    /// Status field at offsets `30..32`.
    pub status: u16,
    /// Refusal-kind octet at offset `32`.
    pub refusal: u8,
}

impl ResponseFields {
    /// Reads the row, naming the first illegal field (`E2E.checkResponseFields`).
    ///
    /// # Errors
    ///
    /// * [`E2eError::InvalidResultCode`]: result above `3`.
    /// * [`E2eError::InvalidStatusCode`]: status not allowed for the result.
    /// * [`E2eError::InvalidRefusalCode`]: refusal kind not allowed for the result.
    ///
    /// ```
    /// use up_wire_e2e::{E2eError, RefusalKind, ReplyOutcome, ResponseFields};
    ///
    /// let row = |result, status, refusal| ResponseFields { result, status, refusal }.decode();
    /// assert_eq!(row(0, 0, 0), Ok(ReplyOutcome::Value));
    /// assert_eq!(row(2, 10, 7), Ok(ReplyOutcome::FinalRefusal(RefusalKind::Older)));
    /// assert_eq!(row(1, 17, 0), Err(E2eError::InvalidStatusCode));
    /// assert_eq!(row(3, 10, 0), Err(E2eError::InvalidRefusalCode));
    /// assert_eq!(row(4, 0, 0), Err(E2eError::InvalidResultCode));
    /// ```
    pub const fn decode(self) -> Result<ReplyOutcome, E2eError> {
        // At most two results per `match`, so no target gets a jump table.
        if self.result > 3 {
            return Err(E2eError::InvalidResultCode);
        }
        if self.result == 0 {
            if self.status != 0 {
                return Err(E2eError::InvalidStatusCode);
            }
            if self.refusal != 0 {
                return Err(E2eError::InvalidRefusalCode);
            }
            return Ok(ReplyOutcome::Value);
        }
        if self.result == 1 {
            let code = match UCode::from_i32(u16_to_i32(self.status)) {
                Some(code) => code,
                None => return Err(E2eError::InvalidStatusCode),
            };
            let code = match RefusalCode::from_code(code) {
                Some(code) => code,
                None => return Err(E2eError::InvalidStatusCode),
            };
            if self.refusal != 0 {
                return Err(E2eError::InvalidRefusalCode);
            }
            return Ok(ReplyOutcome::Failed(code));
        }
        if self.status != REFUSED_STATUS {
            return Err(E2eError::InvalidStatusCode);
        }
        match RefusalKind::from_wire_code(self.refusal) {
            Some(kind) if self.result == 2 => Ok(ReplyOutcome::FinalRefusal(kind)),
            Some(kind) => Ok(ReplyOutcome::AdvisoryRefusal(kind)),
            None => Err(E2eError::InvalidRefusalCode),
        }
    }
}

/// What a client expects the reply to its outstanding request to echo
/// (`E2E.Call`). Check it with [`VerifiedPayload::check_echo`].
///
/// [`VerifiedPayload::check_echo`]: crate::VerifiedPayload::check_echo
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct ReplyExpectation {
    /// Originating client Data-ID, echoed at offsets `24..28`.
    pub client_id: DataId,
    /// Stamp of the request, echoed at offsets `8..24`.
    pub sent_stamp: SequenceStamp,
    /// Effective outer `commstatus`, kept as received (absent is `0`).
    pub outer_commstatus: UStatusCode,
}

/// Inputs of a Profile 1 RPC response header (`E2E.Reply`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct ReplyDescriptor {
    /// Server method Data-ID, at offsets `0..4`.
    pub server_id: DataId,
    /// Echoed client Data-ID, at offsets `24..28`.
    pub client_id: DataId,
    /// Echoed request stamp, at offsets `8..24`.
    pub sent_stamp: SequenceStamp,
    /// What the reply says, at offsets `29..33`.
    pub outcome: ReplyOutcome,
}

/// Why a verified frame does not answer the outstanding request.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum EchoError {
    /// The verified frame is a topic or request, not a response.
    NotAResponse,
    /// The reply echoes another client's Data-ID.
    ClientMismatch,
    /// The reply echoes another request's stamp.
    StampMismatch,
    /// The protected status differs from the outer `commstatus`.
    StatusMismatch,
}

#[cfg(not(charon))]
impl core::fmt::Display for RefusalKind {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Stale => "stale",
            Self::Duplicate => "duplicate",
            Self::OutOfWindow => "out of window",
            Self::BelowFloor => "below floor",
            Self::Contended => "contended",
            Self::Retired => "retired incarnation",
            Self::Older => "older incarnation",
        })
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for ReplyOutcome {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Value => f.write_str("value"),
            Self::Failed(code) => write!(f, "failed: {}", code.code().as_str()),
            Self::FinalRefusal(kind) => write!(f, "final refusal: {kind}"),
            Self::AdvisoryRefusal(kind) => write!(f, "advisory refusal: {kind}"),
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for EchoError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::NotAResponse => "verified frame is not a response",
            Self::ClientMismatch => "reply echoes another client's Data-ID",
            Self::StampMismatch => "reply echoes another request's stamp",
            Self::StatusMismatch => "protected status differs from the outer commstatus",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for EchoError {}
