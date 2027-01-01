// SPDX-License-Identifier: Apache-2.0
//! 64-position receiver replay window and its refusals.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Window` (`Route`, `Cause`, `refusalKind`,
//! `Window`, `start`, `bit`, `slide`, `mark`, `evicted`, `judge`, `history`).

use crate::checksum::{u32_to_u64, u64_low_u32, U64_ALL_ONES};
use crate::data_id::DataId;
use crate::profile1::{E2eError, E2eProfile1, FrameKind, VerifiedPayload};
use crate::response::RefusalKind;
use crate::stamp::{Incarnation, SequenceCounter};

/// Number of sequence positions tracked by the 64-bit replay bitmap.
pub const WINDOW_WIDTH: u64 = 64;

/// Route discipline governing unseen in-window late frames (`Wires.Replay.Route`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum ReplayRoute {
    /// Publish or notification route: late unseen counters are marked and refused.
    Topic,
    /// Server-side RPC request route: late unseen counters are marked and delivered once.
    Request,
}

impl ReplayRoute {
    /// Header layout used on this route (`Route.kind`).
    pub const fn frame_kind(self) -> FrameKind {
        match self {
            ReplayRoute::Topic => FrameKind::Topic,
            ReplayRoute::Request => FrameKind::Request,
        }
    }
}

/// Why the replay window or sender slot refused a counter (`Wires.Replay.Cause`).
///
/// [`ReplayWindow::judge`] returns the first four causes. The others belong to
/// the sender slot that owns the window.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum ReplayRefusal {
    /// Counter strictly below the epoch join floor.
    BelowFloor,
    /// Counter at least 64 positions behind the high-water mark.
    OutOfWindow,
    /// Counter already marked as seen in the window.
    Duplicate,
    /// Unseen in-window topic counter marked without delivery.
    LateTopic,
    /// Ineligible or incomplete restart run.
    Stale,
    /// Strict retirement refusal.
    Retired,
    /// Strict older-incarnation refusal.
    Older,
    /// Sender slot lock contended.
    Contended,
}

impl ReplayRefusal {
    /// The kind to answer an RPC request with (`Wires.Replay.refusalKind`).
    /// `None` for [`ReplayRefusal::LateTopic`], which never gets an answer.
    #[must_use]
    pub const fn refusal_kind(self) -> Option<RefusalKind> {
        match self {
            ReplayRefusal::Stale => Some(RefusalKind::Stale),
            ReplayRefusal::Duplicate => Some(RefusalKind::Duplicate),
            ReplayRefusal::OutOfWindow => Some(RefusalKind::OutOfWindow),
            ReplayRefusal::BelowFloor => Some(RefusalKind::BelowFloor),
            ReplayRefusal::Contended => Some(RefusalKind::Contended),
            ReplayRefusal::Retired => Some(RefusalKind::Retired),
            ReplayRefusal::Older => Some(RefusalKind::Older),
            ReplayRefusal::LateTopic => None,
        }
    }
}

/// Loss accounting of one delivered counter. Callers may ignore it.
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct ReplayDelivery {
    /// Missing counters that this delivery pushed out of the window.
    pub lost: u64,
    /// True iff this delivery skipped at least one counter.
    pub gap: bool,
}

/// What one sender slot expects of the next frame. See [`ReplayWindow::admit`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct SlotExpectation<'d> {
    /// Route the frame arrived on.
    pub route: ReplayRoute,
    /// Sender incarnation whose counters the window tracks.
    pub incarnation: Incarnation,
    /// Data-ID derived from the admitted source.
    pub source_id: DataId,
    /// Every Data-ID declared for this route.
    pub declared: &'d [DataId],
}

/// A frame that passed verification and the replay window.
///
/// Only [`ReplayWindow::admit`] builds one.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct AdmittedFrame<'a> {
    verified_frame: VerifiedPayload<'a>,
    window_delivery: ReplayDelivery,
}

impl<'a> AdmittedFrame<'a> {
    /// The verified frame.
    pub const fn verified(&self) -> VerifiedPayload<'a> {
        self.verified_frame
    }

    /// The payload, borrowed from the received frame.
    #[must_use]
    pub fn payload(&self) -> &'a [u8] {
        self.verified_frame.payload()
    }

    /// Loss accounting for this delivery.
    #[must_use]
    pub const fn delivery(&self) -> ReplayDelivery {
        self.window_delivery
    }
}

/// Why [`ReplayWindow::admit`] did not deliver a frame.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum AdmitError {
    /// The frame failed verification. The window is unchanged.
    Frame(E2eError),
    /// The frame is intact but comes from another incarnation of the sender.
    /// The window is unchanged, and the slot decides whether to change epoch.
    OtherIncarnation(Incarnation),
    /// The window refused the counter.
    Replay(ReplayRefusal),
}

/// 64-position sliding receiver replay window (`Wires.Replay.Window`).
///
/// Bit `i` (`0 <= i < 64`) of [`Self::seen_mask`] records the arrival of counter
/// `high() - i`. `floor() <= high()` always holds, and neither mark ever moves
/// back.
///
/// A copy could deliver one counter twice, so a window is neither `Copy` nor
/// `Clone`:
///
/// ```compile_fail,E0599
/// use up_wire_e2e::{E2eError, ReplayWindow, SequenceCounter};
///
/// let window = ReplayWindow::start(SequenceCounter::new(10)?);
/// let duplicate = window.clone();
/// # Ok::<(), E2eError>(())
/// ```
///
/// ```compile_fail,E0382
/// fn twice(value: up_wire_e2e::ReplayWindow) {
///     let moved = value;
///     let _again = value;
///     let _ = moved;
/// }
/// ```
#[must_use]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct ReplayWindow {
    epoch_floor: u64,
    high_water: u64,
    arrival_mask: u64,
}

impl ReplayWindow {
    /// Starts a window at the first delivered counter (`Wires.Replay.start`).
    pub const fn start(counter: SequenceCounter) -> Self {
        Self {
            epoch_floor: counter.raw,
            high_water: counter.raw,
            arrival_mask: U64_ALL_ONES,
        }
    }

    /// Counter at which this epoch was joined.
    pub const fn floor(&self) -> SequenceCounter {
        SequenceCounter {
            raw: self.epoch_floor,
        }
    }

    /// Highest delivered counter in this epoch.
    pub const fn high(&self) -> SequenceCounter {
        SequenceCounter {
            raw: self.high_water,
        }
    }

    /// 64-bit arrival mask with below-floor sentinel bits set.
    #[must_use]
    pub const fn seen_mask(&self) -> u64 {
        self.arrival_mask
    }

    /// Read bit `offset` of the 64-position mask; offsets `>= 64` read false (`Wires.Replay.bit`).
    #[must_use]
    pub const fn is_seen(&self, offset: u64) -> bool {
        offset < WINDOW_WIDTH && (self.arrival_mask.wrapping_shr(u64_low_u32(offset)) & 1) == 1
    }

    /// Advance the high-water mark to `counter` (`Wires.Replay.slide`).
    ///
    /// No-op unless `counter > self.high_water`, so the mark never moves back.
    pub(crate) const fn slide(&mut self, counter: u64) {
        if counter > self.high_water {
            let distance = counter.saturating_sub(self.high_water);
            self.arrival_mask = if distance >= WINDOW_WIDTH {
                1
            } else {
                self.arrival_mask.wrapping_shl(u64_low_u32(distance)) | 1
            };
            self.high_water = counter;
        }
    }

    /// Mark an in-window counter without moving `high` (`Wires.Replay.mark`).
    ///
    /// No-op unless `floor <= counter <= high` and `high - counter < WINDOW_WIDTH`.
    pub(crate) const fn mark(&mut self, counter: u64) {
        if self.epoch_floor <= counter && counter <= self.high_water {
            let offset = self.high_water.saturating_sub(counter);
            if offset < WINDOW_WIDTH {
                self.arrival_mask |= 1u64.wrapping_shl(u64_low_u32(offset));
            }
        }
    }

    /// Count eligible clear bits (`floor + i <= high`) evicted by a shift of `distance`
    /// (`Wires.Replay.evicted`).
    #[must_use]
    pub const fn evicted(&self, distance: u64) -> u64 {
        if self.epoch_floor > self.high_water {
            return 0;
        }
        let span = self.high_water.saturating_sub(self.epoch_floor);
        let mut count: u64 = 0;
        let mut idx: u32 = 0;
        while idx < 64 {
            let idx64 = u32_to_u64(idx);
            if WINDOW_WIDTH.saturating_sub(idx64) <= distance
                && idx64 <= span
                && (self.arrival_mask.wrapping_shr(idx) & 1) == 0
            {
                count = count.saturating_add(1);
            }
            idx = idx.saturating_add(1);
        }
        count
    }

    /// Judges one counter and records it (`Wires.Replay.judge`).
    ///
    /// Use [`Self::admit`] for a received frame. This method trusts the counter
    /// it is given.
    ///
    /// # Errors
    ///
    /// [`ReplayRefusal::BelowFloor`], [`ReplayRefusal::OutOfWindow`] or
    /// [`ReplayRefusal::Duplicate`], and the window is unchanged.
    ///
    /// [`ReplayRefusal::LateTopic`] marks this one counter as seen, as the
    /// specification requires, so a repeat is a duplicate. No refusal moves
    /// [`Self::floor`] or [`Self::high`].
    ///
    /// ```
    /// use up_wire_e2e::{E2eError, ReplayRefusal, ReplayRoute, ReplayWindow, SequenceCounter};
    ///
    /// let counter = |raw| SequenceCounter::new(raw);
    /// let mut window = ReplayWindow::start(counter(10)?);
    /// assert!(window.judge(ReplayRoute::Topic, counter(12)?).is_ok_and(|d| d.gap));
    /// assert_eq!(window.high(), counter(12)?);
    /// let again = window.judge(ReplayRoute::Topic, counter(12)?);
    /// assert_eq!(again, Err(ReplayRefusal::Duplicate));
    /// let old = window.judge(ReplayRoute::Topic, counter(9)?);
    /// assert_eq!(old, Err(ReplayRefusal::BelowFloor));
    /// # Ok::<(), E2eError>(())
    /// ```
    pub const fn judge(
        &mut self,
        route: ReplayRoute,
        counter: SequenceCounter,
    ) -> Result<ReplayDelivery, ReplayRefusal> {
        let counter = counter.raw;
        if counter > self.high_water {
            let distance = counter.saturating_sub(self.high_water);
            let beyond = distance.saturating_sub(WINDOW_WIDTH);
            let lost = self.evicted(distance).saturating_add(beyond);
            self.slide(counter);
            return Ok(ReplayDelivery {
                lost,
                gap: distance > 1,
            });
        }
        // BelowFloor, OutOfWindow and Duplicate return before marking.
        // A fresh late topic is marked seen before LateTopic is returned.
        if counter < self.epoch_floor {
            return Err(ReplayRefusal::BelowFloor);
        }
        let offset = self.high_water.saturating_sub(counter);
        if offset >= WINDOW_WIDTH {
            return Err(ReplayRefusal::OutOfWindow);
        }
        if self.is_seen(offset) {
            return Err(ReplayRefusal::Duplicate);
        }
        self.mark(counter);
        match route {
            ReplayRoute::Topic => Err(ReplayRefusal::LateTopic),
            ReplayRoute::Request => Ok(ReplayDelivery {
                lost: 0,
                gap: false,
            }),
        }
    }

    /// Verifies a received frame, then judges its counter.
    ///
    /// The order is fixed: framing and CRC, numerical identity, incarnation,
    /// replay. The window is written only after the first three have passed, so
    /// a corrupted, misrouted or restarted sender's frame cannot move it.
    ///
    /// # Errors
    ///
    /// * [`AdmitError::Frame`]: verification failed. The window is unchanged.
    /// * [`AdmitError::OtherIncarnation`]: intact, but from another epoch of the
    ///   sender. The window is unchanged.
    /// * [`AdmitError::Replay`]: refused as described at [`Self::judge`].
    pub fn admit<'a>(
        &mut self,
        slot: SlotExpectation<'_>,
        frame: &'a [u8],
    ) -> Result<AdmittedFrame<'a>, AdmitError> {
        let kind = slot.route.frame_kind();
        let verified =
            match E2eProfile1::verify_serialized(kind, slot.source_id, slot.declared, frame) {
                Ok(verified) => verified,
                Err(error) => return Err(AdmitError::Frame(error)),
            };
        let stamp = verified.stamp();
        if stamp.incarnation.raw != slot.incarnation.raw {
            return Err(AdmitError::OtherIncarnation(stamp.incarnation));
        }
        match self.judge(slot.route, stamp.counter) {
            Ok(delivery) => Ok(AdmittedFrame {
                verified_frame: verified,
                window_delivery: delivery,
            }),
            Err(refusal) => Err(AdmitError::Replay(refusal)),
        }
    }

    /// True iff `counter` is currently an unseen in-window hole above the join floor.
    #[must_use]
    pub const fn is_missing(&self, counter: SequenceCounter) -> bool {
        self.epoch_floor <= counter.raw
            && counter.raw <= self.high_water
            && self.high_water.saturating_sub(counter.raw) < WINDOW_WIDTH
            && !self.is_seen(self.high_water.saturating_sub(counter.raw))
    }

    /// Count all currently unseen eligible holes in the window (`evicted 64`).
    #[must_use]
    pub const fn pending_holes(&self) -> u64 {
        self.evicted(WINDOW_WIDTH)
    }

    /// Replays a log of counters through [`Self::judge`], for example to rebuild
    /// a window after a restart (`Wires.Replay.history`). The individual
    /// decisions are dropped.
    pub fn apply_history(&mut self, route: ReplayRoute, counters: &[SequenceCounter]) {
        let mut idx: usize = 0;
        while let Some(&counter) = counters.get(idx) {
            let _decision = self.judge(route, counter);
            idx = idx.saturating_add(1);
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for ReplayRoute {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Topic => "topic",
            Self::Request => "request",
        })
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for ReplayRefusal {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::BelowFloor => "counter is below the epoch floor",
            Self::OutOfWindow => "counter is 64 or more behind the high-water mark",
            Self::Duplicate => "counter was already seen",
            Self::LateTopic => "late topic counter was marked but not delivered",
            Self::Stale => "restart run is ineligible or incomplete",
            Self::Retired => "incarnation is retired",
            Self::Older => "incarnation is older than the reference",
            Self::Contended => "sender slot is held by another caller",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for ReplayRefusal {}

#[cfg(not(charon))]
impl core::fmt::Display for AdmitError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Frame(error) => core::fmt::Display::fmt(error, f),
            Self::OtherIncarnation(id) => {
                write!(
                    f,
                    "frame is from another sender incarnation 0x{:020x}",
                    id.get()
                )
            }
            Self::Replay(refusal) => core::fmt::Display::fmt(refusal, f),
        }
    }
}

// `Display` already prints the inner error, so `source` stays `None` to keep it
// from being reported twice.
#[cfg(not(charon))]
impl core::error::Error for AdmitError {}
