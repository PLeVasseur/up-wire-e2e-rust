// SPDX-License-Identifier: Apache-2.0
//! 64-position receiver replay window, sequence stamps, and refusal taxonomy.
//!
//! Corresponds to `UPProtocol.Spec.Wires.Window` (`Route`, `Cause`, `refusalKind`,
//! `Window`, `start`, `bit`, `slide`, `mark`, `evicted`, `judge`, `history`) and
//! `UPProtocol.Spec.Wires.Profile` (`E2E.Stamp`).

use crate::checksum::U64_ALL_ONES;

/// Number of sequence positions tracked by the 64-bit replay bitmap.
pub const WINDOW_WIDTH: u64 = 64;

/// Exclusive upper bound for 48-bit wire sequence counters (`2^48`).
pub const COUNTER_BOUND: u64 = 0x0001_0000_0000_0000;

/// Exclusive upper bound for 80-bit wire incarnations (`2^80`).
pub const INCARNATION_BOUND: u128 = 0x0001_0000_0000_0000_0000_0000;

/// Route discipline governing unseen in-window late frames (`Wires.Replay.Route`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub enum ReplayRoute {
    /// Publish or notification route: late unseen counters are marked and refused.
    Topic,
    /// Server-side RPC request route: late unseen counters are marked and delivered once.
    Request,
}

/// Local window and slot replay refusal taxonomy (`Wires.Replay.Cause`).
///
/// Covers the eight window/slot refusal causes; pre-window admission (`undeclaredSource`)
/// and early Profile 1 header faults (`early`) are reported separately by Profile 1 verification.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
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
    /// Protected RPC refusal-kind byte at offset 32 (`Wires.Replay.refusalKind`).
    #[must_use]
    pub fn wire_code(self) -> Option<u8> {
        match self {
            ReplayRefusal::Stale => Some(1),
            ReplayRefusal::Duplicate => Some(2),
            ReplayRefusal::OutOfWindow => Some(3),
            ReplayRefusal::BelowFloor => Some(4),
            ReplayRefusal::Contended => Some(5),
            ReplayRefusal::Retired => Some(6),
            ReplayRefusal::Older => Some(7),
            ReplayRefusal::LateTopic => None,
        }
    }
}

/// Unvalidated wire sequence counter and incarnation carrier (`Wires.E2E.Stamp`).
///
/// Wire width bounds (`counter < 2^48`, `incarnation < 2^80`) are not enforced by
/// [`Self::new`]; they are checked by [`Self::is_wire_valid`], [`Self::from_parts`],
/// and [`crate::profile1::E2eProfile1::protect_reply`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct SequenceStamp {
    /// Six-octet wire sequence counter (unchecked on direct construction).
    pub counter: u64,
    /// Ten-octet big-endian `(start_millis || entropy)` incarnation (unchecked on direct construction).
    pub incarnation: u128,
}

impl SequenceStamp {
    /// Construct an unvalidated sequence stamp from raw counter and incarnation values.
    #[must_use = "use the constructed sequence stamp"]
    #[inline]
    pub fn new(counter: u64, incarnation: u128) -> Self {
        Self {
            counter,
            incarnation,
        }
    }

    /// True iff both counter (`< 2^48`) and incarnation (`< 2^80`) fit on the wire.
    #[must_use]
    pub fn is_wire_valid(&self) -> bool {
        self.counter < COUNTER_BOUND && self.incarnation < INCARNATION_BOUND
    }

    /// Pack a checked 48-bit counter, 48-bit start timestamp, and 32-bit entropy into a stamp.
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::SequenceStamp;
    ///
    /// let stamp = SequenceStamp::from_parts(7, 99, 0x1234_5678);
    /// assert!(matches!(stamp, Some(s) if s.counter == 7 && s.incarnation == (99 << 32) | 0x1234_5678));
    /// // Counters and start times are 48-bit on the wire.
    /// assert!(SequenceStamp::from_parts(1 << 48, 0, 0).is_none());
    /// assert!(SequenceStamp::from_parts(0, 1 << 48, 0).is_none());
    /// ```
    #[must_use]
    pub fn from_parts(counter: u64, start_millis: u64, entropy: u32) -> Option<Self> {
        if counter < COUNTER_BOUND && start_millis < COUNTER_BOUND {
            let incarnation = ((start_millis as u128) << 32) | (entropy as u128);
            Some(Self {
                counter,
                incarnation,
            })
        } else {
            None
        }
    }
}

/// 64-position sliding receiver replay window (`Wires.Replay.Window`).
///
/// Bit `i` (`0 <= i < 64`) of [`Self::seen_mask`] represents the arrival of counter
/// `self.high() - i`. Internal state is encapsulated so `floor() <= high()`, below-floor
/// sentinel bits, and high-water monotonicity are preserved across all public transitions
/// (`start`, `judge`, `apply_history`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ReplayWindow {
    epoch_floor: u64,
    high_water: u64,
    arrival_mask: u64,
}

/// Outcome of judging one counter against a [`ReplayWindow`] (`Wires.Replay.Judgment`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ReplayDecision {
    /// Updated replay window after the check.
    pub window: ReplayWindow,
    /// Local refusal cause, or `None` on delivery.
    pub refusal: Option<ReplayRefusal>,
    /// Newly evicted missing counter count.
    pub lost: u64,
    /// True iff this advance opened a gap of at least one missing counter.
    pub gap: bool,
}

fn refuse(window: ReplayWindow, cause: ReplayRefusal) -> ReplayDecision {
    ReplayDecision {
        window,
        refusal: Some(cause),
        lost: 0,
        gap: false,
    }
}

impl ReplayWindow {
    /// Initialize a window on first delivery at `counter` (`Wires.Replay.start`).
    #[must_use = "retain the initialized replay window"]
    pub fn start(counter: u64) -> Self {
        Self {
            epoch_floor: counter,
            high_water: counter,
            arrival_mask: U64_ALL_ONES,
        }
    }

    /// Counter at epoch join or adoption.
    #[must_use]
    pub fn floor(&self) -> u64 {
        self.epoch_floor
    }

    /// Highest delivered counter in this epoch.
    #[must_use]
    pub fn high(&self) -> u64 {
        self.high_water
    }

    /// 64-bit arrival mask with below-floor sentinel bits set.
    #[must_use]
    pub fn seen_mask(&self) -> u64 {
        self.arrival_mask
    }

    /// Read bit `offset` of the 64-position mask; offsets `>= 64` read false (`Wires.Replay.bit`).
    #[must_use]
    pub fn is_seen(&self, offset: u64) -> bool {
        offset < WINDOW_WIDTH && (self.arrival_mask.wrapping_shr(offset as u32) & 1) == 1
    }

    /// Advance the high-water mark to `counter` (`Wires.Replay.slide`).
    ///
    /// No-op unless `counter > self.high_water`, preserving high-water monotonicity.
    #[must_use = "retain the slid replay window"]
    pub(crate) fn slide(self, counter: u64) -> Self {
        if counter <= self.high_water {
            return self;
        }
        let distance = counter.saturating_sub(self.high_water);
        let arrival_mask = if distance >= WINDOW_WIDTH {
            1
        } else {
            self.arrival_mask.wrapping_shl(distance as u32) | 1
        };
        Self {
            epoch_floor: self.epoch_floor,
            high_water: counter,
            arrival_mask,
        }
    }

    /// Mark an in-window counter without moving `high` (`Wires.Replay.mark`).
    ///
    /// No-op unless `self.epoch_floor <= counter && counter <= self.high_water` and
    /// `self.high_water - counter < WINDOW_WIDTH`.
    #[must_use = "retain the updated replay window"]
    pub(crate) fn mark(self, counter: u64) -> Self {
        if counter < self.epoch_floor || counter > self.high_water {
            return self;
        }
        let offset = self.high_water.saturating_sub(counter);
        if offset >= WINDOW_WIDTH {
            return self;
        }
        Self {
            epoch_floor: self.epoch_floor,
            high_water: self.high_water,
            arrival_mask: self.arrival_mask | 1u64.wrapping_shl(offset as u32),
        }
    }

    /// Count eligible clear bits (`floor + i <= high`) evicted by a shift of `distance`
    /// (`Wires.Replay.evicted`).
    #[must_use]
    pub fn evicted(&self, distance: u64) -> u64 {
        if self.epoch_floor > self.high_water {
            return 0;
        }
        let span = self.high_water.saturating_sub(self.epoch_floor);
        let mut count: u64 = 0;
        let mut idx: u64 = 0;
        while idx < WINDOW_WIDTH {
            if WINDOW_WIDTH.saturating_sub(idx) <= distance
                && idx <= span
                && (self.arrival_mask.wrapping_shr(idx as u32) & 1) == 0
            {
                count = count.saturating_add(1);
            }
            idx = idx.saturating_add(1);
        }
        count
    }

    /// Judge `counter` in RW1 precedence order: above high, below floor, out of window,
    /// duplicate, then unseen late hole (`Wires.Replay.judge`).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::{ReplayRefusal, ReplayRoute, ReplayWindow};
    ///
    /// let window = ReplayWindow::start(10);
    /// let next = window.judge(ReplayRoute::Topic, 11);
    /// assert!(next.refusal.is_none());
    /// assert_eq!(next.window.high(), 11);
    /// // The same counter again is a duplicate.
    /// let again = next.window.judge(ReplayRoute::Topic, 11);
    /// assert!(matches!(again.refusal, Some(ReplayRefusal::Duplicate)));
    /// // Below the join floor.
    /// let old = next.window.judge(ReplayRoute::Topic, 9);
    /// assert!(matches!(old.refusal, Some(ReplayRefusal::BelowFloor)));
    /// ```
    #[must_use = "inspect the replay decision and commit the updated window"]
    pub fn judge(self, route: ReplayRoute, counter: u64) -> ReplayDecision {
        if counter > self.high_water {
            let distance = counter.saturating_sub(self.high_water);
            let beyond = distance.saturating_sub(WINDOW_WIDTH);
            let lost = self.evicted(distance).saturating_add(beyond);
            ReplayDecision {
                window: self.slide(counter),
                refusal: None,
                lost,
                gap: distance > 1,
            }
        } else if counter < self.epoch_floor {
            refuse(self, ReplayRefusal::BelowFloor)
        } else if self.high_water.saturating_sub(counter) >= WINDOW_WIDTH {
            refuse(self, ReplayRefusal::OutOfWindow)
        } else if self.is_seen(self.high_water.saturating_sub(counter)) {
            refuse(self, ReplayRefusal::Duplicate)
        } else {
            let refusal = match route {
                ReplayRoute::Topic => Some(ReplayRefusal::LateTopic),
                ReplayRoute::Request => None,
            };
            ReplayDecision {
                window: self.mark(counter),
                refusal,
                lost: 0,
                gap: false,
            }
        }
    }

    /// True iff `counter` is currently an unseen in-window hole above the join floor.
    #[must_use]
    pub fn is_missing(&self, counter: u64) -> bool {
        self.epoch_floor <= counter
            && counter <= self.high_water
            && self.high_water.saturating_sub(counter) < WINDOW_WIDTH
            && !self.is_seen(self.high_water.saturating_sub(counter))
    }

    /// Count all currently unseen eligible holes in the window (`evicted 64`).
    #[must_use]
    pub fn pending_holes(&self) -> u64 {
        self.evicted(WINDOW_WIDTH)
    }

    /// Fold a sequence of counters through [`Self::judge`] (`Wires.Replay.history`).
    #[must_use = "retain the replay window after folding history"]
    pub fn apply_history(self, route: ReplayRoute, counters: &[u64]) -> Self {
        let mut current = self;
        let mut idx: usize = 0;
        while let Some(&counter) = counters.get(idx) {
            current = current.judge(route, counter).window;
            idx = idx.saturating_add(1);
        }
        current
    }
}
