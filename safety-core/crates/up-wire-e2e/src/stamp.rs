// SPDX-License-Identifier: Apache-2.0
//! Checked sequence counters, start times, incarnations and stamps.
//!
//! Corresponds to `E2E.Stamp` in `UPProtocol.Spec.Wires.Profile`.

use crate::profile1::E2eError;

/// Exclusive upper bound for 48-bit wire sequence counters (`2^48`).
pub const COUNTER_BOUND: u64 = 0x0001_0000_0000_0000;

/// Exclusive upper bound for 80-bit wire incarnations (`2^80`).
pub const INCARNATION_BOUND: u128 = 0x0001_0000_0000_0000_0000_0000;

/// A 48-bit wire sequence counter. Larger values cannot be built.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct SequenceCounter {
    pub(crate) raw: u64,
}

impl SequenceCounter {
    /// Checks a counter against the 48-bit wire bound.
    ///
    /// # Errors
    ///
    /// [`E2eError::CounterOutOfRange`] if `raw >= 2^48`.
    pub const fn new(raw: u64) -> Result<Self, E2eError> {
        if raw < COUNTER_BOUND {
            Ok(Self { raw })
        } else {
            Err(E2eError::CounterOutOfRange)
        }
    }

    /// The counter value, always below [`COUNTER_BOUND`].
    #[must_use]
    pub const fn get(self) -> u64 {
        self.raw
    }
}

/// A sender's 48-bit start time in milliseconds. Larger values cannot be built.
///
/// This is a different type from [`SequenceCounter`], so the two cannot be
/// swapped:
///
/// ```compile_fail,E0308
/// use up_wire_e2e::{E2eError, Incarnation, SequenceCounter};
///
/// let counter = SequenceCounter::new(7)?;
/// let _ = Incarnation::from_start(counter, 0);
/// # Ok::<(), E2eError>(())
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct StartMillis {
    raw: u64,
}

impl StartMillis {
    /// Checks a start time against the 48-bit wire bound.
    ///
    /// # Errors
    ///
    /// [`E2eError::StartOutOfRange`] if `raw >= 2^48`.
    pub const fn new(raw: u64) -> Result<Self, E2eError> {
        if raw < COUNTER_BOUND {
            Ok(Self { raw })
        } else {
            Err(E2eError::StartOutOfRange)
        }
    }

    /// The start time in milliseconds, always below `2^48`.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.raw
    }
}

/// An 80-bit sender incarnation: 48-bit start time, then 32-bit entropy.
/// Larger values cannot be built.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct Incarnation {
    pub(crate) raw: u128,
}

impl Incarnation {
    /// Checks a packed incarnation against the 80-bit wire bound.
    ///
    /// # Errors
    ///
    /// [`E2eError::IncarnationOutOfRange`] if `raw >= 2^80`.
    pub const fn new(raw: u128) -> Result<Self, E2eError> {
        if raw < INCARNATION_BOUND {
            Ok(Self { raw })
        } else {
            Err(E2eError::IncarnationOutOfRange)
        }
    }

    /// Packs a start time and the entropy sampled once at sender start-up.
    ///
    /// ```
    /// use up_wire_e2e::{E2eError, Incarnation, StartMillis};
    ///
    /// let started = Incarnation::from_start(StartMillis::new(99)?, 0x1234_5678);
    /// assert_eq!(started.get(), (99 << 32) | 0x1234_5678);
    /// # Ok::<(), E2eError>(())
    /// ```
    pub const fn from_start(start: StartMillis, entropy: u32) -> Self {
        let [s0, s1, s2, s3, s4, s5, s6, s7] = start.raw.to_be_bytes();
        let [e0, e1, e2, e3] = entropy.to_be_bytes();
        Self {
            raw: u128::from_be_bytes([0, 0, 0, 0, s0, s1, s2, s3, s4, s5, s6, s7, e0, e1, e2, e3]),
        }
    }

    /// The packed value, always below [`INCARNATION_BOUND`].
    #[must_use]
    pub const fn get(self) -> u128 {
        self.raw
    }
}

/// Sequence counter and incarnation of one frame (`Wires.E2E.Stamp`).
///
/// Both parts are checked types, so every stamp fits on the wire.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct SequenceStamp {
    /// Six-octet sequence counter.
    pub counter: SequenceCounter,
    /// Ten-octet `(start_millis || entropy)` incarnation.
    pub incarnation: Incarnation,
}

impl SequenceStamp {
    /// Pairs a counter with its sender's incarnation.
    pub const fn new(counter: SequenceCounter, incarnation: Incarnation) -> Self {
        Self {
            counter,
            incarnation,
        }
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for SequenceCounter {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.raw, f)
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for StartMillis {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.raw, f)
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for Incarnation {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.raw, f)
    }
}

#[cfg(not(charon))]
impl core::fmt::Display for SequenceStamp {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{}@{}", self.counter, self.incarnation)
    }
}
