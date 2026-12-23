// SPDX-License-Identifier: Apache-2.0
//! Cold whole-value formatting helper for composite `Display` implementations.
//!
//! Excluded under `#[cfg(charon)]` so formatting never enters the extracted proof model.

use core::fmt::{self, Arguments, Formatter, Write};

/// Fixed 64-byte diagnostic buffer (`AdmitError::OtherIncarnation` is 63 bytes,
/// `SequenceStamp` is at most 41 bytes, `ReplyOutcome` is at most 37 bytes).
struct Buffer {
    buf: [u8; 64],
    used: usize,
}

impl Write for Buffer {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let end = self.used.checked_add(s.len()).ok_or(fmt::Error)?;
        let slot = self.buf.get_mut(self.used..end).ok_or(fmt::Error)?;
        slot.copy_from_slice(s.as_bytes());
        self.used = end;
        Ok(())
    }
}

/// Format `args` into a 64-byte stack buffer and apply the caller's width,
/// alignment, fill and precision to the complete rendered text once.
#[inline]
pub(crate) fn pad(f: &mut Formatter<'_>, args: Arguments<'_>) -> fmt::Result {
    let mut sink = Buffer {
        buf: [0u8; 64],
        used: 0,
    };
    fmt::write(&mut sink, args)?;
    let bytes = sink.buf.get(..sink.used).ok_or(fmt::Error)?;
    let text = core::str::from_utf8(bytes).map_err(|_| fmt::Error)?;
    f.pad(text)
}
