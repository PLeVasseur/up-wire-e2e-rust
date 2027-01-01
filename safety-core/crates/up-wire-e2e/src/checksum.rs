// SPDX-License-Identifier: Apache-2.0
//! Reflected CRC-64/XZ, internal big-endian field codecs, and SHA-256 helpers.
//!
//! Corresponds to `UPProtocol.Spec.Safety.Checksum`, `UPProtocol.Spec.Wires.Profile`,
//! and `UPProtocol.Spec.Basics.Identity.sha256`.

/// Reflected CRC-64/XZ feedback polynomial (`0xc96c_5795_d787_0f42`).
pub const CRC64_XZ_POLYNOMIAL: u64 = 0xc96c_5795_d787_0f42;

/// Maximum FIPS 180-4 SHA-256 input length in octets (`2^61 - 1`).
///
/// Inputs of `2^61` octets or more have a bit length of at least `2^64`, which
/// cannot be represented in the 64-bit big-endian FIPS 180-4 length trailer.
pub const SHA256_MAX_BYTES: u64 = 0x1fff_ffff_ffff_ffff;

/// All 64 bits set (`u64::MAX`): the CRC-64/XZ initial register and final XOR mask.
///
/// Spelled as a literal: Aeneas `-impl-namespace` names `u64::MAX` `core.num.U64.impl.MAX`, which
/// the pinned Aeneas Lean library does not define.
pub(crate) const U64_ALL_ONES: u64 = 0xffff_ffff_ffff_ffff;

/// SHA-256 initial hash words (`FIPS 180-4`).
const SHA256_INITIAL_WORDS: [u32; 8] = [
    0x6a09_e667,
    0xbb67_ae85,
    0x3c6e_f372,
    0xa54f_f53a,
    0x510e_527f,
    0x9b05_688c,
    0x1f83_d9ab,
    0x5be0_cd19,
];

/// SHA-256 round constants (`FIPS 180-4`).
const SHA256_ROUND_CONSTANTS: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// Widen `usize` to `u64`. Exact because `lib.rs` permits only 32-bit and 64-bit targets.
#[must_use]
#[inline]
pub(crate) const fn usize_to_u64(value: usize) -> u64 {
    value as u64
}

/// Lossless `const` widening from `u8` to `u64`.
#[must_use]
#[inline]
pub(crate) const fn u8_to_u64(value: u8) -> u64 {
    u64::from_be_bytes([0, 0, 0, 0, 0, 0, 0, value])
}

/// Lossless `const` widening from `u32` to `u64`.
#[must_use]
#[inline]
pub(crate) const fn u32_to_u64(value: u32) -> u64 {
    let [b0, b1, b2, b3] = value.to_be_bytes();
    u64::from_be_bytes([0, 0, 0, 0, b0, b1, b2, b3])
}

/// Low 8 bits of a `u64` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u64_low_u8(value: u64) -> u8 {
    let [_, _, _, _, _, _, _, b7] = value.to_be_bytes();
    b7
}

/// Low 32 bits of a `u64` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u64_low_u32(value: u64) -> u32 {
    let [_, _, _, _, b4, b5, b6, b7] = value.to_be_bytes();
    u32::from_be_bytes([b4, b5, b6, b7])
}

/// Low 8 bits of a `u128` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u128_low_u8(value: u128) -> u8 {
    let [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b15] = value.to_be_bytes();
    b15
}

/// Low 16 bits of a `u128` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u128_low_u16(value: u128) -> u16 {
    let [_, _, _, _, _, _, _, _, _, _, _, _, _, _, b14, b15] = value.to_be_bytes();
    u16::from_be_bytes([b14, b15])
}

/// Low 32 bits of a `u128` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u128_low_u32(value: u128) -> u32 {
    let [_, _, _, _, _, _, _, _, _, _, _, _, b12, b13, b14, b15] = value.to_be_bytes();
    u32::from_be_bytes([b12, b13, b14, b15])
}

/// Low 64 bits of a `u128` without a narrowing `as` cast.
#[must_use]
#[inline]
pub(crate) const fn u128_low_u64(value: u128) -> u64 {
    let [_, _, _, _, _, _, _, _, b8, b9, b10, b11, b12, b13, b14, b15] = value.to_be_bytes();
    u64::from_be_bytes([b8, b9, b10, b11, b12, b13, b14, b15])
}

/// Encode a 16-bit unsigned integer in big-endian byte order (`Wires.writeBE 2`).
#[must_use]
#[inline]
pub(crate) const fn encode_u16_big_endian(value: u16) -> [u8; 2] {
    value.to_be_bytes()
}

/// Encode a 32-bit unsigned integer in big-endian byte order (`Wires.writeBE 4`).
#[must_use]
#[inline]
pub(crate) const fn encode_u32_big_endian(value: u32) -> [u8; 4] {
    value.to_be_bytes()
}

/// Encode the low 48 bits of `value` in big-endian byte order (`Wires.writeBE 6`).
#[must_use]
#[inline]
pub(crate) const fn encode_u48_big_endian(value: u64) -> [u8; 6] {
    let [_, _, b2, b3, b4, b5, b6, b7] = value.to_be_bytes();
    [b2, b3, b4, b5, b6, b7]
}

/// Encode a 64-bit unsigned integer in big-endian byte order (`Safety.bigEndian 8`).
#[must_use]
#[inline]
pub(crate) const fn encode_u64_big_endian(value: u64) -> [u8; 8] {
    value.to_be_bytes()
}

/// Encode the low 80 bits of `value` in big-endian byte order (`Wires.writeBE 10`).
#[must_use]
#[inline]
pub(crate) const fn encode_u80_big_endian(value: u128) -> [u8; 10] {
    let [_, _, _, _, _, _, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = value.to_be_bytes();
    [b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
}

/// Read an unsigned big-endian field at `offset` with `width` octets (`E2E.field`).
///
/// Exact for every `width <= 16`; truncates modulo `2^128` for wider slices.
#[must_use]
#[inline]
pub(crate) fn read_big_endian_field(frame: &[u8], offset: usize, width: usize) -> u128 {
    let tail = match frame.get(offset..) {
        Some(slice) => slice,
        None => return 0,
    };
    let mut acc: u128 = 0;
    let mut idx: usize = 0;
    while idx < width {
        match tail.get(idx) {
            Some(&octet) => {
                acc = acc.wrapping_mul(256).wrapping_add(u128::from(octet));
                idx = idx.saturating_add(1);
            }
            None => return acc,
        }
    }
    acc
}

/// Incremental reflected CRC-64/XZ calculator (`E2E.crc` / `Safety.crc`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct Crc64Xz {
    register: u64,
}

impl Crc64Xz {
    /// Initialize a fresh CRC-64/XZ calculator with the all-ones register.
    #[inline(always)]
    pub const fn initial() -> Self {
        Self {
            register: U64_ALL_ONES,
        }
    }

    /// Perform one reflected CRC-64/XZ bit step (`E2E.bitStep` / `Safety.crcBit`).
    #[must_use]
    #[inline]
    pub const fn step_bit(reg: u64) -> u64 {
        (reg >> 1) ^ if reg & 1 == 1 { CRC64_XZ_POLYNOMIAL } else { 0 }
    }

    /// Mix one octet into `reg` and advance eight reflected bit steps (`E2E.feed` / `Safety.crcByte`).
    #[must_use]
    #[inline]
    pub const fn feed_byte(reg: u64, octet: u8) -> u64 {
        let mut state = reg ^ u8_to_u64(octet);
        let mut bits: u64 = 8;
        while bits > 0 {
            state = Self::step_bit(state);
            bits = bits.saturating_sub(1);
        }
        state
    }

    /// Fold all octets of `bytes` into the running register.
    #[inline(always)]
    pub fn update(self, bytes: &[u8]) -> Self {
        let mut reg = self.register;
        let mut idx: usize = 0;
        while let Some(&octet) = bytes.get(idx) {
            reg = Self::feed_byte(reg, octet);
            idx = idx.saturating_add(1);
        }
        Self { register: reg }
    }

    /// Apply the final complement XOR (`^ u64::MAX`) to obtain the CRC-64/XZ value.
    #[must_use]
    #[inline(always)]
    pub const fn finalize(self) -> u64 {
        self.register ^ U64_ALL_ONES
    }

    /// Compute CRC-64/XZ over a single contiguous byte slice (`E2E.crc`).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::Crc64Xz;
    ///
    /// // The CRC-64/XZ check value.
    /// assert_eq!(Crc64Xz::compute(b"123456789"), 0x995d_c9bb_df19_39fa);
    /// // Splitting the input does not change the result.
    /// assert_eq!(Crc64Xz::compute_pair(b"1234", b"56789"), Crc64Xz::compute(b"123456789"));
    /// ```
    #[must_use]
    #[inline]
    pub fn compute(bytes: &[u8]) -> u64 {
        Self::initial().update(bytes).finalize()
    }

    /// Compute CRC-64/XZ over `head ++ tail` without copying.
    #[must_use]
    #[inline(always)]
    pub fn compute_pair(head: &[u8], tail: &[u8]) -> u64 {
        Self::initial().update(head).update(tail).finalize()
    }

    /// True iff `before` and `after` have equal length and differ in exactly one octet
    /// (`Safety.OctetFault`).
    #[must_use]
    pub fn single_octet_fault(before: &[u8], after: &[u8]) -> bool {
        if before.len() != after.len() {
            return false;
        }
        let mut idx: usize = 0;
        let mut changed = false;
        while let Some(&left) = before.get(idx) {
            let Some(&right) = after.get(idx) else {
                return false;
            };
            if left != right {
                if changed {
                    return false;
                }
                changed = true;
            }
            idx = idx.saturating_add(1);
        }
        changed
    }
}

/// CRC-64/XZ-tagged block carrying header, stored tag, and payload (`Safety.Block`).
///
/// This is an unvalidated wire carrier: integrity is established by [`Self::seal`] or
/// checked against untrusted wire data by [`Self::verify`].
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq, Hash))]
pub struct Crc64Block<'a> {
    /// Leading covered octets before the stored CRC tag.
    pub header: &'a [u8],
    /// Stored CRC-64/XZ tag.
    pub tag: u64,
    /// Trailing covered octets after the stored CRC tag.
    pub payload: &'a [u8],
}

impl<'a> Crc64Block<'a> {
    /// Seal `header` and `payload` with their CRC-64/XZ tag (`Safety.sealBlock`).
    ///
    /// # Examples
    ///
    /// ```
    /// use up_wire_e2e::Crc64Block;
    ///
    /// let block = Crc64Block::seal(b"head", b"payload");
    /// assert!(block.verify());
    /// let (head, tag, payload) = block.serialize();
    /// assert_eq!((head, payload), (&b"head"[..], &b"payload"[..]));
    /// assert_eq!(u64::from_be_bytes(tag), block.tag);
    /// // One flipped tag bit is detected.
    /// let corrupted = Crc64Block { tag: block.tag ^ 1, ..block };
    /// assert!(!corrupted.verify());
    /// ```
    pub fn seal(header: &'a [u8], payload: &'a [u8]) -> Self {
        Self {
            header,
            tag: Crc64Xz::compute_pair(header, payload),
            payload,
        }
    }

    /// Verify that `tag` equals the CRC-64/XZ over `header ++ payload`.
    #[must_use]
    pub fn verify(&self) -> bool {
        Crc64Xz::compute_pair(self.header, self.payload) == self.tag
    }

    /// Return the two covered byte segments in coverage order (`Safety.covered`).
    #[must_use]
    pub const fn covered(&self) -> (&'a [u8], &'a [u8]) {
        (self.header, self.payload)
    }

    /// Return the scatter/gather wire segments with the big-endian tag inserted (`Safety.serialize`).
    #[must_use]
    pub const fn serialize(&self) -> (&'a [u8], [u8; 8], &'a [u8]) {
        (self.header, encode_u64_big_endian(self.tag), self.payload)
    }
}

// The register is a CRC over the input so far, which would fingerprint a short secret.
#[cfg(not(charon))]
impl core::fmt::Debug for Crc64Xz {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Crc64Xz").finish_non_exhaustive()
    }
}

// Lengths only: a payload may carry a credential, and its tag would fingerprint it.
#[cfg(not(charon))]
impl core::fmt::Debug for Crc64Block<'_> {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Crc64Block")
            .field("header_len", &self.header.len())
            .field("payload_len", &self.payload.len())
            .finish()
    }
}

fn sha256_round_constant(idx: usize) -> u32 {
    match SHA256_ROUND_CONSTANTS.get(idx) {
        Some(&word) => word,
        None => 0,
    }
}

fn sha256_small_sigma0(word: u32) -> u32 {
    word.rotate_right(7) ^ word.rotate_right(18) ^ (word >> 3)
}

fn sha256_small_sigma1(word: u32) -> u32 {
    word.rotate_right(17) ^ word.rotate_right(19) ^ (word >> 10)
}

fn sha256_big_sigma0(word: u32) -> u32 {
    word.rotate_right(2) ^ word.rotate_right(13) ^ word.rotate_right(22)
}

fn sha256_big_sigma1(word: u32) -> u32 {
    word.rotate_right(6) ^ word.rotate_right(11) ^ word.rotate_right(25)
}

fn sha256_choose(e_word: u32, f_word: u32, g_word: u32) -> u32 {
    (e_word & f_word) ^ (!e_word & g_word)
}

fn sha256_majority(a_word: u32, b_word: u32, c_word: u32) -> u32 {
    (a_word & b_word) ^ (a_word & c_word) ^ (b_word & c_word)
}

fn sha256_word_at(block: &[u8], offset: usize) -> u32 {
    u128_low_u32(read_big_endian_field(block, offset, 4))
}

/// Compress one 64-byte SHA-256 block using a 16-word sliding schedule.
fn sha256_compress(state: &[u32; 8], block: &[u8]) -> [u32; 8] {
    let (mut w0, mut w1, mut w2, mut w3) = (
        sha256_word_at(block, 0),
        sha256_word_at(block, 4),
        sha256_word_at(block, 8),
        sha256_word_at(block, 12),
    );
    let (mut w4, mut w5, mut w6, mut w7) = (
        sha256_word_at(block, 16),
        sha256_word_at(block, 20),
        sha256_word_at(block, 24),
        sha256_word_at(block, 28),
    );
    let (mut w8, mut w9, mut w10, mut w11) = (
        sha256_word_at(block, 32),
        sha256_word_at(block, 36),
        sha256_word_at(block, 40),
        sha256_word_at(block, 44),
    );
    let (mut w12, mut w13, mut w14, mut w15) = (
        sha256_word_at(block, 48),
        sha256_word_at(block, 52),
        sha256_word_at(block, 56),
        sha256_word_at(block, 60),
    );
    let [h0, h1, h2, h3, h4, h5, h6, h7] = *state;
    let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h) = (h0, h1, h2, h3, h4, h5, h6, h7);
    let mut round: usize = 0;
    while round < 64 {
        let temp = h
            .wrapping_add(sha256_big_sigma1(e))
            .wrapping_add(sha256_choose(e, f, g))
            .wrapping_add(sha256_round_constant(round))
            .wrapping_add(w0);
        let next_a = temp
            .wrapping_add(sha256_big_sigma0(a))
            .wrapping_add(sha256_majority(a, b, c));
        let next_e = d.wrapping_add(temp);
        (a, b, c, d, e, f, g, h) = (next_a, a, b, c, next_e, e, f, g);
        let next_w = w0
            .wrapping_add(sha256_small_sigma0(w1))
            .wrapping_add(w9)
            .wrapping_add(sha256_small_sigma1(w14));
        (
            w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        ) = (
            w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, next_w,
        );
        round = round.saturating_add(1);
    }
    [
        h0.wrapping_add(a),
        h1.wrapping_add(b),
        h2.wrapping_add(c),
        h3.wrapping_add(d),
        h4.wrapping_add(e),
        h5.wrapping_add(f),
        h6.wrapping_add(g),
        h7.wrapping_add(h),
    ]
}

fn sha256_compress_at(state: &[u32; 8], bytes: &[u8], offset: usize) -> [u32; 8] {
    match bytes.get(offset..) {
        Some(block) => sha256_compress(state, block),
        None => *state,
    }
}

fn sha256_pad_byte(tail: &[u8], bit_len: u64, pos: usize) -> u8 {
    let rem = tail.len();
    if pos < rem {
        return match tail.get(pos) {
            Some(&octet) => octet,
            None => 0,
        };
    }
    if pos == rem {
        return 0x80;
    }
    let limit: usize = if rem < 56 { 64 } else { 128 };
    let len_start = limit.saturating_sub(8);
    if pos >= limit || pos < len_start {
        return 0;
    }
    let len_octets = encode_u64_big_endian(bit_len);
    match len_octets.get(pos.saturating_sub(len_start)) {
        Some(&octet) => octet,
        None => 0,
    }
}

fn sha256_pad_blocks(tail: &[u8], bit_len: u64) -> [u8; 128] {
    let mut padded = [0u8; 128];
    let mut pos: usize = 0;
    while pos < 128 {
        if let Some(slot) = padded.get_mut(pos) {
            *slot = sha256_pad_byte(tail, bit_len, pos);
        }
        pos = pos.saturating_add(1);
    }
    padded
}

fn sha256_finish(state: &[u32; 8], tail: &[u8], bit_len: u64) -> [u8; 32] {
    let padded = sha256_pad_blocks(tail, bit_len);
    let mid = sha256_compress_at(state, &padded, 0);
    let final_state = if tail.len() >= 56 {
        sha256_compress_at(&mid, &padded, 64)
    } else {
        mid
    };
    let [w0, w1, w2, w3, w4, w5, w6, w7] = final_state;
    let [a0, a1, a2, a3] = encode_u32_big_endian(w0);
    let [b0, b1, b2, b3] = encode_u32_big_endian(w1);
    let [c0, c1, c2, c3] = encode_u32_big_endian(w2);
    let [d0, d1, d2, d3] = encode_u32_big_endian(w3);
    let [e0, e1, e2, e3] = encode_u32_big_endian(w4);
    let [f0, f1, f2, f3] = encode_u32_big_endian(w5);
    let [g0, g1, g2, g3] = encode_u32_big_endian(w6);
    let [h0, h1, h2, h3] = encode_u32_big_endian(w7);
    [
        a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3, e0, e1, e2, e3, f0, f1, f2,
        f3, g0, g1, g2, g3, h0, h1, h2, h3,
    ]
}

/// Compute SHA-256 over `bytes` (`UPProtocol.Wires.E2E.sha256`).
///
/// Returns `None` if `bytes.len() > SHA256_MAX_BYTES` (`>= 2^61` octets), refusing inputs
/// whose bit length would overflow the 64-bit FIPS 180-4 length trailer.
///
/// # Examples
///
/// ```
/// use up_wire_e2e::sha256;
///
/// let digest = sha256(b"abc").expect("short input fits in 64-bit bit length");
/// assert_eq!(digest[..4], [0xba, 0x78, 0x16, 0xbf]);
/// assert_eq!(digest[28..], [0xf2, 0x00, 0x15, 0xad]);
/// ```
#[must_use]
pub fn sha256(bytes: &[u8]) -> Option<[u8; 32]> {
    let total = bytes.len();
    let bit_len = match usize_to_u64(total).checked_mul(8) {
        Some(bits) => bits,
        None => return None,
    };
    let full_blocks = total >> 6;
    let mut state = SHA256_INITIAL_WORDS;
    let mut block_idx: usize = 0;
    while block_idx < full_blocks {
        state = sha256_compress_at(&state, bytes, block_idx << 6);
        block_idx = block_idx.saturating_add(1);
    }
    match bytes.get(full_blocks << 6..) {
        Some(tail) => Some(sha256_finish(&state, tail, bit_len)),
        None => Some(sha256_finish(&state, &[], bit_len)),
    }
}
