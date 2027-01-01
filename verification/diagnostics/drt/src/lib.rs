// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for `up-wire-e2e`.
//!
//! Generates 660 deterministic randomized + adversarial boundary vectors across CRC-64/XZ &
//! SHA-256 checksums, canonical Data-ID derivation and authority validation, checked stamps &
//! RPC response rows, E2E Profile 1 protect/verify/echo framing, 64-position RW1 replay window
//! monotonicity & atomic `admit`, and `E2eEnvelope` (`up_core::WireEnvelope`) framing, evaluates
//! every vector through `up-wire-e2e`, and cross-checks 100% verdict-for-verdict agreement
//! against the compiled Lean 4 `up-wire-e2e-drt` oracle (`UPProtocol.Spec.Wires.Profile`,
//! `UPProtocol.Spec.Wires.Identity`, `UPProtocol.Spec.Wires.Window`, and
//! `UPProtocol.Spec.Safety.Checksum`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_core::wire::{WireCodec, WireEnvelope, decode_framed, encode_framed};
use up_core::{RefusalCode, UCode, UStatusCode, WireFormatId};
use up_wire_e2e::{
    AdmitError, COUNTER_BOUND, CRC64_XZ_POLYNOMIAL, CanonicalEndpoint, CoveredFrame, Crc64Block,
    Crc64Xz, DataId, DataIdError, DataIdTuple, E2eEnvelope, E2eError, E2eProfile1, EchoError,
    EndpointError, FrameKind, INCARNATION_BOUND, Incarnation, OriginKind, RefusalKind,
    ReplayRefusal, ReplayRoute, ReplayWindow, ReplyDescriptor, ReplyExpectation, ReplyOutcome,
    ResponseFields, RouteResources, SequenceCounter, SequenceStamp, SlotExpectation, StartMillis,
    sha256,
};

/// Fixed seed (`"UPWIREE2"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5749_5245_4532;

/// Total number of deterministic vectors enforced by the DRT harness (`>= 600`).
pub const TOTAL_VECTORS: usize = 660;

/// Number of perturbed-input live-oracle negative control probes (one per category).
pub const LIVE_NEGATIVE_CONTROLS: usize = 6;

const CHECKSUM_VECTORS: usize = 110;
const DATAID_VECTORS: usize = 110;
const STAMP_RESP_VECTORS: usize = 100;
const PROFILE1_VECTORS: usize = 120;
const REPLAY_VECTORS: usize = 110;
const ENVELOPE_VECTORS: usize = 110;

const ALL_REFUSAL_CODES: [RefusalCode; 16] = [
    RefusalCode::CANCELLED,
    RefusalCode::UNKNOWN,
    RefusalCode::INVALID_ARGUMENT,
    RefusalCode::DEADLINE_EXCEEDED,
    RefusalCode::NOT_FOUND,
    RefusalCode::ALREADY_EXISTS,
    RefusalCode::PERMISSION_DENIED,
    RefusalCode::RESOURCE_EXHAUSTED,
    RefusalCode::FAILED_PRECONDITION,
    RefusalCode::ABORTED,
    RefusalCode::OUT_OF_RANGE,
    RefusalCode::UNIMPLEMENTED,
    RefusalCode::INTERNAL,
    RefusalCode::UNAVAILABLE,
    RefusalCode::DATA_LOSS,
    RefusalCode::UNAUTHENTICATED,
];

const ALL_REFUSAL_KINDS: [RefusalKind; 7] = [
    RefusalKind::Stale,
    RefusalKind::Duplicate,
    RefusalKind::OutOfWindow,
    RefusalKind::BelowFloor,
    RefusalKind::Contended,
    RefusalKind::Retired,
    RefusalKind::Older,
];

const ALL_REPLAY_REFUSALS: [ReplayRefusal; 8] = [
    ReplayRefusal::BelowFloor,
    ReplayRefusal::OutOfWindow,
    ReplayRefusal::Duplicate,
    ReplayRefusal::LateTopic,
    ReplayRefusal::Stale,
    ReplayRefusal::Retired,
    ReplayRefusal::Older,
    ReplayRefusal::Contended,
];

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `checksum_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-wire-e2e`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-wire-e2e` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-wire-e2e`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn next_u8(&mut self) -> u8 {
        u8::try_from(self.next_u64() & 0xff).unwrap_or(0)
    }

    fn next_u16(&mut self) -> u16 {
        u16::try_from(self.next_u64() & 0xffff).unwrap_or(0)
    }

    fn next_u32(&mut self) -> u32 {
        u32::try_from(self.next_u64() & 0xffff_ffff).unwrap_or(0)
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn range_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn pick_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.next_u8());
        }
        out
    }

    fn pick_bytes_up_to(&mut self, bound: usize) -> Vec<u8> {
        let len = self.range_usize(bound);
        self.pick_bytes(len)
    }

    fn pick_counter(&mut self) -> u64 {
        match self.range_u64(10) {
            0 => 0,
            1 => 1,
            2 => COUNTER_BOUND - 1,
            3 => self.range_u64(256),
            _ => self.next_u64() & (COUNTER_BOUND - 1),
        }
    }

    fn pick_incarnation(&mut self) -> u128 {
        match self.range_u64(10) {
            0 => 0,
            1 => 1,
            2 => INCARNATION_BOUND - 1,
            _ => {
                let hi = u128::from(self.next_u64() & (COUNTER_BOUND - 1));
                let lo = u128::from(self.next_u32());
                (hi << 32) | lo
            }
        }
    }

    fn pick_outcome(&mut self) -> ReplyOutcome {
        match self.range_u64(4) {
            0 => ReplyOutcome::Value,
            1 => {
                let idx = self.range_usize(ALL_REFUSAL_CODES.len());
                let code = ALL_REFUSAL_CODES
                    .get(idx)
                    .copied()
                    .unwrap_or(RefusalCode::ABORTED);
                ReplyOutcome::Failed(code)
            }
            2 => {
                let idx = self.range_usize(ALL_REFUSAL_KINDS.len());
                let kind = ALL_REFUSAL_KINDS
                    .get(idx)
                    .copied()
                    .unwrap_or(RefusalKind::Duplicate);
                ReplyOutcome::FinalRefusal(kind)
            }
            _ => {
                let idx = self.range_usize(ALL_REFUSAL_KINDS.len());
                let kind = ALL_REFUSAL_KINDS
                    .get(idx)
                    .copied()
                    .unwrap_or(RefusalKind::Stale);
                ReplyOutcome::AdvisoryRefusal(kind)
            }
        }
    }

    fn pick_valid_host_authority(&mut self) -> Vec<u8> {
        const HOST_CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789-._~";
        match self.range_u64(8) {
            0 => Vec::new(),
            1 => {
                // Canonical expanded lowercase IPv6 literal (`[xxxx:xxxx:...:xxxx]`).
                let mut s = String::from("[");
                for g in 0..8 {
                    if g > 0 {
                        s.push(':');
                    }
                    let word = self.next_u16();
                    let _ = write!(s, "{word:04x}");
                }
                s.push(']');
                s.into_bytes()
            }
            2 => {
                // Canonical lowercase IPvFuture literal.
                const TAIL_CHARS: &[u8] = b"abcdefghijklmnopqrstuvwxyz0123456789-._~!$&'()*+,;=:";
                let ver_len = self.range_usize(3) + 1;
                let tail_len = self.range_usize(8) + 1;
                let mut out = vec![b'[', b'v'];
                for _ in 0..ver_len {
                    let nib = self.range_usize(16);
                    let ch = b"0123456789abcdef".get(nib).copied().unwrap_or(b'0');
                    out.push(ch);
                }
                out.push(b'.');
                for _ in 0..tail_len {
                    let idx = self.range_usize(TAIL_CHARS.len());
                    out.push(TAIL_CHARS.get(idx).copied().unwrap_or(b'a'));
                }
                out.push(b']');
                out
            }
            _ => {
                let len = self.range_usize(20) + 1;
                let mut out = Vec::with_capacity(len);
                for _ in 0..len {
                    let idx = self.range_usize(HOST_CHARS.len());
                    out.push(HOST_CHARS.get(idx).copied().unwrap_or(b'a'));
                }
                out
            }
        }
    }

    fn pick_valid_topic_res(&mut self) -> u16 {
        match self.range_u64(4) {
            0 => 0x8000,
            1 => 0xfffe,
            _ => {
                let span = 0xfffe_u64 - 0x8000_u64 + 1;
                u16::try_from(0x8000_u64 + self.range_u64(span)).unwrap_or(0x8001)
            }
        }
    }

    fn pick_valid_method_res(&mut self) -> u16 {
        match self.range_u64(4) {
            0 => 1,
            1 => 0x7fff,
            _ => u16::try_from(1 + self.range_u64(0x7fff)).unwrap_or(1),
        }
    }
}

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn fmt_hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn fmt_nat_list_u32(vals: &[DataId]) -> String {
    let mut out = vals.len().to_string();
    for v in vals {
        let _ = write!(out, " {}", v.raw);
    }
    out
}

fn fmt_endpoint_error(err: EndpointError) -> &'static str {
    match err {
        EndpointError::AuthorityTooLong => "authority_too_long",
        EndpointError::AuthorityNotAscii => "authority_not_ascii",
        EndpointError::InvalidAuthority => "invalid_authority",
        EndpointError::ReservedType => "reserved_type",
        EndpointError::ReservedInstance => "reserved_instance",
        EndpointError::ReservedMajorVersion => "reserved_major",
        EndpointError::ReservedResource => "reserved_resource",
    }
}

fn fmt_data_id_error(err: DataIdError) -> String {
    match err {
        DataIdError::UnknownKind => "err:unknown_kind".to_owned(),
        DataIdError::MissingSink => "err:missing_sink".to_owned(),
        DataIdError::UnexpectedSink => "err:unexpected_sink".to_owned(),
        DataIdError::SourceResource => "err:source_resource".to_owned(),
        DataIdError::RouteResource => "err:route_resource".to_owned(),
        DataIdError::SinkResource => "err:sink_resource".to_owned(),
        DataIdError::Source(e) => format!("err:source:{}", fmt_endpoint_error(e)),
        DataIdError::Sink(e) => format!("err:sink:{}", fmt_endpoint_error(e)),
    }
}

fn fmt_e2e_fault(err: E2eError) -> Result<&'static str, String> {
    match err {
        E2eError::Corrupt => Ok("corrupt"),
        E2eError::UndeclaredId => Ok("undeclared"),
        E2eError::IdentityMismatch => Ok("mismatch"),
        other => Err(format!("unexpected non-fault E2eError: {other:?}")),
    }
}

fn fmt_replay_refusal(r: ReplayRefusal) -> &'static str {
    match r {
        ReplayRefusal::BelowFloor => "below_floor",
        ReplayRefusal::OutOfWindow => "out_of_window",
        ReplayRefusal::Duplicate => "duplicate",
        ReplayRefusal::LateTopic => "late_topic",
        ReplayRefusal::Stale => "stale",
        ReplayRefusal::Retired => "retired",
        ReplayRefusal::Older => "older",
        ReplayRefusal::Contended => "contended",
    }
}

fn fmt_outcome(outcome: ReplyOutcome) -> String {
    let f = outcome.to_fields();
    let tag = match outcome {
        ReplyOutcome::Value => "value",
        ReplyOutcome::Failed(_) => "failed",
        ReplyOutcome::FinalRefusal(_) => "final",
        ReplyOutcome::AdvisoryRefusal(_) => "advisory",
    };
    format!("{tag}:{}:{}:{}", f.result, f.status, f.refusal)
}

fn fmt_echo_res(res: Result<(), EchoError>) -> &'static str {
    match res {
        Ok(()) => "ok",
        Err(EchoError::NotAResponse) => "err:not_a_response",
        Err(EchoError::ClientMismatch) => "err:client_mismatch",
        Err(EchoError::StampMismatch) => "err:stamp_mismatch",
        Err(EchoError::StatusMismatch) => "err:status_mismatch",
    }
}

fn make_stamp(ctr: u64, inc: u128) -> Result<SequenceStamp, String> {
    let c = SequenceCounter::new(ctr).map_err(|e| format!("invalid counter {ctr}: {e}"))?;
    let i = Incarnation::new(inc).map_err(|e| format!("invalid incarnation {inc}: {e}"))?;
    Ok(SequenceStamp::new(c, i))
}

fn seal_origin_bytes(
    kind: OriginKind,
    id: DataId,
    ctr: u64,
    inc: u128,
    payload: &[u8],
) -> Result<Vec<u8>, String> {
    let st = make_stamp(ctr, inc)?;
    let hdr = E2eProfile1::protect_origin(kind, id, st, payload)
        .map_err(|e| format!("protect_origin failed: {e}"))?;
    let mut frame = Vec::with_capacity(hdr.byte_len() + payload.len());
    frame.extend_from_slice(hdr.as_bytes());
    frame.extend_from_slice(payload);
    Ok(frame)
}

fn seal_reply_bytes(
    server_id: DataId,
    client_id: DataId,
    ctr: u64,
    inc: u128,
    outcome: ReplyOutcome,
    payload: &[u8],
) -> Result<Vec<u8>, String> {
    let st = make_stamp(ctr, inc)?;
    let desc = ReplyDescriptor {
        server_id,
        client_id,
        sent_stamp: st,
        outcome,
    };
    let hdr = E2eProfile1::protect_reply(&desc, payload)
        .map_err(|e| format!("protect_reply failed: {e}"))?;
    let mut frame = Vec::with_capacity(hdr.byte_len() + payload.len());
    frame.extend_from_slice(hdr.as_bytes());
    frame.extend_from_slice(payload);
    Ok(frame)
}

fn recompute_frame_crc(kind: FrameKind, frame: &mut [u8]) -> Result<(), String> {
    let crc_off = kind.crc_offset();
    let hdr_sz = kind.header_size();
    let front = frame
        .get(..crc_off)
        .ok_or_else(|| "frame shorter than crc_offset".to_owned())?;
    let payload = frame
        .get(hdr_sz..)
        .ok_or_else(|| "frame shorter than header_size".to_owned())?;
    let crc = Crc64Xz::compute_pair(front, payload).to_be_bytes();
    let slot = frame
        .get_mut(crc_off..hdr_sz)
        .ok_or_else(|| "frame missing CRC slot".to_owned())?;
    slot.copy_from_slice(&crc);
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Category 1: checksum (110 vectors)                                         */
/* -------------------------------------------------------------------------- */

struct ChecksumParams {
    reg: u64,
    octet: u8,
    head: Vec<u8>,
    tail: Vec<u8>,
    tag: u64,
    other: Vec<u8>,
}

fn eval_checksum_case(id: String, p: &ChecksumParams) -> Result<DrtCase, String> {
    let step_bit = Crc64Xz::step_bit(p.reg);
    let feed_byte = Crc64Xz::feed_byte(p.reg, p.octet);

    let mut full = Vec::with_capacity(p.head.len() + p.tail.len());
    full.extend_from_slice(&p.head);
    full.extend_from_slice(&p.tail);

    let crc_pair = Crc64Xz::compute_pair(&p.head, &p.tail);
    let crc_contig = Crc64Xz::compute(&full);
    let crc_inc = Crc64Xz::initial()
        .update(&p.head)
        .update(&p.tail)
        .finalize();
    if crc_pair != crc_contig || crc_pair != crc_inc {
        return Err(format!(
            "{id}: CRC compute consistency violated ({crc_pair} vs {crc_contig} vs {crc_inc})"
        ));
    }

    let sealed = Crc64Block::seal(&p.head, &p.tail);
    if !sealed.verify() || sealed.tag != crc_pair {
        return Err(format!("{id}: Crc64Block::seal internal invariant failed"));
    }
    let (cov_h, cov_p) = sealed.covered();
    if cov_h != p.head.as_slice() || cov_p != p.tail.as_slice() {
        return Err(format!("{id}: Crc64Block::covered mismatch"));
    }
    let (sh, st, sp) = sealed.serialize();
    let mut ser_bytes = Vec::with_capacity(sh.len() + 8 + sp.len());
    ser_bytes.extend_from_slice(sh);
    ser_bytes.extend_from_slice(&st);
    ser_bytes.extend_from_slice(sp);

    let candidate_blk = Crc64Block {
        header: &p.head,
        tag: p.tag,
        payload: &p.tail,
    };
    let verify_ok = candidate_blk.verify();

    let single_fault = Crc64Xz::single_octet_fault(&full, &p.other);
    if single_fault && Crc64Xz::compute(&p.other) == crc_pair {
        return Err(format!(
            "{id}: CRC-64/XZ failed to detect single-octet fault"
        ));
    }

    let digest = sha256(&full).ok_or_else(|| format!("{id}: sha256 returned None"))?;
    let id_prefix = DataId::from_digest(&digest);

    let input = format!(
        "checksum {id} {} {} {} {} {} {}",
        p.reg,
        p.octet,
        fmt_hex(&p.head),
        fmt_hex(&p.tail),
        p.tag,
        fmt_hex(&p.other)
    );
    let rust_verdict = format!(
        "checksum {id} {step_bit} {feed_byte} {crc_pair} {} {} {} {} {} {}",
        sealed.tag,
        fmt_hex(&ser_bytes),
        b_str(verify_ok),
        b_str(single_fault),
        fmt_hex(&digest),
        id_prefix.raw
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_checksum_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params: Vec<ChecksumParams> = Vec::with_capacity(CHECKSUM_VECTORS);

    // Boundary cases covering FIPS SHA-256 vectors, CRC-64/XZ check value, block boundaries,
    // Crc64Block verify true/false, and single_octet_fault true/false.
    let crc_check_val = Crc64Xz::compute(b"123456789");
    params.push(ChecksumParams {
        reg: 0,
        octet: 0,
        head: vec![],
        tail: vec![],
        tag: Crc64Xz::compute(&[]),
        other: vec![],
    });
    params.push(ChecksumParams {
        reg: 1,
        octet: 0xff,
        head: b"abc".to_vec(),
        tail: vec![],
        tag: Crc64Xz::compute(b"abc"),
        other: b"abd".to_vec(),
    });
    params.push(ChecksumParams {
        reg: u64::MAX,
        octet: 0x55,
        head: b"1234".to_vec(),
        tail: b"56789".to_vec(),
        tag: crc_check_val,
        other: b"123456788".to_vec(),
    });
    params.push(ChecksumParams {
        reg: CRC64_XZ_POLYNOMIAL,
        octet: 0xaa,
        head: b"123456789".to_vec(),
        tail: vec![],
        tag: crc_check_val ^ 1,
        other: b"923456788".to_vec(), // 2-byte diff
    });
    params.push(ChecksumParams {
        reg: 0x8000_0000_0000_0000,
        octet: 1,
        head: vec![],
        tail: b"123456789".to_vec(),
        tag: crc_check_val ^ 0x8000_0000_0000_0000,
        other: b"12345678".to_vec(), // shorter
    });
    params.push(ChecksumParams {
        reg: 0x0123_4567_89ab_cdef,
        octet: 0x80,
        head: vec![0x42],
        tail: vec![],
        tag: Crc64Xz::compute(&[0x42]),
        other: vec![0x43],
    });

    // Exact SHA-256 block-padding boundaries: 55, 56, 63, 64, 65, 119, 120, 127, 128, 129, 135.
    for (i, &len) in [55usize, 56, 63, 64, 65, 119, 120, 127, 128, 129, 135]
        .iter()
        .enumerate()
    {
        let full = rng.pick_bytes(len);
        let split = len / 2;
        let head = full.get(..split).unwrap_or(&[]).to_vec();
        let tail = full.get(split..).unwrap_or(&[]).to_vec();
        let crc = Crc64Xz::compute(&full);
        let tag = if i % 2 == 0 { crc } else { crc ^ 0x00ff };
        let mut other = full.clone();
        if i % 3 == 0 {
            if let Some(slot) = other.first_mut() {
                *slot ^= 0x01;
            }
        } else if i % 3 == 1 {
            if let Some(slot) = other.last_mut() {
                *slot ^= 0x80;
            }
        } else if let Some(slot) = other.get_mut(split) {
            *slot ^= 0x04;
            if let Some(slot2) = other.get_mut(0) {
                *slot2 ^= 0x02;
            }
        }
        params.push(ChecksumParams {
            reg: rng.next_u64(),
            octet: rng.next_u8(),
            head,
            tail,
            tag,
            other,
        });
    }

    // Randomized vectors up to CHECKSUM_VECTORS.
    while params.len() < CHECKSUM_VECTORS {
        let h_len = rng.range_usize(68);
        let t_len = rng.range_usize(68);
        let head = rng.pick_bytes(h_len);
        let tail = rng.pick_bytes(t_len);
        let mut full = Vec::with_capacity(h_len + t_len);
        full.extend_from_slice(&head);
        full.extend_from_slice(&tail);
        let crc = Crc64Xz::compute(&full);
        let tag = if rng.next_bool() {
            crc
        } else {
            crc ^ (1u64 << rng.range_u64(64))
        };
        let other = match rng.range_u64(5) {
            0 => full.clone(),
            1 | 2 if !full.is_empty() => {
                let mut mutated = full.clone();
                let pos = rng.range_usize(mutated.len());
                let delta = u8::try_from(rng.range_u64(255) + 1).unwrap_or(1);
                if let Some(slot) = mutated.get_mut(pos) {
                    *slot ^= delta;
                }
                mutated
            }
            3 if full.len() >= 2 => {
                let mut mutated = full.clone();
                let p1 = rng.range_usize(mutated.len());
                let p2 = (p1 + 1) % mutated.len();
                if let Some(s1) = mutated.get_mut(p1) {
                    *s1 ^= 0x01;
                }
                if let Some(s2) = mutated.get_mut(p2) {
                    *s2 ^= 0x02;
                }
                mutated
            }
            _ => rng.pick_bytes_up_to(full.len() + 4),
        };
        params.push(ChecksumParams {
            reg: rng.next_u64(),
            octet: rng.next_u8(),
            head,
            tail,
            tag,
            other,
        });
    }

    let mut out = Vec::with_capacity(CHECKSUM_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_checksum_case(format!("checksum_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 2: dataid (110 vectors)                                           */
/* -------------------------------------------------------------------------- */

#[derive(Clone)]
struct EpSpec {
    authority: Vec<u8>,
    type_id: u16,
    instance_id: u16,
    major_version: u8,
    resource_id: u16,
}

impl EpSpec {
    fn as_ep(&self) -> CanonicalEndpoint<'_> {
        CanonicalEndpoint {
            authority: &self.authority,
            type_id: self.type_id,
            instance_id: self.instance_id,
            major_version: self.major_version,
            resource_id: self.resource_id,
        }
    }

    fn fmt_input(&self) -> String {
        format!(
            "{} {} {} {} {}",
            fmt_hex(&self.authority),
            self.type_id,
            self.instance_id,
            self.major_version,
            self.resource_id
        )
    }
}

struct DataIdParams {
    kind_tag: u8,
    route_res: u16,
    src: EpSpec,
    sink: Option<EpSpec>,
}

fn eval_ep(ep: CanonicalEndpoint<'_>) -> String {
    match ep.encode_bytes() {
        Ok(enc) => {
            let mut raw = Vec::with_capacity(1 + enc.authority_bytes().len() + 7);
            raw.push(enc.authority_len());
            raw.extend_from_slice(enc.authority_bytes());
            raw.extend_from_slice(&enc.field_octets());
            format!("ok:{}", fmt_hex(&raw))
        }
        Err(err) => format!("err:{}", fmt_endpoint_error(err)),
    }
}

fn eval_dataid_case(id: String, p: &DataIdParams) -> Result<DrtCase, String> {
    let src_ep = p.src.as_ep();
    let sink_ep = p.sink.as_ref().map(EpSpec::as_ep);

    // Cross-check resource classifiers.
    let _ = DataIdTuple::is_topic_resource(p.route_res);
    let _ = DataIdTuple::is_method_resource(p.route_res);

    let res_check = DataIdTuple::check_wire_resources(
        p.kind_tag,
        RouteResources {
            source: p.src.resource_id,
            route: p.route_res,
            sink: p.sink.as_ref().map(|s| s.resource_id),
        },
    );
    let res_str = match res_check {
        Ok(()) => "ok".to_owned(),
        Err(e) => fmt_data_id_error(e),
    };

    let src_str = eval_ep(src_ep);
    let sink_str = match sink_ep {
        None => "-".to_owned(),
        Some(s) => eval_ep(s),
    };

    let tuple_res = DataIdTuple::from_wire_tag(p.kind_tag, src_ep, p.route_res, sink_ep);
    let derive_res = DataId::derive_from_wire_tag(p.kind_tag, src_ep, p.route_res, sink_ep);

    // Cross-check typed constructors against `from_wire_tag`.
    match (p.kind_tag, sink_ep) {
        (1, None) => {
            if DataIdTuple::for_publish(src_ep, p.route_res) != tuple_res
                || DataId::derive_publish(src_ep, p.route_res) != derive_res
            {
                return Err(format!("{id}: publish typed constructor diverged"));
            }
        }
        (2, Some(s)) => {
            if DataIdTuple::for_request(src_ep, p.route_res, s) != tuple_res
                || DataId::derive_request(src_ep, p.route_res, s) != derive_res
            {
                return Err(format!("{id}: request typed constructor diverged"));
            }
        }
        (3, None) => {
            if DataIdTuple::for_response(src_ep, p.route_res) != tuple_res
                || DataId::derive_response(src_ep, p.route_res) != derive_res
            {
                return Err(format!("{id}: response typed constructor diverged"));
            }
        }
        (4, Some(s))
            if DataIdTuple::for_notification(src_ep, p.route_res, s) != tuple_res
                || DataId::derive_notification(src_ep, p.route_res, s) != derive_res =>
        {
            return Err(format!("{id}: notification typed constructor diverged"));
        }
        _ => {}
    }

    let tuple_str = match (tuple_res, derive_res) {
        (Ok(tuple), Ok(derived)) => {
            if tuple.kind_tag() != p.kind_tag
                || tuple.route_octets() != p.route_res.to_be_bytes()
                || tuple.derive_id() != derived
                || derived.to_big_endian() != derived.raw.to_be_bytes()
            {
                return Err(format!("{id}: DataIdTuple accessor consistency failed"));
            }
            let mat = tuple.materialize();
            format!("ok:{}:{}", fmt_hex(mat.as_bytes()), derived.raw)
        }
        (Err(e1), Err(e2)) if e1 == e2 => fmt_data_id_error(e1),
        (r1, r2) => {
            return Err(format!(
                "{id}: DataIdTuple::from_wire_tag ({r1:?}) != DataId::derive_from_wire_tag ({r2:?})"
            ));
        }
    };

    let input = match &p.sink {
        None => format!(
            "dataid {id} {} {} {} 0",
            p.kind_tag,
            p.route_res,
            p.src.fmt_input()
        ),
        Some(s) => format!(
            "dataid {id} {} {} {} 1 {}",
            p.kind_tag,
            p.route_res,
            p.src.fmt_input(),
            s.fmt_input()
        ),
    };
    let rust_verdict = format!("dataid {id} {res_str} {src_str} {sink_str} {tuple_str}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn valid_ep(authority: &[u8], resource_id: u16) -> EpSpec {
    EpSpec {
        authority: authority.to_vec(),
        type_id: 0x1234,
        instance_id: 1,
        major_version: 2,
        resource_id,
    }
}

fn build_dataid_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params: Vec<DataIdParams> = Vec::with_capacity(DATAID_VECTORS);

    // 1. Valid across all 4 kinds and all 4 canonical authority syntaxes (empty, host, IPv6, IPvFuture).
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8000,
        src: valid_ep(b"", 0x8000),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0xfffe,
        src: EpSpec {
            authority: b"veh-01.example_~".to_vec(),
            type_id: 0,
            instance_id: 1,
            major_version: 0,
            resource_id: 0xfffe,
        },
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: EpSpec {
            authority: vec![b'a'; 128],
            type_id: 0xfffe,
            instance_id: 0xfffe,
            major_version: 0xfe,
            resource_id: 0x8001,
        },
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 1,
        src: valid_ep(b"[2001:0db8:0000:0000:0000:0000:0000:0001]", 0),
        sink: Some(valid_ep(b"[v1.fe80:a-z_~!$&'()*+,;=]", 0x7fff)),
    });
    params.push(DataIdParams {
        kind_tag: 3,
        route_res: 0x7fff,
        src: valid_ep(b"[vff..]", 1),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 4,
        route_res: 0x8005,
        src: valid_ep(b"ecu.local", 0x8005),
        sink: Some(valid_ep(b"", 0)),
    });

    // 2. Resource-domain & kind-tag errors.
    for &bad_tag in &[0u8, 5, 255] {
        params.push(DataIdParams {
            kind_tag: bad_tag,
            route_res: 0x8001,
            src: valid_ep(b"veh", 0x8001),
            sink: None,
        });
    }
    // MissingSink (Request & Notification without sink).
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 1,
        src: valid_ep(b"veh", 0),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 4,
        route_res: 0x8001,
        src: valid_ep(b"veh", 0x8001),
        sink: None,
    });
    // UnexpectedSink (Publish & Response with sink).
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: valid_ep(b"veh", 0x8001),
        sink: Some(valid_ep(b"veh", 0)),
    });
    params.push(DataIdParams {
        kind_tag: 3,
        route_res: 1,
        src: valid_ep(b"veh", 1),
        sink: Some(valid_ep(b"veh", 1)),
    });
    // SourceResource across all 4 kinds.
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: valid_ep(b"veh", 0x7fff),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 1,
        src: valid_ep(b"veh", 1),
        sink: Some(valid_ep(b"veh", 1)),
    });
    params.push(DataIdParams {
        kind_tag: 3,
        route_res: 1,
        src: valid_ep(b"veh", 0),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 4,
        route_res: 0x8001,
        src: valid_ep(b"veh", 0xffff),
        sink: Some(valid_ep(b"veh", 0)),
    });
    // RouteResource across all 4 kinds.
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x7fff,
        src: valid_ep(b"veh", 0x8001),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 0,
        src: valid_ep(b"veh", 0),
        sink: Some(valid_ep(b"veh", 1)),
    });
    params.push(DataIdParams {
        kind_tag: 3,
        route_res: 0x8000,
        src: valid_ep(b"veh", 1),
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 4,
        route_res: 0xffff,
        src: valid_ep(b"veh", 0x8001),
        sink: Some(valid_ep(b"veh", 0)),
    });
    // SinkResource for Request & Notification.
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 1,
        src: valid_ep(b"veh", 0),
        sink: Some(valid_ep(b"veh", 0)),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 1,
        src: valid_ep(b"veh", 0),
        sink: Some(valid_ep(b"veh", 0x8000)),
    });
    params.push(DataIdParams {
        kind_tag: 4,
        route_res: 0x8001,
        src: valid_ep(b"veh", 0x8001),
        sink: Some(valid_ep(b"veh", 1)),
    });

    // 3. Every EndpointError on Source and on Sink.
    let bad_auths: &[&[u8]] = &[
        &[b'a'; 129],                                 // AuthorityTooLong
        b"veh\x80",                                   // AuthorityNotAscii
        b"Veh.example",                               // InvalidAuthority (uppercase)
        b"*",                                         // InvalidAuthority (wildcard)
        b"[::1]",                                     // InvalidAuthority (unexpanded IPv6)
        b"[2001:0DB8:0000:0000:0000:0000:0000:0001]", // InvalidAuthority (upper IPv6)
        b"[V1.abc]",                                  // InvalidAuthority (upper v)
        b"[v1.Abc]",                                  // InvalidAuthority (upper tail)
        b"[v.abc]",                                   // InvalidAuthority (empty version)
        b"[v1.]",                                     // InvalidAuthority (empty tail)
        b"[]",                                        // InvalidAuthority (empty brackets)
        b"[",                                         // InvalidAuthority (single bracket)
    ];
    for &auth in bad_auths {
        params.push(DataIdParams {
            kind_tag: 1,
            route_res: 0x8001,
            src: valid_ep(auth, 0x8001),
            sink: None,
        });
    }
    // Reserved fields on Source (valid Publish resource so tuple hits Source error).
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: EpSpec {
            type_id: 0xffff,
            ..valid_ep(b"veh", 0x8001)
        },
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: EpSpec {
            instance_id: 0,
            ..valid_ep(b"veh", 0x8001)
        },
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: EpSpec {
            instance_id: 0xffff,
            ..valid_ep(b"veh", 0x8001)
        },
        sink: None,
    });
    params.push(DataIdParams {
        kind_tag: 1,
        route_res: 0x8001,
        src: EpSpec {
            major_version: 0xff,
            ..valid_ep(b"veh", 0x8001)
        },
        sink: None,
    });
    // EndpointError on Sink (valid Request resources so tuple hits Sink error).
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(valid_ep(&[b'b'; 129], 7)),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(valid_ep(b"bad\xff", 7)),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(valid_ep(b"BAD.HOST", 7)),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(EpSpec {
            type_id: 0xffff,
            ..valid_ep(b"srv", 7)
        }),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(EpSpec {
            instance_id: 0,
            ..valid_ep(b"srv", 7)
        }),
    });
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0),
        sink: Some(EpSpec {
            major_version: 0xff,
            ..valid_ep(b"srv", 7)
        }),
    });
    // ReservedResource directly observed in srcEp & sinkEp verdict columns.
    params.push(DataIdParams {
        kind_tag: 2,
        route_res: 7,
        src: valid_ep(b"client", 0xffff),
        sink: Some(valid_ep(b"srv", 0xffff)),
    });

    // 4. Randomized vectors up to DATAID_VECTORS.
    while params.len() < DATAID_VECTORS {
        let kind_tag = match rng.range_u64(10) {
            0..=2 => 1,
            3..=5 => 2,
            6..=7 => 3,
            8 => 4,
            _ => rng.next_u8(),
        };
        let make_ep = |rng: &mut Rng, res: u16| -> EpSpec {
            let authority = match rng.range_u64(10) {
                0..=7 => rng.pick_valid_host_authority(),
                8 => b"BadHost".to_vec(),
                _ => vec![b'x', 0x80],
            };
            let type_id = if rng.range_u64(16) == 0 {
                0xffff
            } else {
                rng.next_u16()
            };
            let instance_id = match rng.range_u64(16) {
                0 => 0,
                1 => 0xffff,
                _ => rng.next_u16().clamp(1, 0xfffe),
            };
            let major_version = if rng.range_u64(16) == 0 {
                0xff
            } else {
                rng.next_u8()
            };
            EpSpec {
                authority,
                type_id,
                instance_id,
                major_version,
                resource_id: res,
            }
        };
        let (src_res, route_res, sink_opt) = match kind_tag {
            1 => {
                let s = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_topic_res()
                };
                let r = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_topic_res()
                };
                let sk = if rng.range_u64(12) == 0 {
                    Some(make_ep(rng, 0))
                } else {
                    None
                };
                (s, r, sk)
            }
            2 => {
                let s = if rng.range_u64(8) == 0 { 1 } else { 0 };
                let r = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_method_res()
                };
                let d_res = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_method_res()
                };
                let sk = if rng.range_u64(12) == 0 {
                    None
                } else {
                    Some(make_ep(rng, d_res))
                };
                (s, r, sk)
            }
            3 => {
                let s = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_method_res()
                };
                let r = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_method_res()
                };
                let sk = if rng.range_u64(12) == 0 {
                    Some(make_ep(rng, 1))
                } else {
                    None
                };
                (s, r, sk)
            }
            4 => {
                let s = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_topic_res()
                };
                let r = if rng.range_u64(8) == 0 {
                    rng.next_u16()
                } else {
                    rng.pick_valid_topic_res()
                };
                let d_res = if rng.range_u64(8) == 0 { 1 } else { 0 };
                let sk = if rng.range_u64(12) == 0 {
                    None
                } else {
                    Some(make_ep(rng, d_res))
                };
                (s, r, sk)
            }
            _ => (rng.next_u16(), rng.next_u16(), None),
        };
        let src = make_ep(rng, src_res);
        params.push(DataIdParams {
            kind_tag,
            route_res,
            src,
            sink: sink_opt,
        });
    }

    let mut out = Vec::with_capacity(DATAID_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_dataid_case(format!("dataid_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 3: stamp_resp (100 vectors)                                       */
/* -------------------------------------------------------------------------- */

struct StampRespParams {
    raw_ctr: u64,
    raw_start: u64,
    entropy: u32,
    raw_inc: u128,
    result: u8,
    status: u16,
    refusal: u8,
    ref_code: u8,
    replay_ref_idx: usize,
}

fn eval_stamp_resp_case(id: String, p: &StampRespParams) -> Result<DrtCase, String> {
    let ctr_str = match SequenceCounter::new(p.raw_ctr) {
        Ok(c) => format!("ok:{}", c.get()),
        Err(E2eError::CounterOutOfRange) => {
            format!(
                "err:counter_out_of_range:{}",
                E2eError::CounterOutOfRange.to_status_code().raw_code()
            )
        }
        Err(other) => return Err(format!("{id}: unexpected counter error {other:?}")),
    };

    let start_inc_str = match StartMillis::new(p.raw_start) {
        Ok(s) => {
            let inc = Incarnation::from_start(s, p.entropy);
            format!("ok:{}", inc.get())
        }
        Err(E2eError::StartOutOfRange) => {
            format!(
                "err:start_out_of_range:{}",
                E2eError::StartOutOfRange.to_status_code().raw_code()
            )
        }
        Err(other) => return Err(format!("{id}: unexpected start error {other:?}")),
    };

    let inc_str = match Incarnation::new(p.raw_inc) {
        Ok(i) => format!("ok:{}", i.get()),
        Err(E2eError::IncarnationOutOfRange) => {
            format!(
                "err:incarnation_out_of_range:{}",
                E2eError::IncarnationOutOfRange.to_status_code().raw_code()
            )
        }
        Err(other) => return Err(format!("{id}: unexpected incarnation error {other:?}")),
    };

    let fields = ResponseFields {
        result: p.result,
        status: p.status,
        refusal: p.refusal,
    };
    let row_str = match fields.decode() {
        Ok(outcome) => {
            if outcome.to_fields() != fields {
                return Err(format!("{id}: ReplyOutcome::to_fields round-trip mismatch"));
            }
            format!("ok:{}", fmt_outcome(outcome))
        }
        Err(E2eError::InvalidResultCode) => format!(
            "err:invalid_result:{}",
            E2eError::InvalidResultCode.to_status_code().raw_code()
        ),
        Err(E2eError::InvalidStatusCode) => format!(
            "err:invalid_status:{}",
            E2eError::InvalidStatusCode.to_status_code().raw_code()
        ),
        Err(E2eError::InvalidRefusalCode) => format!(
            "err:invalid_refusal:{}",
            E2eError::InvalidRefusalCode.to_status_code().raw_code()
        ),
        Err(other) => return Err(format!("{id}: unexpected row decode error {other:?}")),
    };

    let ref_code_str = match RefusalKind::from_wire_code(p.ref_code) {
        Some(k) => {
            if k.wire_code() != p.ref_code {
                return Err(format!("{id}: RefusalKind wire_code mismatch"));
            }
            format!("ok:{}", k.wire_code())
        }
        None => "none".to_owned(),
    };

    let replay_ref = ALL_REPLAY_REFUSALS
        .get(p.replay_ref_idx)
        .copied()
        .ok_or_else(|| format!("{id}: invalid replay_ref_idx {}", p.replay_ref_idx))?;
    let replay_ref_str = match replay_ref.refusal_kind() {
        Some(k) => format!("ok:{}", k.wire_code()),
        None => "none".to_owned(),
    };

    let input = format!(
        "stamp_resp {id} {} {} {} {} {} {} {} {} {}",
        p.raw_ctr,
        p.raw_start,
        p.entropy,
        p.raw_inc,
        p.result,
        p.status,
        p.refusal,
        p.ref_code,
        p.replay_ref_idx
    );
    let rust_verdict = format!(
        "stamp_resp {id} {ctr_str} {start_inc_str} {inc_str} {row_str} {ref_code_str} {replay_ref_str}"
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_stamp_resp_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params: Vec<StampRespParams> = Vec::with_capacity(STAMP_RESP_VECTORS);

    // Explicit boundary stamps + all legal response rows + precedence-testing illegal rows.
    let explicit_rows: &[(u8, u16, u8)] = &[
        (0, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (0, 1, 1),
        (1, 0, 0),
        (1, 1, 0),
        (1, 2, 0),
        (1, 3, 0),
        (1, 4, 0),
        (1, 5, 0),
        (1, 6, 0),
        (1, 7, 0),
        (1, 8, 0),
        (1, 9, 0),
        (1, 10, 0),
        (1, 11, 0),
        (1, 12, 0),
        (1, 13, 0),
        (1, 14, 0),
        (1, 15, 0),
        (1, 16, 0),
        (1, 17, 0),
        (1, 65535, 0),
        (1, 3, 1),
        (1, 0, 1),
        (2, 10, 1),
        (2, 10, 2),
        (2, 10, 3),
        (2, 10, 4),
        (2, 10, 5),
        (2, 10, 6),
        (2, 10, 7),
        (2, 9, 1),
        (2, 11, 1),
        (2, 10, 0),
        (2, 10, 8),
        (2, 0, 0),
        (3, 10, 1),
        (3, 10, 2),
        (3, 10, 3),
        (3, 10, 4),
        (3, 10, 5),
        (3, 10, 6),
        (3, 10, 7),
        (3, 0, 1),
        (3, 10, 0),
        (3, 10, 8),
        (4, 0, 0),
        (255, 10, 1),
    ];

    let ctr_bounds: &[u64] = &[
        0,
        1,
        COUNTER_BOUND - 1,
        COUNTER_BOUND,
        COUNTER_BOUND + 1,
        u64::MAX,
    ];
    let inc_bounds: &[u128] = &[
        0,
        1,
        INCARNATION_BOUND - 1,
        INCARNATION_BOUND,
        INCARNATION_BOUND + 1,
        u128::MAX,
    ];
    let ref_codes: &[u8] = &[0, 1, 2, 3, 4, 5, 6, 7, 8, 255];

    for (i, &(r, s, k)) in explicit_rows.iter().enumerate() {
        params.push(StampRespParams {
            raw_ctr: ctr_bounds.get(i % ctr_bounds.len()).copied().unwrap_or(0),
            raw_start: ctr_bounds
                .get((i + 2) % ctr_bounds.len())
                .copied()
                .unwrap_or(0),
            entropy: if i % 3 == 0 {
                0
            } else if i % 3 == 1 {
                u32::MAX
            } else {
                rng.next_u32()
            },
            raw_inc: inc_bounds.get(i % inc_bounds.len()).copied().unwrap_or(0),
            result: r,
            status: s,
            refusal: k,
            ref_code: ref_codes.get(i % ref_codes.len()).copied().unwrap_or(0),
            replay_ref_idx: i % ALL_REPLAY_REFUSALS.len(),
        });
    }

    while params.len() < STAMP_RESP_VECTORS {
        let raw_ctr = if rng.range_u64(3) == 0 {
            COUNTER_BOUND + rng.range_u64(1000)
        } else {
            rng.pick_counter()
        };
        let raw_start = if rng.range_u64(3) == 0 {
            COUNTER_BOUND + rng.range_u64(1000)
        } else {
            rng.pick_counter()
        };
        let raw_inc = if rng.range_u64(3) == 0 {
            INCARNATION_BOUND + u128::from(rng.range_u64(1000))
        } else {
            rng.pick_incarnation()
        };
        let (result, status, refusal) = if rng.next_bool() {
            let f = rng.pick_outcome().to_fields();
            (f.result, f.status, f.refusal)
        } else {
            (
                u8::try_from(rng.range_u64(6)).unwrap_or(0),
                u16::try_from(rng.range_u64(22)).unwrap_or(0),
                u8::try_from(rng.range_u64(10)).unwrap_or(0),
            )
        };
        params.push(StampRespParams {
            raw_ctr,
            raw_start,
            entropy: rng.next_u32(),
            raw_inc,
            result,
            status,
            refusal,
            ref_code: u8::try_from(rng.range_u64(12)).unwrap_or(0),
            replay_ref_idx: rng.range_usize(ALL_REPLAY_REFUSALS.len()),
        });
    }

    let mut out = Vec::with_capacity(STAMP_RESP_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_stamp_resp_case(format!("stamp_resp_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 4: profile1 (120 vectors)                                         */
/* -------------------------------------------------------------------------- */

struct CallSpec {
    client_id: DataId,
    ctr: u64,
    inc: u128,
    outer_commstatus: i32,
}

impl CallSpec {
    fn to_expectation(&self) -> Result<ReplyExpectation, String> {
        Ok(ReplyExpectation {
            client_id: self.client_id,
            sent_stamp: make_stamp(self.ctr, self.inc)?,
            outer_commstatus: UStatusCode::from_raw(self.outer_commstatus),
        })
    }

    fn fmt_input(&self) -> String {
        format!(
            "{} {} {} {}",
            self.client_id.raw, self.ctr, self.inc, self.outer_commstatus
        )
    }
}

fn fmt_verify_tail(
    kind: FrameKind,
    expected: DataId,
    declared: &[DataId],
    frame: &[u8],
    call: &CallSpec,
) -> Result<String, String> {
    match E2eProfile1::verify_serialized(kind, expected, declared, frame) {
        Ok(vp) => {
            if vp.frame_kind() != kind {
                return Err("VerifiedPayload::frame_kind mismatch".to_owned());
            }
            let st = vp.stamp();
            let outcome_tok = match vp.reply_outcome() {
                None => "none".to_owned(),
                Some(o) => fmt_outcome(o),
            };
            let exp = call.to_expectation()?;
            let echo_tok = fmt_echo_res(vp.check_echo(&exp));
            Ok(format!(
                "ok:{}:{}:{}:{}:{outcome_tok}:{echo_tok}",
                vp.data_id().raw,
                st.counter.get(),
                st.incarnation.get(),
                fmt_hex(vp.payload())
            ))
        }
        Err(err) => {
            let name = fmt_e2e_fault(err)?;
            Ok(format!("err:{name}:{}", err.to_status_code().raw_code()))
        }
    }
}

struct OriginCaseParams {
    kind: OriginKind,
    origin_id: DataId,
    ctr: u64,
    inc: u128,
    payload: Vec<u8>,
    exp_id: DataId,
    declared: Vec<DataId>,
    call: CallSpec,
}

fn eval_profile1_origin(id: String, p: &OriginCaseParams) -> Result<DrtCase, String> {
    let st = make_stamp(p.ctr, p.inc)?;
    let hdr = E2eProfile1::protect_origin(p.kind, p.origin_id, st, &p.payload)
        .map_err(|e| format!("{id}: protect_origin failed: {e}"))?;
    let expected_extent = u32::try_from(hdr.byte_len() + p.payload.len())
        .map_err(|_| "extent overflow".to_owned())?;
    if hdr.frame_kind() != p.kind.frame_kind()
        || hdr.byte_len() != p.kind.frame_kind().header_size()
        || hdr.data_id() != p.origin_id
        || hdr.declared_extent() != expected_extent
        || hdr.stamp() != st
    {
        return Err(format!("{id}: ProtectedHeader getter invariant failed"));
    }

    let mut frame = Vec::with_capacity(hdr.byte_len() + p.payload.len());
    frame.extend_from_slice(hdr.as_bytes());
    frame.extend_from_slice(&p.payload);
    let ver = fmt_verify_tail(p.kind.frame_kind(), p.exp_id, &p.declared, &frame, &p.call)?;

    let ok_code = match p.kind {
        OriginKind::Topic => 0u8,
        OriginKind::Request => 1u8,
    };
    let input = format!(
        "profile1 {id} origin {ok_code} {} {} {} {} {} {} {}",
        p.origin_id.raw,
        p.ctr,
        p.inc,
        fmt_hex(&p.payload),
        p.exp_id.raw,
        fmt_nat_list_u32(&p.declared),
        p.call.fmt_input()
    );
    let rust_verdict = format!(
        "profile1 {id} origin {} {} {} {ver}",
        hdr.byte_len(),
        fmt_hex(hdr.as_bytes()),
        hdr.stored_crc()
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

struct ReplyCaseParams {
    server_id: DataId,
    client_id: DataId,
    ctr: u64,
    inc: u128,
    outcome: ReplyOutcome,
    payload: Vec<u8>,
    exp_id: DataId,
    declared: Vec<DataId>,
    call: CallSpec,
}

fn eval_profile1_reply(id: String, p: &ReplyCaseParams) -> Result<DrtCase, String> {
    let st = make_stamp(p.ctr, p.inc)?;
    let desc = ReplyDescriptor {
        server_id: p.server_id,
        client_id: p.client_id,
        sent_stamp: st,
        outcome: p.outcome,
    };
    let hdr = E2eProfile1::protect_reply(&desc, &p.payload)
        .map_err(|e| format!("{id}: protect_reply failed: {e}"))?;
    let expected_extent =
        u32::try_from(48 + p.payload.len()).map_err(|_| "extent overflow".to_owned())?;
    if hdr.frame_kind() != FrameKind::Response
        || hdr.byte_len() != 48
        || hdr.data_id() != p.server_id
        || hdr.declared_extent() != expected_extent
        || hdr.stamp() != st
    {
        return Err(format!(
            "{id}: reply ProtectedHeader getter invariant failed"
        ));
    }

    let mut frame = Vec::with_capacity(48 + p.payload.len());
    frame.extend_from_slice(hdr.as_bytes());
    frame.extend_from_slice(&p.payload);
    let ver = fmt_verify_tail(FrameKind::Response, p.exp_id, &p.declared, &frame, &p.call)?;

    let f = p.outcome.to_fields();
    let input = format!(
        "profile1 {id} reply {} {} {} {} {} {} {} {} {} {} {}",
        p.server_id.raw,
        p.client_id.raw,
        p.ctr,
        p.inc,
        f.result,
        f.status,
        f.refusal,
        fmt_hex(&p.payload),
        p.exp_id.raw,
        fmt_nat_list_u32(&p.declared),
        p.call.fmt_input()
    );
    let rust_verdict = format!(
        "profile1 {id} reply {} {} {} {ver}",
        hdr.byte_len(),
        fmt_hex(hdr.as_bytes()),
        hdr.stored_crc()
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

struct VerifyCaseParams {
    kind: FrameKind,
    exp_id: DataId,
    declared: Vec<DataId>,
    frame: Vec<u8>,
    split_payload: Vec<u8>,
    call: CallSpec,
}

fn read_wire_id_be(frame: &[u8]) -> DataId {
    let mut acc: u32 = 0;
    for idx in 0..4 {
        match frame.get(idx) {
            Some(&b) => acc = acc.wrapping_mul(256).wrapping_add(u32::from(b)),
            None => break,
        }
    }
    DataId::new(acc)
}

fn eval_profile1_verify(id: String, p: &VerifyCaseParams) -> Result<DrtCase, String> {
    let stored_str = match E2eProfile1::stored_crc(p.kind, &p.frame) {
        None => "none".to_owned(),
        Some(c) => format!("ok:{c}"),
    };
    let stamp_str = match E2eProfile1::extract_stamp(&p.frame) {
        None => "none".to_owned(),
        Some(st) => format!("ok:{}:{}", st.counter.get(), st.incarnation.get()),
    };
    let integ_str = match E2eProfile1::check_integrity(
        p.kind,
        CoveredFrame {
            frame: &p.frame,
            payload: &p.split_payload,
        },
    ) {
        Ok(()) => "ok".to_owned(),
        Err(e) => format!(
            "err:{}:{}",
            fmt_e2e_fault(e)?,
            e.to_status_code().raw_code()
        ),
    };
    let wire_id = read_wire_id_be(&p.frame);
    let class_str = match E2eProfile1::classify_id(p.exp_id, &p.declared, wire_id) {
        Ok(()) => "ok".to_owned(),
        Err(e) => format!(
            "err:{}:{}",
            fmt_e2e_fault(e)?,
            e.to_status_code().raw_code()
        ),
    };
    let ver = fmt_verify_tail(p.kind, p.exp_id, &p.declared, &p.frame, &p.call)?;

    let k_code = match p.kind {
        FrameKind::Topic => 0u8,
        FrameKind::Request => 1u8,
        FrameKind::Response => 2u8,
    };
    let input = format!(
        "profile1 {id} verify {k_code} {} {} {} {} {}",
        p.exp_id.raw,
        fmt_nat_list_u32(&p.declared),
        fmt_hex(&p.frame),
        fmt_hex(&p.split_payload),
        p.call.fmt_input()
    );
    let rust_verdict =
        format!("profile1 {id} verify {stored_str} {stamp_str} {integ_str} {class_str} {ver}");
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_profile1_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases: Vec<DrtCase> = Vec::with_capacity(PROFILE1_VECTORS);
    let mut idx = 0usize;

    // 35 origin vectors (boundary + randomized).
    let origin_count = 35usize;
    for i in 0..origin_count {
        let kind = if i % 2 == 0 {
            OriginKind::Topic
        } else {
            OriginKind::Request
        };
        let origin_id = if i == 0 {
            DataId::new(0)
        } else if i == 1 {
            DataId::new(u32::MAX)
        } else {
            DataId::new(rng.next_u32())
        };
        let other_id = DataId::new(origin_id.raw ^ 0x1234_5678);
        let ctr = if i == 0 {
            0
        } else if i == 1 {
            COUNTER_BOUND - 1
        } else {
            rng.pick_counter()
        };
        let inc = if i == 0 {
            0
        } else if i == 1 {
            INCARNATION_BOUND - 1
        } else {
            rng.pick_incarnation()
        };
        let payload = if i < 2 {
            vec![]
        } else {
            rng.pick_bytes_up_to(48)
        };
        let (exp_id, declared) = match i % 5 {
            0..=2 => (origin_id, vec![other_id, origin_id]),
            3 => (origin_id, vec![other_id]), // undeclared
            _ => (other_id, vec![origin_id, other_id]), // mismatch
        };
        cases.push(eval_profile1_origin(
            format!("profile1_{idx:03}"),
            &OriginCaseParams {
                kind,
                origin_id,
                ctr,
                inc,
                payload,
                exp_id,
                declared,
                call: CallSpec {
                    client_id: origin_id,
                    ctr,
                    inc,
                    outer_commstatus: 0,
                },
            },
        )?);
        idx += 1;
    }

    // 35 reply vectors covering all 4 ReplyOutcome variants and all 4 check_echo outcomes
    // (including 32-bit lossless outer_commstatus like -1, 17, 65536, i32::MIN, i32::MAX).
    let reply_count = 35usize;
    let adversarial_outer: &[i32] = &[0, 10, -1, 17, 65536, 65546, i32::MIN, i32::MAX];
    for i in 0..reply_count {
        let server_id = DataId::new(rng.next_u32());
        let client_id = DataId::new(rng.next_u32());
        let other_id = DataId::new(server_id.raw ^ 0x00ff_00ff);
        let ctr = rng.pick_counter();
        let inc = rng.pick_incarnation();
        let outcome = match i {
            0..=3 => ReplyOutcome::Value,
            4..=7 => ReplyOutcome::Failed(
                ALL_REFUSAL_CODES
                    .get(i % ALL_REFUSAL_CODES.len())
                    .copied()
                    .unwrap_or(RefusalCode::NOT_FOUND),
            ),
            8..=11 => ReplyOutcome::FinalRefusal(
                ALL_REFUSAL_KINDS
                    .get(i % ALL_REFUSAL_KINDS.len())
                    .copied()
                    .unwrap_or(RefusalKind::Duplicate),
            ),
            12..=15 => ReplyOutcome::AdvisoryRefusal(
                ALL_REFUSAL_KINDS
                    .get(i % ALL_REFUSAL_KINDS.len())
                    .copied()
                    .unwrap_or(RefusalKind::Stale),
            ),
            _ => rng.pick_outcome(),
        };
        let status_i32 = i32::from(outcome.to_fields().status);
        let payload = if i % 4 == 0 {
            vec![]
        } else {
            rng.pick_bytes_up_to(32)
        };
        let (exp_id, declared) = match i % 7 {
            5 => (server_id, vec![other_id]),            // undeclared
            6 => (other_id, vec![server_id, other_id]),  // mismatch
            _ => (server_id, vec![server_id, other_id]), // valid
        };
        let call = match i % 6 {
            0 | 1 => CallSpec {
                client_id,
                ctr,
                inc,
                outer_commstatus: status_i32,
            },
            2 => CallSpec {
                client_id: DataId::new(client_id.raw ^ 1),
                ctr,
                inc,
                outer_commstatus: status_i32,
            },
            3 => CallSpec {
                client_id,
                ctr: ctr ^ 1,
                inc,
                outer_commstatus: status_i32,
            },
            4 => CallSpec {
                client_id,
                ctr,
                inc: inc ^ 1,
                outer_commstatus: status_i32,
            },
            _ => {
                let bad = adversarial_outer
                    .get(i % adversarial_outer.len())
                    .copied()
                    .unwrap_or(65536);
                let bad_distinct = if bad == status_i32 { bad + 65536 } else { bad };
                CallSpec {
                    client_id,
                    ctr,
                    inc,
                    outer_commstatus: bad_distinct,
                }
            }
        };
        cases.push(eval_profile1_reply(
            format!("profile1_{idx:03}"),
            &ReplyCaseParams {
                server_id,
                client_id,
                ctr,
                inc,
                outcome,
                payload,
                exp_id,
                declared,
                call,
            },
        )?);
        idx += 1;
    }

    // 50 adversarial + canonical verify vectors.
    let base_id = DataId::new(0x1122_3344);
    let other_id = DataId::new(0x5566_7788);
    let base_ctr = 42u64;
    let base_inc = 0x0001_0203_0405_0607_0809u128;
    let clean_topic = seal_origin_bytes(OriginKind::Topic, base_id, base_ctr, base_inc, b"topic")?;
    let clean_req = seal_origin_bytes(OriginKind::Request, base_id, base_ctr, base_inc, b"req")?;
    let clean_rep = seal_reply_bytes(
        base_id,
        other_id,
        base_ctr,
        base_inc,
        ReplyOutcome::Failed(RefusalCode::INVALID_ARGUMENT),
        b"rep",
    )?;
    let base_call = CallSpec {
        client_id: other_id,
        ctr: base_ctr,
        inc: base_inc,
        outer_commstatus: UCode::InvalidArgument.to_i32(),
    };

    let mut verify_params: Vec<VerifyCaseParams> = Vec::new();
    // Truncations: 0, 23, 24, 31 bytes (Topic), 32, 47 bytes (Request/Response).
    for &(kind, cut) in &[
        (FrameKind::Topic, 0usize),
        (FrameKind::Topic, 23),
        (FrameKind::Topic, 24),
        (FrameKind::Topic, 31),
        (FrameKind::Request, 32),
        (FrameKind::Request, 47),
        (FrameKind::Response, 47),
    ] {
        let src = match kind {
            FrameKind::Topic => &clean_topic,
            FrameKind::Request => &clean_req,
            FrameKind::Response => &clean_rep,
        };
        let frame = src.get(..cut).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind,
            exp_id: base_id,
            declared: vec![base_id],
            frame,
            split_payload: vec![],
            call: CallSpec {
                client_id: other_id,
                ctr: base_ctr,
                inc: base_inc,
                outer_commstatus: 0,
            },
        });
    }

    // Extent mismatch (recomputed CRC so ONLY extent check triggers!).
    {
        let mut f = clean_topic.clone();
        if let Some(slot) = f.get_mut(7) {
            *slot = slot.wrapping_add(1);
        }
        recompute_frame_crc(FrameKind::Topic, &mut f)?;
        let sp = f.get(32..).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind: FrameKind::Topic,
            exp_id: base_id,
            declared: vec![base_id],
            frame: f,
            split_payload: sp,
            call: CallSpec {
                client_id: other_id,
                ctr: base_ctr,
                inc: base_inc,
                outer_commstatus: 0,
            },
        });
    }

    // Request method-field faults WITH valid recomputed CRC:
    // (a) echoed origin ID mismatch at 24..28, (b) bad type byte at 28, (c) non-zero reserved at 35.
    for &(off, val) in &[(27usize, 0xffu8), (28, 3), (35, 1)] {
        let mut f = clean_req.clone();
        if let Some(slot) = f.get_mut(off) {
            *slot ^= val;
        }
        recompute_frame_crc(FrameKind::Request, &mut f)?;
        let sp = f.get(48..).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind: FrameKind::Request,
            exp_id: base_id,
            declared: vec![base_id],
            frame: f,
            split_payload: sp,
            call: CallSpec {
                client_id: other_id,
                ctr: base_ctr,
                inc: base_inc,
                outer_commstatus: 0,
            },
        });
    }

    // Response method-field faults WITH valid recomputed CRC:
    // bad type byte at 28, non-zero reserved at 39, illegal tuples (0,1,0), (1,0,0), (1,17,0), (2,9,1), (3,10,8), (4,0,0).
    for &(b28, res, st, refk, rsv39) in &[
        (2u8, 0u8, 0u16, 0u8, 0u8),
        (3, 0, 0, 0, 1),
        (3, 0, 1, 0, 0),
        (3, 1, 0, 0, 0),
        (3, 1, 17, 0, 0),
        (3, 2, 9, 1, 0),
        (3, 3, 10, 8, 0),
        (3, 4, 0, 0, 0),
    ] {
        let mut f = clean_rep.clone();
        if let Some(s) = f.get_mut(28) {
            *s = b28;
        }
        if let Some(s) = f.get_mut(29) {
            *s = res;
        }
        let st_be = st.to_be_bytes();
        if let Some(s) = f.get_mut(30..32) {
            s.copy_from_slice(&st_be);
        }
        if let Some(s) = f.get_mut(32) {
            *s = refk;
        }
        if let Some(s) = f.get_mut(39) {
            *s = rsv39;
        }
        recompute_frame_crc(FrameKind::Response, &mut f)?;
        let sp = f.get(48..).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind: FrameKind::Response,
            exp_id: base_id,
            declared: vec![base_id],
            frame: f,
            split_payload: sp,
            call: CallSpec {
                client_id: base_call.client_id,
                ctr: base_call.ctr,
                inc: base_call.inc,
                outer_commstatus: base_call.outer_commstatus,
            },
        });
    }

    // Precedence: corrupt CRC + undeclared ID -> Corrupt (NOT UndeclaredId!).
    {
        let mut f = clean_topic.clone();
        if let Some(s) = f.get_mut(32) {
            *s ^= 0x01;
        }
        let sp = f.get(32..).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind: FrameKind::Topic,
            exp_id: other_id,
            declared: vec![], // undeclared AND wrong expected AND corrupt!
            frame: f,
            split_payload: sp,
            call: CallSpec {
                client_id: other_id,
                ctr: base_ctr,
                inc: base_inc,
                outer_commstatus: 0,
            },
        });
    }

    // Split-payload divergence:
    // (a) valid contiguous frame, wrong split_payload -> check_integrity=Corrupt, verify_serialized=Ok.
    verify_params.push(VerifyCaseParams {
        kind: FrameKind::Topic,
        exp_id: base_id,
        declared: vec![base_id],
        frame: clean_topic.clone(),
        split_payload: b"WRONG".to_vec(),
        call: CallSpec {
            client_id: other_id,
            ctr: base_ctr,
            inc: base_inc,
            outer_commstatus: 0,
        },
    });
    // (b) header sealed over split_payload != contiguous tail -> check_integrity=Ok, verify_serialized=Corrupt!
    {
        let split_p = b"split".to_vec();
        let mut f = seal_origin_bytes(OriginKind::Topic, base_id, base_ctr, base_inc, &split_p)?;
        if let Some(tail) = f.get_mut(32..) {
            tail.copy_from_slice(b"OTHER");
        }
        verify_params.push(VerifyCaseParams {
            kind: FrameKind::Topic,
            exp_id: base_id,
            declared: vec![base_id],
            frame: f,
            split_payload: split_p,
            call: CallSpec {
                client_id: other_id,
                ctr: base_ctr,
                inc: base_inc,
                outer_commstatus: 0,
            },
        });
    }

    // Clean verify of response with matching echo + mismatching outer status.
    verify_params.push(VerifyCaseParams {
        kind: FrameKind::Response,
        exp_id: base_id,
        declared: vec![base_id],
        frame: clean_rep.clone(),
        split_payload: b"rep".to_vec(),
        call: CallSpec {
            client_id: base_call.client_id,
            ctr: base_call.ctr,
            inc: base_call.inc,
            outer_commstatus: base_call.outer_commstatus,
        },
    });
    verify_params.push(VerifyCaseParams {
        kind: FrameKind::Response,
        exp_id: base_id,
        declared: vec![base_id],
        frame: clean_rep.clone(),
        split_payload: b"rep".to_vec(),
        call: CallSpec {
            client_id: base_call.client_id,
            ctr: base_call.ctr,
            inc: base_call.inc,
            outer_commstatus: 65536 + base_call.outer_commstatus,
        },
    });

    // Fill remaining verify vectors up to PROFILE1_VECTORS.
    while cases.len() + verify_params.len() < PROFILE1_VECTORS {
        let k_sel = rng.range_u64(3);
        let id_val = DataId::new(rng.next_u32());
        let other = DataId::new(id_val.raw ^ 0x0101_0101);
        let ctr = rng.pick_counter();
        let inc = rng.pick_incarnation();
        let payload = rng.pick_bytes_up_to(24);
        let (kind, mut frame, out_status) = match k_sel {
            0 => (
                FrameKind::Topic,
                seal_origin_bytes(OriginKind::Topic, id_val, ctr, inc, &payload)?,
                0i32,
            ),
            1 => (
                FrameKind::Request,
                seal_origin_bytes(OriginKind::Request, id_val, ctr, inc, &payload)?,
                0i32,
            ),
            _ => {
                let outcome = rng.pick_outcome();
                let st = i32::from(outcome.to_fields().status);
                (
                    FrameKind::Response,
                    seal_reply_bytes(id_val, other, ctr, inc, outcome, &payload)?,
                    st,
                )
            }
        };
        // Randomly corrupt 1 bit in ~40% of cases.
        if rng.range_u64(5) < 2 && !frame.is_empty() {
            let pos = rng.range_usize(frame.len());
            let mask = 1u8 << rng.range_u64(8);
            if let Some(s) = frame.get_mut(pos) {
                *s ^= mask;
            }
        }
        let (exp_id, declared) = match rng.range_u64(4) {
            0 => (id_val, vec![other]),
            1 => (other, vec![id_val, other]),
            _ => (id_val, vec![id_val, other]),
        };
        let split_payload = frame.get(kind.header_size()..).unwrap_or(&[]).to_vec();
        verify_params.push(VerifyCaseParams {
            kind,
            exp_id,
            declared,
            frame,
            split_payload,
            call: CallSpec {
                client_id: other,
                ctr,
                inc,
                outer_commstatus: out_status,
            },
        });
    }

    for vp in &verify_params {
        cases.push(eval_profile1_verify(format!("profile1_{idx:03}"), vp)?);
        idx += 1;
    }

    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 5: replay (110 vectors)                                           */
/* -------------------------------------------------------------------------- */

struct ReplayHistParams {
    route: ReplayRoute,
    init_ctr: u64,
    probe_off: u64,
    probe_miss: u64,
    steps: Vec<u64>,
}

fn eval_replay_hist(id: String, p: &ReplayHistParams) -> Result<DrtCase, String> {
    let init_sc =
        SequenceCounter::new(p.init_ctr).map_err(|e| format!("{id}: invalid init ctr: {e}"))?;
    let probe_sc = SequenceCounter::new(p.probe_miss)
        .map_err(|e| format!("{id}: invalid probe_miss ctr: {e}"))?;
    let mut win = ReplayWindow::start(init_sc);
    let mut step_scs = Vec::with_capacity(p.steps.len());
    let mut step_toks = Vec::with_capacity(p.steps.len());

    for &raw_c in &p.steps {
        let sc = SequenceCounter::new(raw_c).map_err(|e| format!("{id}: invalid step ctr: {e}"))?;
        step_scs.push(sc);
        let before_floor = win.floor();
        let before_high = win.high();
        let before_mask = win.seen_mask();
        match win.judge(p.route, sc) {
            Ok(del) => {
                if win.floor() != before_floor || win.high() < before_high {
                    return Err(format!("{id}: window monotonicity violated on delivery"));
                }
                step_toks.push(format!("ok:{}:{}", del.lost, b_str(del.gap)));
            }
            Err(refusal) => {
                if win.floor() != before_floor || win.high() != before_high {
                    return Err(format!("{id}: refusal moved floor or high"));
                }
                if refusal != ReplayRefusal::LateTopic && win.seen_mask() != before_mask {
                    return Err(format!("{id}: non-LateTopic refusal mutated seen_mask"));
                }
                step_toks.push(format!("err:{}", fmt_replay_refusal(refusal)));
            }
        }
    }

    // Cross-check against ReplayWindow::apply_history.
    let mut hist_win = ReplayWindow::start(init_sc);
    hist_win.apply_history(p.route, &step_scs);
    if hist_win != win {
        return Err(format!("{id}: step-by-step window != apply_history"));
    }

    let r_code = match p.route {
        ReplayRoute::Topic => 0u8,
        ReplayRoute::Request => 1u8,
    };
    let mut input = format!(
        "replay {id} hist {r_code} {} {} {} {}",
        p.init_ctr,
        p.probe_off,
        p.probe_miss,
        p.steps.len()
    );
    for &c in &p.steps {
        let _ = write!(input, " {c}");
    }
    let steps_csv = if step_toks.is_empty() {
        "-".to_owned()
    } else {
        step_toks.join(",")
    };
    let rust_verdict = format!(
        "replay {id} hist {} {} {} {} {} {} {} {} {} {} {steps_csv}",
        win.floor().get(),
        win.high().get(),
        win.seen_mask(),
        win.pending_holes(),
        win.evicted(1),
        win.evicted(63),
        win.evicted(64),
        win.evicted(100),
        b_str(win.is_seen(p.probe_off)),
        b_str(win.is_missing(probe_sc))
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

struct ReplayAdmitParams {
    route: ReplayRoute,
    init_ctr: u64,
    slot_inc: u128,
    slot_src_id: DataId,
    declared: Vec<DataId>,
    frames: Vec<Vec<u8>>,
}

fn eval_replay_admit(id: String, p: &ReplayAdmitParams) -> Result<DrtCase, String> {
    let init_sc =
        SequenceCounter::new(p.init_ctr).map_err(|e| format!("{id}: invalid init ctr: {e}"))?;
    let slot_inc = Incarnation::new(p.slot_inc).map_err(|e| format!("{id}: invalid inc: {e}"))?;
    let slot = SlotExpectation {
        route: p.route,
        incarnation: slot_inc,
        source_id: p.slot_src_id,
        declared: &p.declared,
    };
    let mut win = ReplayWindow::start(init_sc);
    let mut step_toks = Vec::with_capacity(p.frames.len());

    for frm in &p.frames {
        let before_floor = win.floor();
        let before_high = win.high();
        let before_mask = win.seen_mask();
        match win.admit(slot, frm) {
            Ok(adm) => {
                if adm.verified().frame_kind() != p.route.frame_kind()
                    || win.floor() != before_floor
                    || win.high() < before_high
                {
                    return Err(format!("{id}: admit delivery invariant failed"));
                }
                let del = adm.delivery();
                step_toks.push(format!(
                    "ok:{}:{}:{}",
                    del.lost,
                    b_str(del.gap),
                    fmt_hex(adm.payload())
                ));
            }
            Err(AdmitError::Frame(err)) => {
                if win.floor() != before_floor
                    || win.high() != before_high
                    || win.seen_mask() != before_mask
                {
                    return Err(format!("{id}: Frame error mutated replay window"));
                }
                step_toks.push(format!("err:frame:{}", fmt_e2e_fault(err)?));
            }
            Err(AdmitError::OtherIncarnation(inc)) => {
                if win.floor() != before_floor
                    || win.high() != before_high
                    || win.seen_mask() != before_mask
                {
                    return Err(format!("{id}: OtherIncarnation mutated replay window"));
                }
                step_toks.push(format!("err:other_inc:{}", inc.get()));
            }
            Err(AdmitError::Replay(refusal)) => {
                if win.floor() != before_floor || win.high() != before_high {
                    return Err(format!("{id}: replay refusal moved floor/high"));
                }
                if refusal != ReplayRefusal::LateTopic && win.seen_mask() != before_mask {
                    return Err(format!("{id}: non-LateTopic replay refusal mutated mask"));
                }
                step_toks.push(format!("err:replay:{}", fmt_replay_refusal(refusal)));
            }
        }
    }

    let r_code = match p.route {
        ReplayRoute::Topic => 0u8,
        ReplayRoute::Request => 1u8,
    };
    let mut input = format!(
        "replay {id} admit {r_code} {} {} {} {} {}",
        p.init_ctr,
        p.slot_inc,
        p.slot_src_id.raw,
        fmt_nat_list_u32(&p.declared),
        p.frames.len()
    );
    for frm in &p.frames {
        let _ = write!(input, " {}", fmt_hex(frm));
    }
    let steps_csv = if step_toks.is_empty() {
        "-".to_owned()
    } else {
        step_toks.join(",")
    };
    let rust_verdict = format!(
        "replay {id} admit {} {} {} {} {steps_csv}",
        win.floor().get(),
        win.high().get(),
        win.seen_mask(),
        win.pending_holes()
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_replay_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut cases = Vec::with_capacity(REPLAY_VECTORS);
    let mut idx = 0usize;

    // 60 history vectors (boundary + randomized).
    let explicit_hists: Vec<ReplayHistParams> = vec![
        // Empty history
        ReplayHistParams {
            route: ReplayRoute::Topic,
            init_ctr: 0,
            probe_off: 0,
            probe_miss: 0,
            steps: vec![],
        },
        // Adjacent + duplicate + below-floor
        ReplayHistParams {
            route: ReplayRoute::Topic,
            init_ctr: 10,
            probe_off: 63,
            probe_miss: 11,
            steps: vec![10, 11, 12, 9, 0, 12],
        },
        // Topic late hole: marks bit on first arrival -> LateTopic, then Duplicate!
        ReplayHistParams {
            route: ReplayRoute::Topic,
            init_ctr: 10,
            probe_off: 1,
            probe_miss: 11,
            steps: vec![13, 11, 11, 12],
        },
        // Request late hole: delivers once, then Duplicate!
        ReplayHistParams {
            route: ReplayRoute::Request,
            init_ctr: 10,
            probe_off: 1,
            probe_miss: 12,
            steps: vec![13, 11, 11, 12, 12],
        },
        // Exact 63 vs 64 window boundary!
        ReplayHistParams {
            route: ReplayRoute::Request,
            init_ctr: 100,
            probe_off: 64,
            probe_miss: 101,
            steps: vec![163, 100, 101, 164, 100, 101, 102],
        },
        // Jump by exact 64 and jump by 100 (lost = evicted + (d - 64))
        ReplayHistParams {
            route: ReplayRoute::Topic,
            init_ctr: 50,
            probe_off: 65,
            probe_miss: 51,
            steps: vec![55, 119, 219],
        },
        // BelowFloor precedence over OutOfWindow (init=100, high=200, counter=50 -> BelowFloor!)
        ReplayHistParams {
            route: ReplayRoute::Request,
            init_ctr: 100,
            probe_off: u64::MAX,
            probe_miss: 199,
            steps: vec![200, 50, 99, 136, 137],
        },
        // Upper 48-bit ceiling (COUNTER_BOUND - 10 .. COUNTER_BOUND - 1)
        ReplayHistParams {
            route: ReplayRoute::Request,
            init_ctr: COUNTER_BOUND - 10,
            probe_off: 2,
            probe_miss: COUNTER_BOUND - 8,
            steps: vec![
                COUNTER_BOUND - 5,
                COUNTER_BOUND - 8,
                COUNTER_BOUND - 1,
                COUNTER_BOUND - 1,
                COUNTER_BOUND - 11,
            ],
        },
    ];

    for h in &explicit_hists {
        cases.push(eval_replay_hist(format!("replay_{idx:03}"), h)?);
        idx += 1;
    }

    let hist_target = 60usize;
    while cases.len() < hist_target {
        let route = if rng.next_bool() {
            ReplayRoute::Topic
        } else {
            ReplayRoute::Request
        };
        let init_ctr = match rng.range_u64(6) {
            0 => 0,
            1 => COUNTER_BOUND - 200,
            _ => rng.range_u64(10_000) + 100,
        };
        let n_steps = rng.range_usize(14) + 1;
        let mut steps = Vec::with_capacity(n_steps);
        let mut cur_high = init_ctr;
        for _ in 0..n_steps {
            let c = match rng.range_u64(8) {
                0 => cur_high.saturating_add(1).min(COUNTER_BOUND - 1),
                1 => cur_high
                    .saturating_add(rng.range_u64(8) + 2)
                    .min(COUNTER_BOUND - 1),
                2 => cur_high
                    .saturating_add(rng.range_u64(90) + 60)
                    .min(COUNTER_BOUND - 1),
                3 => cur_high.saturating_sub(rng.range_u64(64)),
                4 => cur_high.saturating_sub(rng.range_u64(100) + 64),
                5 => init_ctr.saturating_sub(rng.range_u64(50) + 1),
                6 => cur_high,
                _ => init_ctr
                    .saturating_add(rng.range_u64(70))
                    .min(COUNTER_BOUND - 1),
            };
            if c > cur_high {
                cur_high = c;
            }
            steps.push(c);
        }
        let probe_off = match rng.range_u64(6) {
            0 => 0,
            1 => 63,
            2 => 64,
            3 => 65,
            _ => rng.range_u64(80),
        };
        let probe_miss = cur_high.saturating_sub(rng.range_u64(70));
        cases.push(eval_replay_hist(
            format!("replay_{idx:03}"),
            &ReplayHistParams {
                route,
                init_ctr,
                probe_off,
                probe_miss,
                steps,
            },
        )?);
        idx += 1;
    }

    // 50 atomic admit vectors (boundary + randomized).
    let src_id = DataId::new(0x00ab_cdef);
    let other_id = DataId::new(0x0012_3456);
    let undecl_id = DataId::new(0x00de_ad00);
    let inc_ok = 0x0000_0000_0100_0000_0001u128;
    let inc_other = inc_ok + 1;

    // Boundary admit sequence on Topic: corrupt -> intact -> duplicate -> late_topic -> dup -> other_inc -> undeclared -> mismatch -> out_of_window -> below_floor!
    {
        let f_ok_12 = seal_origin_bytes(OriginKind::Topic, src_id, 12, inc_ok, b"p12")?;
        let mut f_corrupt = f_ok_12.clone();
        if let Some(b) = f_corrupt.last_mut() {
            *b ^= 0x01;
        }
        let f_late_11 = seal_origin_bytes(OriginKind::Topic, src_id, 11, inc_ok, b"p11")?;
        let f_other_inc = seal_origin_bytes(OriginKind::Topic, src_id, 13, inc_other, b"p13")?;
        let f_undecl = seal_origin_bytes(OriginKind::Topic, undecl_id, 14, inc_ok, b"u")?;
        let f_mismatch = seal_origin_bytes(OriginKind::Topic, other_id, 15, inc_ok, b"m")?;
        let f_jump_80 = seal_origin_bytes(OriginKind::Topic, src_id, 80, inc_ok, b"j80")?;
        let f_oow_15 = seal_origin_bytes(OriginKind::Topic, src_id, 15, inc_ok, b"oow")?;
        let f_below_5 = seal_origin_bytes(OriginKind::Topic, src_id, 5, inc_ok, b"bf")?;

        cases.push(eval_replay_admit(
            format!("replay_{idx:03}"),
            &ReplayAdmitParams {
                route: ReplayRoute::Topic,
                init_ctr: 10,
                slot_inc: inc_ok,
                slot_src_id: src_id,
                declared: vec![src_id, other_id],
                frames: vec![
                    f_corrupt,
                    f_ok_12.clone(),
                    f_ok_12,
                    f_late_11.clone(),
                    f_late_11,
                    f_other_inc,
                    f_undecl,
                    f_mismatch,
                    f_jump_80,
                    f_oow_15,
                    f_below_5,
                ],
            },
        )?);
        idx += 1;
    }

    // Boundary admit sequence on Request: wrong header kind (Topic frame on Request route -> Corrupt)
    // + late request delivery + duplicate!
    {
        let f_wrong_kind = seal_origin_bytes(OriginKind::Topic, src_id, 11, inc_ok, b"wrong")?;
        let f_req_13 = seal_origin_bytes(OriginKind::Request, src_id, 13, inc_ok, b"r13")?;
        let f_req_11 = seal_origin_bytes(OriginKind::Request, src_id, 11, inc_ok, b"r11")?;
        let f_trunc = vec![0u8; 20];
        cases.push(eval_replay_admit(
            format!("replay_{idx:03}"),
            &ReplayAdmitParams {
                route: ReplayRoute::Request,
                init_ctr: 10,
                slot_inc: inc_ok,
                slot_src_id: src_id,
                declared: vec![src_id],
                frames: vec![f_wrong_kind, f_trunc, f_req_13, f_req_11.clone(), f_req_11],
            },
        )?);
        idx += 1;
    }

    while cases.len() < REPLAY_VECTORS {
        let route = if rng.next_bool() {
            ReplayRoute::Topic
        } else {
            ReplayRoute::Request
        };
        let origin_kind = match route {
            ReplayRoute::Topic => OriginKind::Topic,
            ReplayRoute::Request => OriginKind::Request,
        };
        let slot_src_id = DataId::new(rng.next_u32());
        let alt_decl = DataId::new(slot_src_id.raw ^ 0x0000_00ff);
        let undecl = DataId::new(slot_src_id.raw ^ 0x00ff_0000);
        let init_ctr = rng.range_u64(5000) + 100;
        let slot_inc = rng.pick_incarnation();
        let n_frames = rng.range_usize(6) + 1;
        let mut frames = Vec::with_capacity(n_frames);
        let mut cur_high = init_ctr;
        for _ in 0..n_frames {
            let payload = rng.pick_bytes_up_to(12);
            let frm = match rng.range_u64(10) {
                0 => {
                    let mut f = seal_origin_bytes(
                        origin_kind,
                        slot_src_id,
                        cur_high + 1,
                        slot_inc,
                        &payload,
                    )?;
                    if let Some(slot) = f.get_mut(10) {
                        *slot ^= 0x40;
                    }
                    f
                }
                1 => seal_origin_bytes(origin_kind, undecl, cur_high + 1, slot_inc, &payload)?,
                2 => seal_origin_bytes(origin_kind, alt_decl, cur_high + 1, slot_inc, &payload)?,
                3 => seal_origin_bytes(
                    origin_kind,
                    slot_src_id,
                    cur_high + 1,
                    slot_inc ^ 1,
                    &payload,
                )?,
                4 => rng.pick_bytes_up_to(24),
                _ => {
                    let c = match rng.range_u64(5) {
                        0 => cur_high.saturating_add(1).min(COUNTER_BOUND - 1),
                        1 => cur_high
                            .saturating_add(rng.range_u64(10) + 2)
                            .min(COUNTER_BOUND - 1),
                        2 => cur_high.saturating_sub(rng.range_u64(64)),
                        3 => init_ctr.saturating_sub(rng.range_u64(10) + 1),
                        _ => cur_high
                            .saturating_add(rng.range_u64(80) + 64)
                            .min(COUNTER_BOUND - 1),
                    };
                    if c > cur_high {
                        cur_high = c;
                    }
                    seal_origin_bytes(origin_kind, slot_src_id, c, slot_inc, &payload)?
                }
            };
            frames.push(frm);
        }
        cases.push(eval_replay_admit(
            format!("replay_{idx:03}"),
            &ReplayAdmitParams {
                route,
                init_ctr,
                slot_inc,
                slot_src_id,
                declared: vec![slot_src_id, alt_decl],
                frames,
            },
        )?);
        idx += 1;
    }

    Ok(cases)
}

/* -------------------------------------------------------------------------- */
/* Category 6: envelope (110 vectors)                                         */
/* -------------------------------------------------------------------------- */

/// Zero-overhead raw byte codec for testing `encode_framed` / `decode_framed` with `E2eEnvelope`.
struct RawBytesCodec;

impl WireCodec for RawBytesCodec {
    type Message = Vec<u8>;

    fn wire_format(&self) -> WireFormatId {
        WireFormatId(0xf001)
    }

    fn encode(&self, msg: &Vec<u8>, out: &mut [u8]) -> Result<usize, UStatusCode> {
        let dst = out
            .get_mut(..msg.len())
            .ok_or(UStatusCode::RESOURCE_EXHAUSTED)?;
        dst.copy_from_slice(msg);
        Ok(msg.len())
    }

    fn decode_into(&self, bytes: &[u8], out: &mut Vec<u8>) -> Result<(), UStatusCode> {
        out.clear();
        out.extend_from_slice(bytes);
        Ok(())
    }
}

enum EnvModeSpec {
    Topic {
        sender_id: DataId,
        ctr: u64,
        inc: u128,
    },
    Request {
        sender_id: DataId,
        ctr: u64,
        inc: u128,
    },
    Reply {
        server_id: DataId,
        client_id: DataId,
        ctr: u64,
        inc: u128,
        outcome: ReplyOutcome,
    },
}

struct EnvelopeParams {
    mode: EnvModeSpec,
    declared: Vec<DataId>,
    seal_hdr_len: usize,
    seal_trl_len: usize,
    out_cap: usize,
    payload: Vec<u8>,
    rx_frame: Vec<u8>,
}

fn eval_envelope_case(id: String, p: &EnvelopeParams) -> Result<DrtCase, String> {
    let env = match &p.mode {
        EnvModeSpec::Topic {
            sender_id,
            ctr,
            inc,
        } => E2eEnvelope::origin(
            OriginKind::Topic,
            *sender_id,
            &p.declared,
            make_stamp(*ctr, *inc)?,
        ),
        EnvModeSpec::Request {
            sender_id,
            ctr,
            inc,
        } => E2eEnvelope::origin(
            OriginKind::Request,
            *sender_id,
            &p.declared,
            make_stamp(*ctr, *inc)?,
        ),
        EnvModeSpec::Reply {
            server_id,
            client_id,
            ctr,
            inc,
            outcome,
        } => E2eEnvelope::reply(
            ReplyDescriptor {
                server_id: *server_id,
                client_id: *client_id,
                sent_stamp: make_stamp(*ctr, *inc)?,
                outcome: *outcome,
            },
            &p.declared,
        ),
    };

    let hdr_len = env.header_len();
    let trl_len = env.trailer_len();
    let exp_id = env.expected_id();
    if env.declared() != p.declared.as_slice()
        || hdr_len != env.frame_kind().header_size()
        || trl_len != 0
    {
        return Err(format!("{id}: E2eEnvelope accessor consistency failed"));
    }

    // 1. Direct WireEnvelope::seal
    let mut hdr_buf = vec![0xaau8; p.seal_hdr_len];
    let mut trl_buf = vec![0x55u8; p.seal_trl_len];
    let direct_seal_str = match env.seal(&mut hdr_buf, &p.payload, &mut trl_buf) {
        Ok(()) => format!("ok:{}", fmt_hex(&hdr_buf)),
        Err(sc) => {
            if !hdr_buf.iter().all(|&b| b == 0xaa) || !trl_buf.iter().all(|&b| b == 0x55) {
                return Err(format!("{id}: failed seal mutated header or trailer"));
            }
            format!("err:{}", sc.raw_code())
        }
    };

    // 2. Direct WireEnvelope::verify
    let direct_verify_str = match env.verify(&p.rx_frame) {
        Ok(pl) => format!("ok:{}", fmt_hex(pl)),
        Err(sc) => format!("err:{}", sc.raw_code()),
    };

    // 3. Composed encode_framed
    let mut out_buf = vec![0xeeu8; p.out_cap];
    let enc_framed_str = match encode_framed(&RawBytesCodec, &env, &p.payload, &mut out_buf) {
        Ok(written) => {
            let used = out_buf
                .get(..written)
                .ok_or_else(|| format!("{id}: written exceeds out_buf"))?;
            let trailing = out_buf.get(written..).unwrap_or(&[]);
            if !trailing.iter().all(|&b| b == 0) {
                return Err(format!(
                    "{id}: encode_framed did not zero trailing buffer bytes"
                ));
            }
            format!("ok:{written}:{}", fmt_hex(used))
        }
        Err(sc) => {
            if p.out_cap >= hdr_len && !out_buf.iter().all(|&b| b == 0) {
                return Err(format!(
                    "{id}: encode_framed did not wipe buffer after codec failure"
                ));
            }
            format!("err:{}", sc.raw_code())
        }
    };

    // 4. Composed decode_framed
    let mut decoded_out = Vec::new();
    let dec_framed_str = match decode_framed(&RawBytesCodec, &env, &p.rx_frame, &mut decoded_out) {
        Ok(()) => format!("ok:{}", fmt_hex(&decoded_out)),
        Err(sc) => format!("err:{}", sc.raw_code()),
    };

    let mode_prefix = match &p.mode {
        EnvModeSpec::Topic {
            sender_id,
            ctr,
            inc,
        } => format!("0 {} {ctr} {inc}", sender_id.raw),
        EnvModeSpec::Request {
            sender_id,
            ctr,
            inc,
        } => format!("1 {} {ctr} {inc}", sender_id.raw),
        EnvModeSpec::Reply {
            server_id,
            client_id,
            ctr,
            inc,
            outcome,
        } => {
            let f = outcome.to_fields();
            format!(
                "2 {} {} {ctr} {inc} {} {} {}",
                server_id.raw, client_id.raw, f.result, f.status, f.refusal
            )
        }
    };
    let input = format!(
        "envelope {id} {mode_prefix} {} {} {} {} {} {}",
        fmt_nat_list_u32(&p.declared),
        p.seal_hdr_len,
        p.seal_trl_len,
        p.out_cap,
        fmt_hex(&p.payload),
        fmt_hex(&p.rx_frame)
    );
    let rust_verdict = format!(
        "envelope {id} {hdr_len} {trl_len} {} {direct_seal_str} {direct_verify_str} {enc_framed_str} {dec_framed_str}",
        exp_id.raw
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_envelope_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params = Vec::with_capacity(ENVELOPE_VECTORS);
    let id1 = DataId::new(0x1020_3040);
    let id2 = DataId::new(0x5060_7080);
    let ctr = 77u64;
    let inc = 0x0001_2345_6789_abcd_ef01u128;

    let valid_topic = seal_origin_bytes(OriginKind::Topic, id1, ctr, inc, b"hello")?;
    let valid_req = seal_origin_bytes(OriginKind::Request, id1, ctr, inc, b"request")?;
    let valid_rep = seal_reply_bytes(id1, id2, ctr, inc, ReplyOutcome::Value, b"value")?;

    // 1. Clean Topic, Request, Reply (all 4 ReplyOutcomes).
    params.push(EnvelopeParams {
        mode: EnvModeSpec::Topic {
            sender_id: id1,
            ctr,
            inc,
        },
        declared: vec![id1],
        seal_hdr_len: 32,
        seal_trl_len: 0,
        out_cap: 37,
        payload: b"hello".to_vec(),
        rx_frame: valid_topic.clone(),
    });
    params.push(EnvelopeParams {
        mode: EnvModeSpec::Request {
            sender_id: id1,
            ctr,
            inc,
        },
        declared: vec![id1, id2],
        seal_hdr_len: 48,
        seal_trl_len: 0,
        out_cap: 64,
        payload: b"request".to_vec(),
        rx_frame: valid_req.clone(),
    });
    for outcome in [
        ReplyOutcome::Value,
        ReplyOutcome::Failed(RefusalCode::PERMISSION_DENIED),
        ReplyOutcome::FinalRefusal(RefusalKind::Retired),
        ReplyOutcome::AdvisoryRefusal(RefusalKind::Contended),
    ] {
        let rx = seal_reply_bytes(id1, id2, ctr, inc, outcome, b"body")?;
        params.push(EnvelopeParams {
            mode: EnvModeSpec::Reply {
                server_id: id1,
                client_id: id2,
                ctr,
                inc,
                outcome,
            },
            declared: vec![id1],
            seal_hdr_len: 48,
            seal_trl_len: 0,
            out_cap: 52,
            payload: b"body".to_vec(),
            rx_frame: rx,
        });
    }

    // 2. Direct seal invalid header/trailer lengths + out_cap too small (both < hdr and hdr..hdr+len).
    for &(sh, st, cap) in &[
        (0usize, 0usize, 0usize),
        (31, 0, 31),
        (33, 0, 32),
        (32, 1, 36),
        (48, 0, 37),
    ] {
        params.push(EnvelopeParams {
            mode: EnvModeSpec::Topic {
                sender_id: id1,
                ctr,
                inc,
            },
            declared: vec![id1],
            seal_hdr_len: sh,
            seal_trl_len: st,
            out_cap: cap,
            payload: b"hello".to_vec(),
            rx_frame: valid_topic.clone(),
        });
    }

    // 3. Verify & decode_framed error taxonomy:
    // (a) truncated (< header_len): direct verify = 15 (DATA_LOSS), decode_framed = 3 (INVALID_ARGUMENT)!
    params.push(EnvelopeParams {
        mode: EnvModeSpec::Topic {
            sender_id: id1,
            ctr,
            inc,
        },
        declared: vec![id1],
        seal_hdr_len: 32,
        seal_trl_len: 0,
        out_cap: 32,
        payload: vec![],
        rx_frame: valid_topic.get(..31).unwrap_or(&[]).to_vec(),
    });
    // (b) corrupt CRC (>= header_len): both = 15 (DATA_LOSS)
    {
        let mut bad = valid_topic.clone();
        if let Some(s) = bad.last_mut() {
            *s ^= 0x80;
        }
        params.push(EnvelopeParams {
            mode: EnvModeSpec::Topic {
                sender_id: id1,
                ctr,
                inc,
            },
            declared: vec![id1],
            seal_hdr_len: 32,
            seal_trl_len: 0,
            out_cap: 40,
            payload: b"hello".to_vec(),
            rx_frame: bad,
        });
    }
    // (c) undeclared ID: both = 7 (PERMISSION_DENIED)
    params.push(EnvelopeParams {
        mode: EnvModeSpec::Request {
            sender_id: id1,
            ctr,
            inc,
        },
        declared: vec![id2],
        seal_hdr_len: 48,
        seal_trl_len: 0,
        out_cap: 60,
        payload: b"request".to_vec(),
        rx_frame: valid_req,
    });
    // (d) identity mismatch: both = 3 (INVALID_ARGUMENT)
    params.push(EnvelopeParams {
        mode: EnvModeSpec::Reply {
            server_id: id2,
            client_id: id1,
            ctr,
            inc,
            outcome: ReplyOutcome::Value,
        },
        declared: vec![id1, id2],
        seal_hdr_len: 48,
        seal_trl_len: 0,
        out_cap: 60,
        payload: b"value".to_vec(),
        rx_frame: valid_rep,
    });

    // 4. Randomized vectors up to ENVELOPE_VECTORS.
    while params.len() < ENVELOPE_VECTORS {
        let sender_id = DataId::new(rng.next_u32());
        let other_id = DataId::new(sender_id.raw ^ 0x00ff_00ff);
        let ctr_v = rng.pick_counter();
        let inc_v = rng.pick_incarnation();
        let payload = rng.pick_bytes_up_to(36);
        let (mode, hdr_len, clean_rx) = match rng.range_u64(3) {
            0 => (
                EnvModeSpec::Topic {
                    sender_id,
                    ctr: ctr_v,
                    inc: inc_v,
                },
                32usize,
                seal_origin_bytes(OriginKind::Topic, sender_id, ctr_v, inc_v, &payload)?,
            ),
            1 => (
                EnvModeSpec::Request {
                    sender_id,
                    ctr: ctr_v,
                    inc: inc_v,
                },
                48usize,
                seal_origin_bytes(OriginKind::Request, sender_id, ctr_v, inc_v, &payload)?,
            ),
            _ => {
                let outcome = rng.pick_outcome();
                (
                    EnvModeSpec::Reply {
                        server_id: sender_id,
                        client_id: other_id,
                        ctr: ctr_v,
                        inc: inc_v,
                        outcome,
                    },
                    48usize,
                    seal_reply_bytes(sender_id, other_id, ctr_v, inc_v, outcome, &payload)?,
                )
            }
        };
        let (declared, rx_frame) = match rng.range_u64(6) {
            0 => (vec![other_id], clean_rx), // undeclared
            1 => {
                let mut f = clean_rx;
                if let Some(s) = f.last_mut() {
                    *s ^= 0x01;
                }
                (vec![sender_id], f)
            }
            2 => (
                vec![sender_id],
                clean_rx
                    .get(..rng.range_usize(hdr_len))
                    .unwrap_or(&[])
                    .to_vec(),
            ),
            3 => {
                let alt_rx = match &mode {
                    EnvModeSpec::Topic { .. } => {
                        seal_origin_bytes(OriginKind::Topic, other_id, ctr_v, inc_v, &payload)?
                    }
                    EnvModeSpec::Request { .. } => {
                        seal_origin_bytes(OriginKind::Request, other_id, ctr_v, inc_v, &payload)?
                    }
                    EnvModeSpec::Reply { outcome, .. } => {
                        seal_reply_bytes(other_id, sender_id, ctr_v, inc_v, *outcome, &payload)?
                    }
                };
                (vec![sender_id, other_id], alt_rx)
            }
            _ => (vec![sender_id, other_id], clean_rx),
        };
        let seal_hdr_len = match rng.range_u64(6) {
            0 => hdr_len.saturating_sub(1),
            1 => hdr_len + 1,
            _ => hdr_len,
        };
        let seal_trl_len = if rng.range_u64(6) == 0 { 1 } else { 0 };
        let out_cap = match rng.range_u64(5) {
            0 => hdr_len.saturating_sub(4),
            1 => hdr_len + payload.len().saturating_sub(1),
            _ => hdr_len + payload.len() + rng.range_usize(16),
        };
        params.push(EnvelopeParams {
            mode,
            declared,
            seal_hdr_len,
            seal_trl_len,
            out_cap,
            payload,
            rx_frame,
        });
    }

    let mut out = Vec::with_capacity(ENVELOPE_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_envelope_case(format!("envelope_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Corpus generation, Lean invocation, comparator, and negative controls      */
/* -------------------------------------------------------------------------- */

/// Generate the full deterministic 660-vector DRT corpus and compute Rust verdicts.
///
/// # Errors
///
/// Returns an error if any internal invariant fails during corpus construction.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(TOTAL_VECTORS);
    cases.extend(build_checksum_cases(&mut rng)?);
    cases.extend(build_dataid_cases(&mut rng)?);
    cases.extend(build_stamp_resp_cases(&mut rng)?);
    cases.extend(build_profile1_cases(&mut rng)?);
    cases.extend(build_replay_cases(&mut rng)?);
    cases.extend(build_envelope_cases(&mut rng)?);
    if cases.len() != TOTAL_VECTORS {
        return Err(format!(
            "internal DRT corpus size mismatch: expected {TOTAL_VECTORS}, got {}",
            cases.len()
        ));
    }
    Ok(cases)
}

/// Invoke the compiled Lean 4 `up-wire-e2e-drt` oracle on a batch of input lines.
///
/// # Errors
///
/// Returns an error if the binary cannot be spawned, returns a non-zero exit status, or emits
/// a different number of verdict lines than input lines.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "failed to open Lean oracle stdin".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with status {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle emitted non-UTF-8 stdout: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let mut mutated: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 6 deliberately perturbed adversarial inputs (one per
/// category) to the LIVE Lean oracle vs unperturbed Rust evaluations and verify all 6 diverge,
/// proving the live Lean oracle actively computes spec verdicts rather than rubber-stamping.
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 6 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    // 1. checksum: "1234" ++ "56789" in Rust vs perturbed tail "56788" in Lean.
    let c_checksum = eval_checksum_case(
        "neg_checksum".to_owned(),
        &ChecksumParams {
            reg: 0,
            octet: 0,
            head: b"1234".to_vec(),
            tail: b"56789".to_vec(),
            tag: Crc64Xz::compute(b"123456789"),
            other: b"123456788".to_vec(),
        },
    )?;
    let bad_checksum = format!(
        "checksum neg_checksum 0 0 {} {} {} {}",
        fmt_hex(b"1234"),
        fmt_hex(b"56788"),
        Crc64Xz::compute(b"123456789"),
        fmt_hex(b"123456788")
    );

    // 2. dataid: valid Publish topic 0x8001 in Rust vs perturbed route 0x0001 (RouteResource) in Lean.
    let c_dataid = eval_dataid_case(
        "neg_dataid".to_owned(),
        &DataIdParams {
            kind_tag: 1,
            route_res: 0x8001,
            src: valid_ep(b"veh", 0x8001),
            sink: None,
        },
    )?;
    let bad_dataid = format!(
        "dataid neg_dataid 1 1 {} 0",
        valid_ep(b"veh", 0x8001).fmt_input()
    );

    // 3. stamp_resp: valid counter 2^48-1 in Rust vs perturbed 2^48 (CounterOutOfRange) in Lean.
    let c_stamp_resp = eval_stamp_resp_case(
        "neg_stamp_resp".to_owned(),
        &StampRespParams {
            raw_ctr: COUNTER_BOUND - 1,
            raw_start: 100,
            entropy: 7,
            raw_inc: 42,
            result: 0,
            status: 0,
            refusal: 0,
            ref_code: 2,
            replay_ref_idx: 0,
        },
    )?;
    let bad_stamp_resp = format!("stamp_resp neg_stamp_resp {COUNTER_BOUND} 100 7 42 0 0 0 2 0");

    // 4. profile1: valid sealed Topic in Rust vs perturbed expected ID (IdentityMismatch) in Lean.
    let id_ok = DataId::new(0x1122_3344);
    let id_bad = DataId::new(0x5566_7788);
    let c_profile1 = eval_profile1_origin(
        "neg_profile1".to_owned(),
        &OriginCaseParams {
            kind: OriginKind::Topic,
            origin_id: id_ok,
            ctr: 10,
            inc: 99,
            payload: b"ok".to_vec(),
            exp_id: id_ok,
            declared: vec![id_ok, id_bad],
            call: CallSpec {
                client_id: id_ok,
                ctr: 10,
                inc: 99,
                outer_commstatus: 0,
            },
        },
    )?;
    let bad_profile1 = format!(
        "profile1 neg_profile1 origin 0 {} 10 99 {} {} 2 {} {} {} 10 99 0",
        id_ok.raw,
        fmt_hex(b"ok"),
        id_bad.raw,
        id_ok.raw,
        id_bad.raw,
        id_ok.raw
    );

    // 5. replay: Request late-hole delivery in Rust vs perturbed Topic route (LateTopic) in Lean.
    let c_replay = eval_replay_hist(
        "neg_replay".to_owned(),
        &ReplayHistParams {
            route: ReplayRoute::Request,
            init_ctr: 10,
            probe_off: 1,
            probe_miss: 11,
            steps: vec![12, 11],
        },
    )?;
    let bad_replay = "replay neg_replay hist 0 10 1 11 2 12 11".to_owned();

    // 6. envelope: valid Topic envelope (seal_trl_len=0) in Rust vs perturbed seal_trl_len=1 in Lean.
    let valid_frm = seal_origin_bytes(OriginKind::Topic, id_ok, 10, 99, b"hi")?;
    let c_envelope = eval_envelope_case(
        "neg_envelope".to_owned(),
        &EnvelopeParams {
            mode: EnvModeSpec::Topic {
                sender_id: id_ok,
                ctr: 10,
                inc: 99,
            },
            declared: vec![id_ok],
            seal_hdr_len: 32,
            seal_trl_len: 0,
            out_cap: 40,
            payload: b"hi".to_vec(),
            rx_frame: valid_frm.clone(),
        },
    )?;
    let bad_envelope = format!(
        "envelope neg_envelope 0 {} 10 99 1 {} 32 1 40 {} {}",
        id_ok.raw,
        id_ok.raw,
        fmt_hex(b"hi"),
        fmt_hex(&valid_frm)
    );

    let rust_cases = [
        c_checksum,
        c_dataid,
        c_stamp_resp,
        c_profile1,
        c_replay,
        c_envelope,
    ];
    let perturbed: [&str; LIVE_NEGATIVE_CONTROLS] = [
        &bad_checksum,
        &bad_dataid,
        &bad_stamp_resp,
        &bad_profile1,
        &bad_replay,
        &bad_envelope,
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Parse a decimal or `0x`/`0X`-prefixed hexadecimal 64-bit DRT seed.
///
/// Accepts the exact `0x{:016x}` format printed by the DRT CLI.
///
/// # Errors
///
/// Returns an error if `raw` is not a valid decimal or `0x`-prefixed hexadecimal `u64`.
pub fn parse_seed(raw: &str) -> Result<u64, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hexadecimal --seed value '{raw}': {e}"))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|e| format!("invalid --seed value '{raw}': {e}"))
    }
}

/// Resolve the default path to the compiled Lean oracle binary (`proofs/.lake/build/bin/up-wire-e2e-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_WIRE_E2E_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../proofs/.lake/build/bin/up-wire-e2e-drt")
}

/// Run the full 660-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}
