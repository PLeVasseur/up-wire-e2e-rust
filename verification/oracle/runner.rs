// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-e2e C3 (up-verify-harness check-oracle).
//!
//! Reads `<case-id>\t<op>\t<arg>...` vectors on stdin (decimal integers, hex bytes, `-` = empty)
//! and prints one `<case-id>\t<op>\t<field>=<value>...\tbranch=<label>` row per case, driving only
//! the public API of the unmodified crate. Structured inputs (alternative byte strings, Data-ID
//! endpoints, replay counter walks, declared-ID sets, response rows) are derived from the
//! primitive arguments with the same arithmetic as `lean/Oracle.lean`, and the derived values are
//! printed, so the construction itself is cross-checked.

use std::io::{self, BufRead, Write};
use up_core::UStatusCode;
use up_wire_e2e::{
    sha256, AdmitError, CanonicalEndpoint, Crc64Block, Crc64Xz, DataId, DataIdError, DataIdTuple, E2eError,
    E2eProfile1, EndpointError, FrameKind, Incarnation, OriginKind, RefusalKind, ReplayDelivery, ReplayRefusal,
    ReplayRoute, ReplayWindow, ReplyDescriptor, ReplyExpectation, ResponseFields, RouteResources, SequenceCounter,
    SequenceStamp, SlotExpectation, StartMillis, VerifiedPayload,
};

/// Response `(result, status, refusal)` rows: 9 legal, then 16 illegal (`p1_reply` `row`).
const ROWS: [(u8, u16, u8); 25] = [
    (0, 0, 0),
    (1, 1, 0),
    (1, 3, 0),
    (1, 16, 0),
    (2, 10, 1),
    (2, 10, 7),
    (3, 10, 1),
    (3, 10, 4),
    (3, 10, 7),
    (0, 1, 0),
    (0, 0, 1),
    (1, 0, 0),
    (1, 17, 0),
    (1, 3, 1),
    (1, 65535, 0),
    (2, 9, 1),
    (2, 11, 1),
    (2, 10, 0),
    (2, 10, 8),
    (3, 0, 1),
    (3, 10, 0),
    (3, 10, 8),
    (3, 10, 255),
    (4, 0, 0),
    (255, 10, 1),
];

fn hex(bs: &[u8]) -> String {
    if bs.is_empty() {
        return "-".to_string();
    }
    let mut s = String::with_capacity(bs.len() * 2);
    for b in bs {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0)).collect()
}

fn num(s: &str) -> u128 {
    s.parse().unwrap_or(0)
}

fn b(v: bool) -> u8 {
    u8::from(v)
}

fn check_invariant(ok: bool, name: &str) {
    if !ok {
        eprintln!("runner invariant failed: {name}");
        std::process::exit(2);
    }
}

fn fault(r: &Result<VerifiedPayload<'_>, E2eError>) -> &'static str {
    r.as_ref().map_or_else(|e| fault_of(*e), |_| "ok")
}

fn fault_of(e: E2eError) -> &'static str {
    match e {
        E2eError::Corrupt => "corrupt",
        E2eError::UndeclaredId => "undeclared",
        E2eError::IdentityMismatch => "mismatch",
        _ => "other",
    }
}

fn send_err(e: E2eError) -> &'static str {
    match e {
        E2eError::ExtentOverflow => "extent",
        E2eError::StartOutOfRange => "start",
        E2eError::CounterOutOfRange => "counter",
        E2eError::IncarnationOutOfRange => "incarnation",
        E2eError::InvalidResultCode => "result",
        E2eError::InvalidStatusCode => "status",
        E2eError::InvalidRefusalCode => "refusal",
        _ => "other",
    }
}

fn cause(r: Option<ReplayRefusal>) -> &'static str {
    match r {
        None => "ok",
        Some(ReplayRefusal::BelowFloor) => "bf",
        Some(ReplayRefusal::OutOfWindow) => "ow",
        Some(ReplayRefusal::Duplicate) => "dup",
        Some(ReplayRefusal::LateTopic) => "lt",
        Some(ReplayRefusal::Stale) => "stale",
        Some(ReplayRefusal::Retired) => "ret",
        Some(ReplayRefusal::Older) => "old",
        Some(ReplayRefusal::Contended) => "cont",
    }
}

/// `crc`: the alternative byte string for the single-octet fault check.
fn alternative(all: &[u8], mode: u128, pos: u128, x: u8) -> Vec<u8> {
    let mut alt = all.to_vec();
    let n = alt.len() as u128;
    match mode {
        0 if n > 0 => alt[(pos % n) as usize] ^= x,
        2 if n > 1 => {
            let p = pos % n;
            let q = (p + 1 + (pos / 7) % (n - 1)) % n;
            alt[p as usize] ^= x;
            alt[q as usize] ^= x;
        }
        3 => alt.push(0),
        _ => {}
    }
    alt
}

fn op_crc(a: &[&str]) -> String {
    let (head, tail) = (unhex(a[0]), unhex(a[1]));
    let all = [head.as_slice(), tail.as_slice()].concat();
    let alt = alternative(&all, num(a[2]), num(a[3]), num(a[4]) as u8);
    let block = Crc64Block::seal(&head, &tail);
    let bad = Crc64Block { tag: block.tag ^ 1, ..block };
    let (h, tag, p) = block.serialize();
    let ser = [h, &tag[..], p].concat();
    let flt = Crc64Xz::single_octet_fault(&all, &alt);
    let branch = if flt { "fault" } else if alt == all { "same" } else { "other" };
    format!(
        "alt={}\tcrc={:016x}\tpair={:016x}\tverify={}\tbad={}\tser={}\tfault={}\tbranch={branch}",
        hex(&alt),
        Crc64Xz::compute(&all),
        Crc64Xz::compute_pair(&head, &tail),
        b(block.verify()),
        b(bad.verify()),
        hex(&ser),
        b(flt)
    )
}

fn op_sha(a: &[&str]) -> String {
    let msg = unhex(a[0]);
    let blocks = (msg.len() + 9).div_ceil(64);
    let branch = match blocks {
        1 => "one",
        2 => "two",
        _ => "many",
    };
    format!("digest={}\tbranch={branch}", hex(&sha256(&msg)))
}

fn frame_kind(n: u128) -> FrameKind {
    match n {
        0 => FrameKind::Topic,
        1 => FrameKind::Request,
        _ => FrameKind::Response,
    }
}

fn op_field(a: &[&str]) -> String {
    let frame = unhex(a[0]);
    let k = num(a[1]);
    let none = || "none".to_string();
    let stamp = E2eProfile1::extract_stamp(&frame);
    let branch = if stamp.is_none() { "short" } else { ["topic", "request", "response"][k.min(2) as usize] };
    format!(
        "stored={}\tcounter={}\tincarnation={}\tbranch={branch}",
        E2eProfile1::stored_crc(frame_kind(k), &frame).map_or_else(none, |c| format!("{c:016x}")),
        stamp.map_or_else(none, |s| format!("{:016x}", s.counter.get())),
        stamp.map_or_else(none, |s| format!("{:032x}", s.incarnation.get()))
    )
}

fn topic(n: u128) -> u16 {
    (0x8000 + n % 0x7fff) as u16
}

fn method(n: u128) -> u16 {
    (1 + n % 0x7fff) as u16
}

/// `dataid` resources: `(source, route, sink)` from the shape selector (0 raw, 1 domain-valid
/// for the kind, 2 domain-valid with the sink presence flipped).
fn shape(kind: u128, sh: u128, r1: u128, r2: u128, r3: u128, has: bool) -> (u16, u16, Option<u16>) {
    let raw = (r1 as u16, r2 as u16, if has { Some(r3 as u16) } else { None });
    let valid = match kind {
        1 => (topic(r1), topic(r2), None),
        2 => (0, method(r2), Some(method(r3))),
        3 => (method(r1), method(r2), None),
        4 => (topic(r1), topic(r2), Some(0)),
        _ => raw,
    };
    match sh {
        0 => raw,
        1 => valid,
        _ => (valid.0, valid.1, if valid.2.is_some() { None } else { Some(r3 as u16) }),
    }
}

fn opt_id(d: Result<DataId, DataIdError>) -> String {
    d.map_or("none".to_string(), |d| format!("{:08x}", d.raw))
}

fn endpoint_why(e: EndpointError) -> &'static str {
    match e {
        EndpointError::AuthorityTooLong => "long",
        EndpointError::AuthorityNotAscii => "ascii",
        EndpointError::ReservedType => "type",
        EndpointError::ReservedInstance => "instance",
        EndpointError::ReservedMajorVersion => "major",
        EndpointError::ReservedResource => "resource",
    }
}

fn why(r: Result<(), DataIdError>) -> String {
    match r {
        Ok(()) => "ok".to_string(),
        Err(DataIdError::UnknownKind) => "kind".to_string(),
        Err(DataIdError::MissingSink) => "missing_sink".to_string(),
        Err(DataIdError::UnexpectedSink) => "extra_sink".to_string(),
        Err(DataIdError::SourceResource) => "source".to_string(),
        Err(DataIdError::RouteResource) => "route".to_string(),
        Err(DataIdError::SinkResource) => "sink".to_string(),
        Err(DataIdError::Source(e)) => format!("source_{}", endpoint_why(e)),
        Err(DataIdError::Sink(e)) => format!("sink_{}", endpoint_why(e)),
    }
}

fn op_dataid(a: &[&str]) -> String {
    let kind = num(a[0]);
    let tag = kind as u8;
    let (sa, ka) = (unhex(a[2]), unhex(a[3]));
    let (ty, inst, major) = (num(a[4]) as u16, num(a[5]) as u16, num(a[6]) as u8);
    let (src_res, route, sink_res) = shape(kind, num(a[1]), num(a[7]), num(a[8]), num(a[9]), num(a[10]) == 1);
    let src = CanonicalEndpoint { authority: &sa, type_id: ty, instance_id: inst, major_version: major, resource_id: src_res };
    let sink = sink_res.map(|r| CanonicalEndpoint { resource_id: r, authority: &ka, ..src });
    let dom = DataIdTuple::check_wire_resources(tag, RouteResources { source: src_res, route, sink: sink_res });
    let typed = match (tag, sink) {
        (1, None) => opt_id(DataId::derive_publish(src, route)),
        (2, Some(k)) => opt_id(DataId::derive_request(src, route, k)),
        (3, None) => opt_id(DataId::derive_response(src, route)),
        (4, Some(k)) => opt_id(DataId::derive_notification(src, route, k)),
        _ => "na".to_string(),
    };
    let typed_tuple = match (tag, sink) {
        (1, None) => Some(DataIdTuple::for_publish(src, route)),
        (2, Some(k)) => Some(DataIdTuple::for_request(src, route, k)),
        (3, None) => Some(DataIdTuple::for_response(src, route)),
        (4, Some(k)) => Some(DataIdTuple::for_notification(src, route, k)),
        _ => None,
    };
    let typed_tuple = typed_tuple.map_or("na".to_string(), |t| opt_id(t.map(DataIdTuple::derive_id)));
    let generic = opt_id(DataId::derive_from_wire_tag(tag, src, route, sink));
    let built = DataIdTuple::from_wire_tag(tag, src, route, sink);
    let (tuple, id, branch) = match built {
        Err(_) => ("none".to_string(), "none".to_string(), "none"),
        Ok(t) => {
            check_invariant(t.kind_tag() == tag, "dataid.kind_tag");
            check_invariant(
                usize::from(t.sender().authority_len()) == t.sender().authority_bytes().len(),
                "dataid.sender_authority_len",
            );
            check_invariant(t.route_octets() == route.to_be_bytes(), "dataid.route_octets");
            check_invariant(t.sink().is_some() == sink.is_some(), "dataid.sink_presence");
            let branch = ["", "pub", "req", "res", "not"][usize::from(tag).min(4)];
            let bytes = t.materialize();
            (hex(bytes.as_bytes()), format!("{:08x}", t.derive_id().raw), branch)
        }
    };
    let sink_s = sink_res.map_or("-".to_string(), |r| r.to_string());
    format!(
        "src={src_res}\troute={route}\tsink={sink_s}\tdomain={}\twhy={}\ttuple={tuple}\tid={id}\tgeneric={generic}\ttyped={typed}\ttyped_tuple={typed_tuple}\tbranch={branch}",
        b(dom.is_ok()),
        why(built.map(|_| ()))
    )
}

fn op_stamp(a: &[&str]) -> String {
    let (c, st, ent) = (num(a[0]) as u64, num(a[1]) as u64, num(a[2]) as u32);
    let inc = (u128::from(st) << 32) | u128::from(ent);
    let counter_ok = b(SequenceCounter::new(c).is_ok());
    let incarnation_ok = b(Incarnation::new(inc).is_ok());
    match (SequenceCounter::new(c), StartMillis::new(st)) {
        (Ok(c), Ok(st)) => {
            let s = SequenceStamp::new(c, Incarnation::from_start(st, ent));
            format!(
                "stamp={:016x}:{:032x}\tcounter_ok={counter_ok}\tincarnation_ok={incarnation_ok}\tbranch=some",
                s.counter.get(), s.incarnation.get()
            )
        }
        _ => format!("stamp=none\tcounter_ok={counter_ok}\tincarnation_ok={incarnation_ok}\tbranch=none"),
    }
}

/// Largest 48-bit counter, where the walks saturate.
const COUNTER_MAX: u64 = (1 << 48) - 1;

fn add(a: u64, b: u64) -> u64 {
    a.saturating_add(b).min(COUNTER_MAX)
}

/// Every walk stays in range, so this never panics.
fn counter(raw: u64) -> SequenceCounter {
    SequenceCounter::new(raw).unwrap()
}

/// `replay`: the counter walk encoded by `ops` (one step per byte).
fn walk(start: u64, ops: &[u8]) -> (Vec<u64>, u64) {
    let (mut seq, mut cur) = (Vec::new(), start);
    for &op in ops {
        let (k, m) = (op % 7, u64::from(op / 7));
        let next = match k {
            0 => add(cur, 1 + m % 10),
            1 => add(cur, [62, 63, 64, 65, 100, 500][(m % 6) as usize]),
            2 => cur - m.min(cur),
            3 => cur.saturating_sub([64, 65, 128][(m % 3) as usize]),
            4 => start - (1 + m % 10).min(start),
            5 => {
                if m % 2 == 0 {
                    start
                } else {
                    cur
                }
            }
            _ => {
                if m * 4 >= 72 {
                    add(cur, m * 4 - 72)
                } else {
                    cur.saturating_sub(72 - m * 4)
                }
            }
        };
        if k <= 1 {
            cur = cur.max(next);
        }
        seq.push(next);
    }
    (seq, cur)
}

/// One judged counter: cause, wire code, loss, gap and whether the window is unchanged.
fn judged(r: Result<ReplayDelivery, ReplayRefusal>, same: bool) -> String {
    let d = r.unwrap_or(ReplayDelivery { lost: 0, gap: false });
    let wc = r.err().and_then(ReplayRefusal::refusal_kind).map_or("-".to_string(), |k| RefusalKind::wire_code(k).to_string());
    format!("{}:{wc}:{}:{}:{}", cause(r.err()), d.lost, b(d.gap), b(same))
}

fn marks(w: &ReplayWindow) -> (u64, u64, u64) {
    (w.floor().get(), w.high().get(), w.seen_mask())
}

fn op_replay(a: &[&str]) -> String {
    let route = if num(a[0]) == 1 { ReplayRoute::Request } else { ReplayRoute::Topic };
    let start = num(a[1]) as u64;
    let (seq, cur) = walk(start, &unhex(a[2]));
    let q = cur - (num(a[3]) as u64).min(cur);
    let mut w = ReplayWindow::start(counter(start));
    let mut steps = Vec::new();
    let mut seen = [false; 4];
    for &c in &seq {
        let before = marks(&w);
        let r = w.judge(route, counter(c));
        steps.push(judged(r, marks(&w) == before));
        match r {
            Err(ReplayRefusal::LateTopic) => seen[0] = true,
            Err(ReplayRefusal::Duplicate) => seen[1] = true,
            Err(ReplayRefusal::OutOfWindow) => seen[2] = true,
            Err(ReplayRefusal::BelowFloor) => seen[3] = true,
            _ => {}
        }
    }
    let mut h = ReplayWindow::start(counter(start));
    h.apply_history(route, &seq.iter().map(|c| counter(*c)).collect::<Vec<_>>());
    let branch = ["late", "dup", "out", "below"].iter().zip(seen).find(|(_, s)| *s).map_or("clean", |(l, _)| *l);
    let seq_s: Vec<String> = seq.iter().map(u64::to_string).collect();
    format!(
        "seq={}\tsteps={}\tfloor={}\thigh={}\tmask={:016x}\tpending={}\tmissing={}\tevicted={}\thistory={}\tbranch={branch}",
        if seq_s.is_empty() { "-".to_string() } else { seq_s.join(",") },
        if steps.is_empty() { "-".to_string() } else { steps.join(",") },
        w.floor().get(),
        w.high().get(),
        w.seen_mask(),
        w.pending_holes(),
        b(w.is_missing(counter(q))),
        w.evicted(num(a[4]) as u64),
        b(h == w)
    )
}

/// `admit`: every counter of the walk is sealed into a frame, possibly damaged, and offered to one
/// window. `tam[i] % 8` selects the damage: 4 one flipped bit, 5 another incarnation, 6 an
/// undeclared ID, 7 a declared but unexpected ID, anything else none.
fn op_admit(a: &[&str]) -> String {
    let rpc = num(a[0]) == 1;
    let (route, kind) = if rpc { (ReplayRoute::Request, OriginKind::Request) } else { (ReplayRoute::Topic, OriginKind::Topic) };
    let start = num(a[1]) as u64;
    let (seq, _) = walk(start, &unhex(a[2]));
    let tam = unhex(a[3]);
    let id = num(a[4]) as u32;
    let mut w = ReplayWindow::start(counter(start));
    let (mut steps, mut last) = (Vec::new(), "empty");
    for (i, &c) in seq.iter().enumerate() {
        let t = tam.get(i).copied().unwrap_or(0);
        let mode = t % 8;
        let epoch = |raw: u128| Incarnation::new(raw).unwrap();
        let sent = SequenceStamp::new(counter(c), epoch(if mode == 5 { 8 } else { 7 }));
        let pay = [i as u8, t];
        let header = E2eProfile1::protect_origin(kind, DataId::new(id), sent, &pay).unwrap();
        let mut frame = [header.as_bytes(), &pay].concat();
        if mode == 4 {
            let at = usize::from(t / 8) % frame.len();
            frame[at] ^= 1;
        }
        let other = DataId::new(id ^ 1);
        let both = [DataId::new(id), other];
        let slot = SlotExpectation {
            route,
            incarnation: epoch(7),
            source_id: if mode == 7 { other } else { DataId::new(id) },
            declared: if mode == 6 { &both[1..] } else { &both },
        };
        let before = marks(&w);
        let r = w.admit(slot, &frame);
        let same = marks(&w) == before;
        let (step, label) = match r {
            Ok(f) => {
                check_invariant(f.payload() == pay, "admit.payload");
                check_invariant(f.verified().stamp() == sent, "admit.stamp");
                (judged(Ok(f.delivery()), same), "delivered")
            }
            Err(AdmitError::Replay(e)) => {
                let label = match e {
                    ReplayRefusal::LateTopic => "late",
                    ReplayRefusal::Duplicate => "dup",
                    _ => "refused",
                };
                (judged(Err(e), same), label)
            }
            Err(AdmitError::Frame(e)) => (format!("{}:{}", fault_of(e), b(same)), fault_of(e)),
            Err(AdmitError::OtherIncarnation(i)) => (format!("epoch{}:{}", i.get(), b(same)), "incarnation"),
        };
        steps.push(step);
        last = label;
    }
    format!(
        "steps={}\tfloor={}\thigh={}\tmask={:016x}\tbranch={last}",
        if steps.is_empty() { "-".to_string() } else { steps.join(",") },
        w.floor().get(),
        w.high().get(),
        w.seen_mask()
    )
}

/// `p1_origin` / `p1_reply`: the declared set and expected ID of identity case `case`.
fn identity(case: u128, id: u32, other: u32, origin: bool) -> (Vec<u32>, u32) {
    match (case, origin) {
        (0, true) => (vec![id, id ^ 0x55aa], id),
        (1, true) => (vec![id ^ 1], id),
        (2, true) => (vec![id, id ^ 0x1234], id ^ 0x1234),
        (_, true) => (vec![], id),
        (0, false) => (vec![id], id),
        (1, false) => (vec![id ^ 7], id),
        (2, false) => (vec![id, id ^ 9], id ^ 9),
        (_, false) => (vec![id, other], id),
    }
}

fn verify_both(kind: FrameKind, exp: u32, decl: &[u32], frame: &[u8], flip: i128) -> (String, String) {
    let ids: Vec<DataId> = decl.iter().map(|d| DataId::new(*d)).collect();
    let v1 = E2eProfile1::verify_serialized(kind, DataId::new(exp), &ids, frame);
    let stamp = match &v1 {
        Ok(v) => {
            let s = v.stamp();
            check_invariant(v.payload() == &frame[kind.header_size()..], "verify.payload");
            check_invariant(E2eProfile1::extract_stamp(frame) == Some(s), "verify.extract_stamp");
            format!("{:016x}:{:032x}", s.counter.get(), s.incarnation.get())
        }
        Err(_) => "-".to_string(),
    };
    let mut f2 = frame.to_vec();
    if flip >= 0 && (flip as usize) < f2.len() {
        f2[flip as usize] ^= 1;
    }
    let v2 = E2eProfile1::verify_serialized(kind, DataId::new(exp), &ids, &f2);
    (format!("{}\tstamp={stamp}", fault(&v1)), fault(&v2).to_string())
}

fn op_p1_origin(a: &[&str]) -> String {
    let (id, c, st, ent, rpc) = (num(a[0]) as u32, num(a[1]) as u64, num(a[2]) as u64, num(a[3]) as u32, num(a[4]) == 1);
    let pay = unhex(a[5]);
    let (decl, exp) = identity(num(a[6]), id, 0, true);
    let flip: i128 = a[7].parse().unwrap_or(-1);
    let origin = if rpc { OriginKind::Request } else { OriginKind::Topic };
    let kind = origin.frame_kind();
    let sealed = SequenceCounter::new(c)
        .and_then(|c| Ok(SequenceStamp::new(c, Incarnation::from_start(StartMillis::new(st)?, ent))))
        .and_then(|stamp| E2eProfile1::protect_origin(origin, DataId::new(id), stamp, &pay));
    match sealed {
        Err(e) => format!("result=err:{}\tbranch=err", send_err(e)),
        Ok(h) => {
            let frame = [h.as_bytes(), &pay].concat();
            check_invariant(h.byte_len() == h.as_bytes().len(), "p1_origin.byte_len");
            check_invariant(
                Some(h.stored_crc()) == E2eProfile1::stored_crc(kind, &frame),
                "p1_origin.stored_crc",
            );
            check_invariant(h.data_id().raw == id, "p1_origin.data_id");
            check_invariant(h.declared_extent() as usize == frame.len(), "p1_origin.declared_extent");
            check_invariant(Some(h.stamp()) == E2eProfile1::extract_stamp(&frame), "p1_origin.stamp");
            let (v1, v2) = verify_both(kind, exp, &decl, &frame, flip);
            let branch = format!("{}_{}", if rpc { "req" } else { "topic" }, v1.split('\t').next().unwrap_or(""));
            format!("result=ok\theader={}\tverify={v1}\tflipped={v2}\tbranch={branch}", hex(h.as_bytes()))
        }
    }
}

fn outer_status(mode: u128, st: u16) -> i32 {
    match mode {
        0 => i32::from(st),
        1 => -1,
        2 => i32::MIN,
        3 => 65536 + i32::from(st),
        _ => (i32::from(st) + 1) % 17,
    }
}

fn op_p1_reply(a: &[&str]) -> String {
    let (srv, cli, c, inc) = (num(a[0]) as u32, num(a[1]) as u32, num(a[2]) as u64, num(a[3]));
    let (res, st, rf) = ROWS[(num(a[4]) % 25) as usize];
    let pay = unhex(a[5]);
    let (decl, exp) = identity(num(a[6]), srv, cli, false);
    let outer = outer_status(num(a[7]), st);
    let flip: i128 = a[8].parse().unwrap_or(-1);
    let row = format!("row={res}:{st}:{rf}:{outer}");
    let raw = ResponseFields { result: res, status: st, refusal: rf };
    let fields = match raw.decode() {
        Ok(o) if o.to_fields() == raw => "ok",
        Ok(_) => "lossy",
        Err(e) => send_err(e),
    };
    let reply = SequenceCounter::new(c)
        .and_then(|c| Ok(SequenceStamp::new(c, Incarnation::new(inc)?)))
        .and_then(|sent_stamp| {
            Ok(ReplyDescriptor { server_id: DataId::new(srv), client_id: DataId::new(cli), sent_stamp, outcome: raw.decode()? })
        });
    let sealed = reply.and_then(|r| E2eProfile1::protect_reply(&r, &pay).map(|h| (r, h)));
    match sealed {
        Err(e) => format!("{row}\tfields={fields}\tresult=err:{}\tbranch=err", send_err(e)),
        Ok((desc, h)) => {
            let frame = [h.as_bytes(), &pay].concat();
            let (v1, v2) = verify_both(FrameKind::Response, exp, &decl, &frame, flip);
            let call = ReplyExpectation {
                client_id: desc.client_id,
                sent_stamp: desc.sent_stamp,
                outer_commstatus: UStatusCode::from_raw(outer),
            };
            // The echo check needs a verified reply, whatever the identity case above expects.
            let view = E2eProfile1::verify_serialized(FrameKind::Response, desc.server_id, &[desc.server_id], &frame);
            let (view_ok, outcome_eq, echo_eq) = match view {
                Ok(v) => {
                    let outcome_eq = b(v.reply_outcome() == Some(desc.outcome));
                    let echo_eq = b(v.check_echo(&call).is_ok());
                    ("1", outcome_eq.to_string(), echo_eq.to_string())
                }
                Err(_) => ("0", "na".to_string(), "na".to_string()),
            };
            let branch = v1.split('\t').next().unwrap_or("").to_string();
            format!(
                "{row}\tfields={fields}\tresult=ok\theader={}\tverify={v1}\tview_ok={view_ok}\toutcome_eq={outcome_eq}\techo_eq={echo_eq}\tflipped={v2}\tbranch={branch}",
                hex(h.as_bytes())
            )
        }
    }
}

fn main() -> io::Result<()> {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let line = line?;
        let p: Vec<&str> = line.split('\t').collect();
        check_invariant(p.len() >= 2, "input.columns");
        let a = &p[2..];
        let row = match p[1] {
            "crc" => op_crc(a),
            "sha" => op_sha(a),
            "field" => op_field(a),
            "dataid" => op_dataid(a),
            "stamp" => op_stamp(a),
            "replay" => op_replay(a),
            "admit" => op_admit(a),
            "p1_origin" => op_p1_origin(a),
            "p1_reply" => op_p1_reply(a),
            _ => "unknown=1\tbranch=unknown".to_string(),
        };
        writeln!(out, "{}\t{}\t{row}", p[0], p[1])?;
    }
    out.flush()?;
    Ok(())
}
