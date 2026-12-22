// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-wire-e2e C2 (up-verify-harness check-oracle).
//!
//! Reads `<case-id>\t<op>\t<arg>...` vectors on stdin (decimal integers, hex bytes, `-` = empty)
//! and prints one `<case-id>\t<op>\t<field>=<value>...\tbranch=<label>` row per case, driving only
//! the public API of the unmodified crate. Structured inputs (alternative byte strings, Data-ID
//! endpoints, replay counter walks, declared-ID sets, response rows) are derived from the
//! primitive arguments with the same arithmetic as `lean/Oracle.lean`, and the derived values are
//! printed, so the construction itself is cross-checked.

use std::io::{self, BufRead, Write};
use up_wire_e2e::checksum::{sha256, Crc64Block, Crc64Xz};
use up_wire_e2e::data_id::{CanonicalEndpoint, DataId, DataIdTuple};
use up_wire_e2e::profile1::{E2eError, E2eProfile1, FrameKind, ReplyDescriptor, ReplyExpectation};
use up_wire_e2e::replay::{ReplayRefusal, ReplayRoute, ReplayWindow, SequenceStamp};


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

fn fault(r: &Result<SequenceStamp, E2eError>) -> &'static str {
    match r {
        Ok(_) => "ok",
        Err(E2eError::Corrupt) => "corrupt",
        Err(E2eError::UndeclaredId) => "undeclared",
        Err(E2eError::IdentityMismatch) => "mismatch",
        Err(_) => "other",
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
    let st = E2eProfile1::extract_stamp(&frame);
    let branch = ["topic", "request", "response"][k.min(2) as usize];
    format!(
        "stored={:016x}\tcounter={:016x}\tincarnation={:032x}\tbranch={branch}",
        E2eProfile1::stored_crc(frame_kind(k), &frame),
        st.counter,
        st.incarnation
    )
}

fn topic(n: u128) -> u64 {
    (0x8000 + n % 0x7fff) as u64
}

fn method(n: u128) -> u64 {
    (1 + n % 0x7fff) as u64
}

/// `dataid` resources: `(source, route, sink)` from the shape selector (0 raw, 1 domain-valid
/// for the kind, 2 domain-valid with the sink presence flipped).
fn shape(kind: u128, sh: u128, r1: u128, r2: u128, r3: u128, has: bool) -> (u64, u64, Option<u64>) {
    let raw = (r1 as u64, r2 as u64, if has { Some(r3 as u64) } else { None });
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
        _ => (valid.0, valid.1, if valid.2.is_some() { None } else { Some(r3 as u64) }),
    }
}

fn opt_id(d: Option<DataId>) -> String {
    d.map_or("none".to_string(), |d| format!("{:08x}", d.raw))
}

fn op_dataid(a: &[&str]) -> String {
    let kind = num(a[0]);
    let tag = kind as u8;
    let (sa, ka) = (unhex(a[2]), unhex(a[3]));
    let (ty, inst, major) = (num(a[4]) as u64, num(a[5]) as u64, num(a[6]) as u64);
    let (src_res, route, sink_res) = shape(kind, num(a[1]), num(a[7]), num(a[8]), num(a[9]), num(a[10]) == 1);
    let src = CanonicalEndpoint { authority: &sa, type_id: ty, instance_id: inst, major_version: major, resource_id: src_res };
    let sink = sink_res.map(|r| CanonicalEndpoint { resource_id: r, authority: &ka, ..src });
    let dom = DataIdTuple::is_valid_wire_resource_domain(tag, src_res, route, sink_res);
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
    let (tuple, id, branch) = match DataIdTuple::from_wire_tag(tag, src, route, sink) {
        None => ("none".to_string(), "none".to_string(), "none"),
        Some(t) => {
            let (buf, len) = t.materialize();
            let ok = t.kind_tag() == tag
                && usize::from(t.sender().authority_len()) == t.sender().authority_bytes().len()
                && t.route_octets() == (route as u16).to_be_bytes()
                && t.sink().is_some() == sink.is_some();
            let branch = ["", "pub", "req", "res", "not"][usize::from(tag).min(4)];
            (format!("{}{}", hex(&buf[..len]), if ok { "" } else { "!" }), format!("{:08x}", t.derive_id().raw), branch)
        }
    };
    let sink_s = sink_res.map_or("-".to_string(), |r| r.to_string());
    format!(
        "src={src_res}\troute={route}\tsink={sink_s}\tdomain={}\ttuple={tuple}\tid={id}\tgeneric={generic}\ttyped={typed}\ttyped_tuple={typed_tuple}\tbranch={branch}",
        b(dom)
    )
}

fn op_stamp(a: &[&str]) -> String {
    let (c, st, ent) = (num(a[0]) as u64, num(a[1]) as u64, num(a[2]) as u32);
    let inc = (u128::from(st) << 32) | u128::from(ent);
    let valid = SequenceStamp::new(c, inc).is_wire_valid();
    match SequenceStamp::from_parts(c, st, ent) {
        Some(s) => format!(
            "stamp={:016x}:{:032x}\tvalid={}\tbranch=some",
            s.counter,
            s.incarnation,
            b(valid)
        ),
        None => format!("stamp=none\tvalid={}\tbranch=none", b(valid)),
    }
}

/// `replay`: the counter walk encoded by `ops` (one step per byte).
fn walk(start: u64, ops: &[u8]) -> (Vec<u64>, u64) {
    let (mut seq, mut cur) = (Vec::new(), start);
    for &op in ops {
        let (k, m) = (op % 7, u64::from(op / 7));
        let next = match k {
            0 => cur.saturating_add(1 + m % 10),
            1 => cur.saturating_add([62, 63, 64, 65, 100, 500][(m % 6) as usize]),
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
                    cur.saturating_add(m * 4 - 72)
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

fn op_replay(a: &[&str]) -> String {
    let route = if num(a[0]) == 1 { ReplayRoute::Request } else { ReplayRoute::Topic };
    let start = num(a[1]) as u64;
    let (seq, cur) = walk(start, &unhex(a[2]));
    let q = cur - (num(a[3]) as u64).min(cur);
    let w0 = ReplayWindow::start(start);
    let mut w = w0;
    let mut steps = Vec::new();
    let mut seen = [false; 4];
    for &c in &seq {
        let d = w.judge(route, c);
        let wc = d.refusal.and_then(ReplayRefusal::wire_code).map_or("-".to_string(), |n| n.to_string());
        steps.push(format!("{}:{wc}:{}:{}", cause(d.refusal), d.lost, b(d.gap)));
        match d.refusal {
            Some(ReplayRefusal::LateTopic) => seen[0] = true,
            Some(ReplayRefusal::Duplicate) => seen[1] = true,
            Some(ReplayRefusal::OutOfWindow) => seen[2] = true,
            Some(ReplayRefusal::BelowFloor) => seen[3] = true,
            _ => {}
        }
        w = d.window;
    }
    let h = w0.apply_history(route, &seq);
    let hist = h.floor() == w.floor() && h.high() == w.high() && h.seen_mask() == w.seen_mask();
    let branch = ["late", "dup", "out", "below"].iter().zip(seen).find(|(_, s)| *s).map_or("clean", |(l, _)| *l);
    let seq_s: Vec<String> = seq.iter().map(u64::to_string).collect();
    format!(
        "seq={}\tsteps={}\tfloor={}\thigh={}\tmask={:016x}\tpending={}\tmissing={}\tevicted={}\thistory={}\tbranch={branch}",
        if seq_s.is_empty() { "-".to_string() } else { seq_s.join(",") },
        if steps.is_empty() { "-".to_string() } else { steps.join(",") },
        w.floor(),
        w.high(),
        w.seen_mask(),
        w.pending_holes(),
        b(w.is_missing(q)),
        w.evicted(num(a[4]) as u64),
        b(hist)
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
        Ok(s) => format!("{:016x}:{:032x}", s.counter, s.incarnation),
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
    let kind = if rpc { FrameKind::Request } else { FrameKind::Topic };
    match E2eProfile1::protect_origin(DataId::new(id), c, st, ent, rpc, &pay) {
        Err(e) => format!("result=err:{}\tbranch=err", send_err(e)),
        Ok(h) => {
            let frame = [h.as_bytes(), &pay].concat();
            let ok = h.byte_len() == h.as_bytes().len()
                && h.stored_crc() == E2eProfile1::stored_crc(kind, &frame)
                && h.data_id().raw == id
                && h.declared_extent() as usize == frame.len()
                && h.stamp().counter == E2eProfile1::extract_stamp(&frame).counter;
            let (v1, v2) = verify_both(kind, exp, &decl, &frame, flip);
            let branch = format!("{}_{}", if rpc { "req" } else { "topic" }, v1.split('\t').next().unwrap_or(""));
            format!("result=ok\theader={}{}\tverify={v1}\tflipped={v2}\tbranch={branch}", hex(h.as_bytes()), if ok { "" } else { "!" })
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
    let desc = ReplyDescriptor {
        server_id: DataId::new(srv),
        client_id: DataId::new(cli),
        sent_stamp: SequenceStamp::new(c, inc),
        result_code: res,
        status_code: st,
        refusal_code: rf,
    };
    let row = format!("row={res}:{st}:{rf}:{outer}");
    let fields = match E2eProfile1::check_response_fields(res, st, rf) {
        Ok(()) => "ok",
        Err(e) => send_err(e),
    };
    match E2eProfile1::protect_reply(&desc, &pay) {
        Err(e) => format!("{row}\tfields={fields}\tresult=err:{}\tbranch=err", send_err(e)),
        Ok(h) => {
            let frame = [h.as_bytes(), &pay].concat();
            let (v1, v2) = verify_both(FrameKind::Response, exp, &decl, &frame, flip);
            let exp_call = ReplyExpectation { client_id: DataId::new(cli), sent_stamp: desc.sent_stamp, outer_commstatus: outer };
            let echoes = E2eProfile1::echoes_request(&exp_call, &frame);
            let branch = v1.split('\t').next().unwrap_or("").to_string();
            format!(
                "{row}\tfields={fields}\tresult=ok\theader={}\tverify={v1}\techoes={}\tflipped={v2}\tbranch={branch}",
                hex(h.as_bytes()),
                b(echoes)
            )
        }
    }
}

fn main() {
    let stdin = io::stdin();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        let p: Vec<&str> = line.split('\t').collect();
        if p.len() < 2 {
            continue;
        }
        let a = &p[2..];
        let row = match p[1] {
            "crc" => op_crc(a),
            "sha" => op_sha(a),
            "field" => op_field(a),
            "dataid" => op_dataid(a),
            "stamp" => op_stamp(a),
            "replay" => op_replay(a),
            "p1_origin" => op_p1_origin(a),
            "p1_reply" => op_p1_reply(a),
            _ => "unknown=1\tbranch=unknown".to_string(),
        };
        let _ = writeln!(out, "{}\t{}\t{row}", p[0], p[1]);
    }
}
