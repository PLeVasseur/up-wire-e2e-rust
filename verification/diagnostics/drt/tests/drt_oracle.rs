// SPDX-License-Identifier: Apache-2.0
//! Integration tests for the `up-wire-e2e` Rust-vs-Lean DRT harness.

use up_wire_e2e_diag_drt::{
    DEFAULT_SEED, DrtCase, LIVE_NEGATIVE_CONTROLS, TOTAL_VECTORS, default_oracle_path,
    generate_corpus, parse_seed, run_full_drt, verify_comparator_negative_control,
};

fn has_col(corpus: &[DrtCase], prefix: &str, col: usize, expected: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict.split_whitespace().nth(col) == Some(expected)
    })
}

fn has_col_prefix(corpus: &[DrtCase], prefix: &str, col: usize, expected_prefix: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.starts_with(expected_prefix))
    })
}

fn has_col_substring(corpus: &[DrtCase], prefix: &str, col: usize, needle: &str) -> bool {
    corpus.iter().any(|c| {
        c.rust_verdict.starts_with(prefix)
            && c.rust_verdict
                .split_whitespace()
                .nth(col)
                .is_some_and(|tok| tok.contains(needle))
    })
}

#[test]
fn drt_corpus_and_comparator_negative_control() -> Result<(), String> {
    let corpus = generate_corpus(DEFAULT_SEED)?;
    if corpus.len() != TOTAL_VECTORS {
        return Err(format!(
            "expected {TOTAL_VECTORS} DRT vectors, got {}",
            corpus.len()
        ));
    }

    // Verify exact column-level corpus non-degeneracy across all 6 categories.
    let col_checks: &[(&str, &str, usize, &str)] = &[
        // checksum: col 7=verify_ok, 8=single_octet_fault
        ("checksum verify=1", "checksum ", 7, "1"),
        ("checksum verify=0", "checksum ", 7, "0"),
        ("checksum single_fault=1", "checksum ", 8, "1"),
        ("checksum single_fault=0", "checksum ", 8, "0"),
        // dataid: col 2=res_check, 3=src_ep, 4=sink_ep, 5=tuple_res
        ("dataid res ok", "dataid ", 2, "ok"),
        ("dataid res unknown_kind", "dataid ", 2, "err:unknown_kind"),
        ("dataid res missing_sink", "dataid ", 2, "err:missing_sink"),
        (
            "dataid res unexpected_sink",
            "dataid ",
            2,
            "err:unexpected_sink",
        ),
        (
            "dataid res source_resource",
            "dataid ",
            2,
            "err:source_resource",
        ),
        (
            "dataid res route_resource",
            "dataid ",
            2,
            "err:route_resource",
        ),
        (
            "dataid res sink_resource",
            "dataid ",
            2,
            "err:sink_resource",
        ),
        (
            "dataid src authority_too_long",
            "dataid ",
            3,
            "err:authority_too_long",
        ),
        (
            "dataid src authority_not_ascii",
            "dataid ",
            3,
            "err:authority_not_ascii",
        ),
        (
            "dataid src invalid_authority",
            "dataid ",
            3,
            "err:invalid_authority",
        ),
        (
            "dataid src reserved_type",
            "dataid ",
            3,
            "err:reserved_type",
        ),
        (
            "dataid src reserved_instance",
            "dataid ",
            3,
            "err:reserved_instance",
        ),
        (
            "dataid src reserved_major",
            "dataid ",
            3,
            "err:reserved_major",
        ),
        (
            "dataid src reserved_resource",
            "dataid ",
            3,
            "err:reserved_resource",
        ),
        ("dataid sink absent", "dataid ", 4, "-"),
        (
            "dataid sink authority_too_long",
            "dataid ",
            4,
            "err:authority_too_long",
        ),
        (
            "dataid sink authority_not_ascii",
            "dataid ",
            4,
            "err:authority_not_ascii",
        ),
        (
            "dataid sink invalid_authority",
            "dataid ",
            4,
            "err:invalid_authority",
        ),
        (
            "dataid sink reserved_type",
            "dataid ",
            4,
            "err:reserved_type",
        ),
        (
            "dataid sink reserved_instance",
            "dataid ",
            4,
            "err:reserved_instance",
        ),
        (
            "dataid sink reserved_major",
            "dataid ",
            4,
            "err:reserved_major",
        ),
        (
            "dataid sink reserved_resource",
            "dataid ",
            4,
            "err:reserved_resource",
        ),
        // stamp_resp: col 2=ctr, 3=start_inc, 4=inc, 5=row, 6=ref_code, 7=replay_ref_kind
        (
            "stamp_resp ctr out_of_range",
            "stamp_resp ",
            2,
            "err:counter_out_of_range:11",
        ),
        (
            "stamp_resp start out_of_range",
            "stamp_resp ",
            3,
            "err:start_out_of_range:11",
        ),
        (
            "stamp_resp inc out_of_range",
            "stamp_resp ",
            4,
            "err:incarnation_out_of_range:11",
        ),
        ("stamp_resp row value", "stamp_resp ", 5, "ok:value:0:0:0"),
        (
            "stamp_resp row invalid_result",
            "stamp_resp ",
            5,
            "err:invalid_result:3",
        ),
        (
            "stamp_resp row invalid_status",
            "stamp_resp ",
            5,
            "err:invalid_status:3",
        ),
        (
            "stamp_resp row invalid_refusal",
            "stamp_resp ",
            5,
            "err:invalid_refusal:3",
        ),
        ("stamp_resp ref_code none", "stamp_resp ", 6, "none"),
        ("stamp_resp replay_ref none", "stamp_resp ", 7, "none"),
        // profile1: origin/reply/verify
        ("profile1 origin 32B", "profile1 ", 3, "32"),
        ("profile1 origin 48B", "profile1 ", 3, "48"),
        ("profile1 verify stored none", "profile1 ", 3, "none"),
        ("profile1 verify stamp none", "profile1 ", 4, "none"),
        ("profile1 verify integ ok", "profile1 ", 5, "ok"),
        (
            "profile1 verify integ corrupt",
            "profile1 ",
            5,
            "err:corrupt:15",
        ),
        ("profile1 verify class ok", "profile1 ", 6, "ok"),
        (
            "profile1 verify class undeclared",
            "profile1 ",
            6,
            "err:undeclared:7",
        ),
        (
            "profile1 verify class mismatch",
            "profile1 ",
            6,
            "err:mismatch:3",
        ),
        (
            "profile1 verify res corrupt",
            "profile1 ",
            7,
            "err:corrupt:15",
        ),
        (
            "profile1 verify res undeclared",
            "profile1 ",
            7,
            "err:undeclared:7",
        ),
        (
            "profile1 verify res mismatch",
            "profile1 ",
            7,
            "err:mismatch:3",
        ),
        // replay hist: col 11=is_seen, 12=is_missing
        ("replay hist is_seen=1", "replay ", 11, "1"),
        ("replay hist is_seen=0", "replay ", 11, "0"),
        ("replay hist is_missing=1", "replay ", 12, "1"),
        ("replay hist is_missing=0", "replay ", 12, "0"),
        // envelope: col 2=hdr_len, 3=trl_len, 5=direct_seal, 6=direct_verify, 7=enc_framed, 8=dec_framed
        ("envelope hdr 32", "envelope ", 2, "32"),
        ("envelope hdr 48", "envelope ", 2, "48"),
        ("envelope trl 0", "envelope ", 3, "0"),
        ("envelope seal err:3", "envelope ", 5, "err:3"),
        ("envelope verify err:15", "envelope ", 6, "err:15"),
        ("envelope verify err:7", "envelope ", 6, "err:7"),
        ("envelope verify err:3", "envelope ", 6, "err:3"),
        ("envelope enc_framed err:8", "envelope ", 7, "err:8"),
        ("envelope dec_framed err:15", "envelope ", 8, "err:15"),
        ("envelope dec_framed err:7", "envelope ", 8, "err:7"),
        ("envelope dec_framed err:3", "envelope ", 8, "err:3"),
    ];
    for &(label, prefix, col, expected) in col_checks {
        if !has_col(&corpus, prefix, col, expected) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] == {expected})"
            ));
        }
    }

    let prefix_checks: &[(&str, &str, usize, &str)] = &[
        ("dataid src ok", "dataid ", 3, "ok:"),
        ("dataid sink ok", "dataid ", 4, "ok:"),
        ("dataid tuple ok", "dataid ", 5, "ok:"),
        ("dataid tuple err:source", "dataid ", 5, "err:source:"),
        ("dataid tuple err:sink", "dataid ", 5, "err:sink:"),
        ("stamp_resp ctr ok", "stamp_resp ", 2, "ok:"),
        ("stamp_resp start_inc ok", "stamp_resp ", 3, "ok:"),
        ("stamp_resp inc ok", "stamp_resp ", 4, "ok:"),
        ("stamp_resp row failed", "stamp_resp ", 5, "ok:failed:"),
        ("stamp_resp row final", "stamp_resp ", 5, "ok:final:"),
        ("stamp_resp row advisory", "stamp_resp ", 5, "ok:advisory:"),
        ("stamp_resp ref_code ok", "stamp_resp ", 6, "ok:"),
        ("stamp_resp replay_ref ok", "stamp_resp ", 7, "ok:"),
        ("profile1 origin/reply ok", "profile1 ", 6, "ok:"),
        ("profile1 verify ok", "profile1 ", 7, "ok:"),
        ("envelope seal ok", "envelope ", 5, "ok:"),
        ("envelope verify ok", "envelope ", 6, "ok:"),
        ("envelope enc_framed ok", "envelope ", 7, "ok:"),
        ("envelope dec_framed ok", "envelope ", 8, "ok:"),
    ];
    for &(label, prefix, col, expected_prefix) in prefix_checks {
        if !has_col_prefix(&corpus, prefix, col, expected_prefix) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] starts with {expected_prefix})"
            ));
        }
    }

    let substr_checks: &[(&str, &str, usize, &str)] = &[
        // profile1 echo outcomes (col 6 on origin/reply)
        ("profile1 echo ok", "profile1 ", 6, ":ok"),
        (
            "profile1 echo not_a_response",
            "profile1 ",
            6,
            ":err:not_a_response",
        ),
        (
            "profile1 echo client_mismatch",
            "profile1 ",
            6,
            ":err:client_mismatch",
        ),
        (
            "profile1 echo stamp_mismatch",
            "profile1 ",
            6,
            ":err:stamp_mismatch",
        ),
        (
            "profile1 echo status_mismatch",
            "profile1 ",
            6,
            ":err:status_mismatch",
        ),
        // replay hist step outcomes (col 13)
        ("replay hist ok gap=0", "replay ", 13, "ok:0:0"),
        ("replay hist ok gap=1", "replay ", 13, ":1"),
        ("replay hist below_floor", "replay ", 13, "err:below_floor"),
        (
            "replay hist out_of_window",
            "replay ",
            13,
            "err:out_of_window",
        ),
        ("replay hist duplicate", "replay ", 13, "err:duplicate"),
        ("replay hist late_topic", "replay ", 13, "err:late_topic"),
        // replay admit step outcomes (col 7)
        ("replay admit ok", "replay ", 7, "ok:"),
        (
            "replay admit frame corrupt",
            "replay ",
            7,
            "err:frame:corrupt",
        ),
        (
            "replay admit frame undeclared",
            "replay ",
            7,
            "err:frame:undeclared",
        ),
        (
            "replay admit frame mismatch",
            "replay ",
            7,
            "err:frame:mismatch",
        ),
        ("replay admit other_inc", "replay ", 7, "err:other_inc:"),
        (
            "replay admit replay below_floor",
            "replay ",
            7,
            "err:replay:below_floor",
        ),
        (
            "replay admit replay out_of_window",
            "replay ",
            7,
            "err:replay:out_of_window",
        ),
        (
            "replay admit replay duplicate",
            "replay ",
            7,
            "err:replay:duplicate",
        ),
        (
            "replay admit replay late_topic",
            "replay ",
            7,
            "err:replay:late_topic",
        ),
    ];
    for &(label, prefix, col, needle) in substr_checks {
        if !has_col_substring(&corpus, prefix, col, needle) {
            return Err(format!(
                "DRT corpus coverage gap: no verdict matched '{label}' ({prefix} col[{col}] contains {needle})"
            ));
        }
    }

    verify_comparator_negative_control(&corpus)?;
    Ok(())
}

#[test]
fn drt_parse_seed_accepts_hex_and_decimal() -> Result<(), String> {
    let printed = format!("0x{DEFAULT_SEED:016x}");
    if parse_seed(&printed)? != DEFAULT_SEED {
        return Err(format!("printed seed '{printed}' did not round-trip"));
    }
    let upper = format!("0X{DEFAULT_SEED:016X}");
    if parse_seed(&upper)? != DEFAULT_SEED {
        return Err(format!("uppercase hex seed '{upper}' did not round-trip"));
    }
    if parse_seed(&DEFAULT_SEED.to_string())? != DEFAULT_SEED {
        return Err("decimal DEFAULT_SEED failed to parse".to_owned());
    }
    if parse_seed("0x0")? != 0 || parse_seed("0xffffffffffffffff")? != u64::MAX {
        return Err("boundary hex seeds failed to parse".to_owned());
    }
    for bad in ["", "0x", "0X", "0x10000000000000000", "0xzz", "-1", "abc"] {
        if parse_seed(bad).is_ok() {
            return Err(format!("invalid seed '{bad}' unexpectedly succeeded"));
        }
    }
    Ok(())
}

#[test]
#[ignore = "needs Lean oracle"]
fn drt_live_rust_vs_lean_oracle() -> Result<(), String> {
    let oracle = default_oracle_path();
    let required = std::env::var("UP_WIRE_E2E_DRT_REQUIRE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);

    if !oracle.is_file() {
        if required {
            return Err(format!(
                "UP_WIRE_E2E_DRT_REQUIRE=1 but Lean oracle binary is missing at {}",
                oracle.display()
            ));
        }
        return Err(format!(
            "Lean oracle binary is missing at {} (build up-wire-e2e-drt or set UP_WIRE_E2E_DRT_BIN)",
            oracle.display()
        ));
    }

    let (report, live_neg) = run_full_drt(&oracle, DEFAULT_SEED)?;
    if report.matched != TOTAL_VECTORS
        || !report.divergences.is_empty()
        || live_neg != LIVE_NEGATIVE_CONTROLS
    {
        return Err(format!(
            "unexpected DRT summary: matched={}/{}, divergences={}, live_neg={live_neg}",
            report.matched,
            report.total,
            report.divergences.len()
        ));
    }
    Ok(())
}
