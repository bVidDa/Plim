//! End-to-end integration tests for Pimp-PLIM v0.6.0 CLI & `pimp-rpc-1` additions:
//! `--opt`, `--summary-only`, `non_terminating`, `census-slice` / `peid_slice`, and `0.6.0` version.

#[allow(dead_code)]
#[path = "../src/json.rs"]
mod json;

use json::{parse_json, JsonValue};
use pimp_codec::PidSlice;
use num_bigint::BigUint;
use std::io::Write;
use std::process::{Command, Stdio};

fn pimp_bin() -> &'static str { env!("CARGO_BIN_EXE_pimp") }

fn run_cli(args: &[&str]) -> String {
    let out = Command::new(pimp_bin()).args(args).output().expect("run pimp cli");
    assert!(out.status.success(), "pimp {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("utf8")
}

fn run_rpc_batch(lines: &[String]) -> Vec<JsonValue> {
    let mut child = Command::new(pimp_bin())
        .arg("rpc")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn pimp rpc");
    {
        let stdin = child.stdin.as_mut().expect("stdin pipe");
        for line in lines {
            writeln!(stdin, "{line}").expect("write rpc line");
        }
    }
    let out = child.wait_with_output().expect("wait pimp rpc");
    assert!(out.status.success(), "pimp rpc failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout)
        .expect("utf8")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| parse_json(l).unwrap_or_else(|e| panic!("invalid JSON '{l}': {e}")))
        .collect()
}

#[test]
fn cli_pid_to_lid_opt_and_golf_composition() {
    let p19_def = parse_json(run_cli(&["pid-to-lid", "19", "--json"]).trim()).unwrap();
    let p19_opt = parse_json(run_cli(&["pid-to-lid", "19", "--opt", "--json"]).trim()).unwrap();
    assert_eq!(p19_def.get("nodes").unwrap().as_u64().unwrap(), 17);
    assert_eq!(p19_opt.get("nodes").unwrap().as_u64().unwrap(), 9);
    assert_eq!(p19_def.get("width"), p19_opt.get("width"));

    let p640_def = parse_json(run_cli(&["pid-to-lid", "640", "--json"]).trim()).unwrap();
    let p640_opt = parse_json(run_cli(&["pid-to-lid", "640", "--opt", "--json"]).trim()).unwrap();
    assert_eq!(p640_def.get("nodes").unwrap().as_u64().unwrap(), 45);
    assert_eq!(p640_opt.get("nodes").unwrap().as_u64().unwrap(), 35);

    let p19_golf = parse_json(run_cli(&["pid-to-lid", "19", "--golf", "--json"]).trim()).unwrap();
    let p19_opt_golf = parse_json(
        run_cli(&["pid-to-lid", "19", "--opt", "--golf", "--json"]).trim(),
    )
    .unwrap();
    assert_eq!(p19_opt_golf.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(p19_opt_golf.get("id").and_then(JsonValue::as_str), Some("19"));
    let def_bn = p19_golf.get("before_nodes").unwrap().as_u64().unwrap();
    let bn = p19_opt_golf.get("before_nodes").unwrap().as_u64().unwrap();
    let an = p19_opt_golf.get("after_nodes").unwrap().as_u64().unwrap();
    assert!(bn < def_bn, "expected --opt --golf before_nodes ({bn}) < --golf ({def_bn})");
    assert!(an <= bn);
    assert!(p19_opt_golf.get("before_blc_bits").unwrap().as_u64().unwrap() < p19_golf.get("before_blc_bits").unwrap().as_u64().unwrap());
    assert!(p19_opt_golf.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let pe_opt = parse_json(run_cli(&["peid-to-lid", "1", "--opt", "--json"]).trim()).unwrap();
    assert_eq!(pe_opt.get("kind").and_then(JsonValue::as_str), Some("peid"));
    assert!(pe_opt.get("lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
}

#[test]
fn cli_census_eid_summary_only_and_non_terminating_parity() {
    let full = parse_json(run_cli(&["census-eid", "0", "5000", "--json"]).trim()).unwrap();
    let summ = parse_json(run_cli(&["census-eid", "0", "5000", "--summary-only", "--json"]).trim()).unwrap();

    for key in [
        "kind",
        "start",
        "end",
        "count",
        "normal_forms",
        "cycles",
        "non_terminating",
        "step_limits",
        "node_limits",
        "expand_limits",
        "direct_nat_nf",
        "church_nat_readable",
        "max_steps_seen",
    ] {
        assert_eq!(summ.get(key), full.get(key), "mismatch on census key '{key}'");
    }
    assert!(full.get("non_terminating").and_then(JsonValue::as_str).is_some());
    let cyc = full.get("cycles").unwrap().as_u64().unwrap();
    let nt = full.get("non_terminating").unwrap().as_u64().unwrap();
    assert!(nt <= cyc);

    assert_eq!(summ.get("distinct_nf_eids").and_then(JsonValue::as_str), Some("0"));
    let JsonValue::Array(top) = summ.get("top_classes").unwrap() else { panic!("top_classes") };
    assert!(top.is_empty());

    let txt = run_cli(&["census-eid", "0", "100", "--summary-only"]);
    assert!(txt.contains("non_terminating    ="));
    assert!(txt.contains("distinct_nf_eids   = 0"));
}

#[test]
fn cli_census_slice_pids_forms_and_geometry() {
    let sl = parse_json(run_cli(&["census-slice", "--pids", "1,19", "0", "500", "--json"]).trim()).unwrap();
    let sl_eq = parse_json(run_cli(&["census-slice", "--pids=1,19", "0", "500", "--json"]).trim()).unwrap();
    assert_eq!(sl, sl_eq);

    let expected = PidSlice::new(vec![BigUint::from(1u32), BigUint::from(19u32)]).unwrap();
    assert_eq!(sl.get("kind").and_then(JsonValue::as_str), Some("peid_slice"));
    assert_eq!(sl.get("count").and_then(JsonValue::as_str), Some("500"));
    assert_eq!(sl.get("offset").and_then(JsonValue::as_str), Some(expected.offset().to_string().as_str()));
    assert_eq!(sl.get("shift").unwrap().as_u64().unwrap(), expected.shift());
    assert_eq!(sl.get("stride").and_then(JsonValue::as_str), Some(expected.stride().to_string().as_str()));
    assert_eq!(
        sl.get("first_peid").and_then(JsonValue::as_str),
        Some(expected.peid_of_eid(&BigUint::from(0u32)).to_string().as_str())
    );
    assert!(sl.get("normal_forms").unwrap().as_u64().unwrap() > 0);
    assert!(sl.get("non_terminating").and_then(JsonValue::as_str).is_some());

    let JsonValue::Array(pids) = sl.get("pids").unwrap() else { panic!("pids") };
    assert_eq!(pids.len(), 2);
    assert_eq!(pids[0].as_str(), Some("1"));
    assert_eq!(pids[1].as_str(), Some("19"));

    // Empty PID table slice (--pids "") is allowed: PEID([], E) = 2 * E
    let empty_sl = parse_json(run_cli(&["census-slice", "--pids", "", "0", "50", "--json"]).trim()).unwrap();
    assert_eq!(empty_sl.get("offset").and_then(JsonValue::as_str), Some("0"));
    assert_eq!(empty_sl.get("shift").unwrap().as_u64().unwrap(), 1);
    assert_eq!(empty_sl.get("stride").and_then(JsonValue::as_str), Some("2"));
    assert_eq!(empty_sl.get("first_peid").and_then(JsonValue::as_str), Some("0"));

    let txt = run_cli(&["census-slice", "--pids=1,19", "5", "20"]);
    assert!(txt.contains("slice pids=[1,19]") && txt.contains("non_terminating"));
}

#[test]
fn rpc_v06_version_opt_summary_only_and_peid_slice() {
    let reqs = vec![
        r#"{"id":1,"method":"version"}"#.to_owned(),
        r#"{"id":2,"method":"compile_pid","params":{"pid":"19"}}"#.to_owned(),
        r#"{"id":3,"method":"compile_pid","params":{"pid":"19","opt":true}}"#.to_owned(),
        r#"{"id":4,"method":"compile_pid","params":{"pid":"640","opt":true}}"#.to_owned(),
        r#"{"id":5,"method":"compile_pid","params":{"pid":"19","opt":true,"golf":true}}"#.to_owned(),
        r#"{"id":6,"method":"census","params":{"kind":"eid","start":"0","count":500}}"#.to_owned(),
        r#"{"id":7,"method":"census","params":{"kind":"eid","start":"0","count":500,"summary_only":true}}"#.to_owned(),
        r#"{"id":8,"method":"census","params":{"kind":"peid_slice","pids":["1","19"],"start":"0","count":200,"max_steps":null,"steps":5000}}"#.to_owned(),
        r#"{"id":9,"method":"census","params":{"kind":"peid_slice","pids":[1,19],"start":10,"count":50}}"#.to_owned(),
        r#"{"id":10,"method":"census","params":{"kind":"peid_slice","pids":["0"],"start":0,"count":10}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());
    for r in &resps[..9] {
        assert_eq!(r.get("ok").and_then(JsonValue::as_bool), Some(true), "failed: {r:?}");
    }

    // 1. Version 0.6.0
    let ver = resps[0].get("result").unwrap();
    assert_eq!(ver.get("crate_version").and_then(JsonValue::as_str), Some("0.6.0"));

    // 2-5. compile_pid opt & opt+golf
    assert_eq!(resps[1].get("result").unwrap().get("nodes").unwrap().as_u64().unwrap(), 17);
    assert_eq!(resps[2].get("result").unwrap().get("nodes").unwrap().as_u64().unwrap(), 9);
    assert_eq!(resps[3].get("result").unwrap().get("nodes").unwrap().as_u64().unwrap(), 35);
    assert_eq!(resps[4].get("result").unwrap().get("before_nodes").unwrap().as_u64().unwrap(), 17);
    assert_eq!(resps[4].get("result").unwrap().get("before_blc_bits").unwrap().as_u64().unwrap(), 37);

    // 6-7. census summary_only parity + non_terminating
    let full = resps[5].get("result").unwrap();
    let summ = resps[6].get("result").unwrap();
    for key in ["normal_forms", "cycles", "non_terminating", "step_limits", "direct_nat_nf", "church_nat_readable"] {
        assert_eq!(summ.get(key), full.get(key), "rpc summary mismatch on '{key}'");
    }
    assert_eq!(summ.get("distinct_nf_eids").and_then(JsonValue::as_str), Some("0"));
    let JsonValue::Array(top) = summ.get("top_classes").unwrap() else { panic!("top_classes") };
    assert!(top.is_empty());

    // 8-9. census peid_slice (string & int pids, RC1 null-alias budget)
    let expected = PidSlice::new(vec![BigUint::from(1u32), BigUint::from(19u32)]).unwrap();
    let s8 = resps[7].get("result").unwrap();
    assert_eq!(s8.get("kind").and_then(JsonValue::as_str), Some("peid_slice"));
    assert_eq!(s8.get("offset").and_then(JsonValue::as_str), Some(expected.offset().to_string().as_str()));
    assert_eq!(s8.get("shift").unwrap().as_u64().unwrap(), expected.shift());
    assert_eq!(s8.get("stride").and_then(JsonValue::as_str), Some(expected.stride().to_string().as_str()));
    assert_eq!(s8.get("first_peid").and_then(JsonValue::as_str), Some(expected.offset().to_string().as_str()));
    assert!(s8.get("normal_forms").unwrap().as_u64().unwrap() > 0);

    let s9 = resps[8].get("result").unwrap();
    assert_eq!(
        s9.get("first_peid").and_then(JsonValue::as_str),
        Some(expected.peid_of_eid(&BigUint::from(10u32)).to_string().as_str())
    );

    // 10. Invalid PID table rejected cleanly
    assert_eq!(resps[9].get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(resps[9].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("invalid_params"));

    // 11. --no-prove-open CLI & RPC prove_open=false on open EID 107155 (leaves step_limits=1, non_terminating=0)
    let cli_noprove = parse_json(run_cli(&["census-eid", "107155", "1", "--summary-only", "--no-prove-open", "--json"]).trim()).unwrap();
    assert_eq!(cli_noprove.get("step_limits").and_then(JsonValue::as_str), Some("1"));
    assert_eq!(cli_noprove.get("non_terminating").and_then(JsonValue::as_str), Some("0"));
    let rpc_noprove = run_rpc_batch(&[
        r#"{"id":11,"method":"census","params":{"kind":"eid","start":"107155","count":1,"summary_only":true,"prove_open":false}}"#.to_owned(),
    ]);
    let r11 = rpc_noprove[0].get("result").unwrap();
    assert_eq!(r11.get("step_limits").and_then(JsonValue::as_str), Some("1"));
    assert_eq!(r11.get("non_terminating").and_then(JsonValue::as_str), Some("0"));
}
