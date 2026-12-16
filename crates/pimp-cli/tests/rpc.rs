//! End-to-end integration tests for `pimp-rpc-1` NDJSON stdio server and v0.2.0–v0.4.1 CLI commands.

#[allow(dead_code)]
#[path = "../src/json.rs"]
mod json;

use json::{parse_json, to_json_string, JsonValue};
use num_bigint::BigUint;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn pimp_bin() -> &'static str { env!("CARGO_BIN_EXE_pimp") }

fn example_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join("examples").join(name)
}

fn run_rpc_batch(lines: &[String]) -> Vec<JsonValue> {
    let mut child = Command::new(pimp_bin())
        .arg("rpc")
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped())
        .spawn().expect("spawn pimp rpc");
    {
        let stdin = child.stdin.as_mut().expect("stdin pipe");
        for line in lines { writeln!(stdin, "{line}").expect("write rpc line"); }
    }
    let out = child.wait_with_output().expect("wait pimp rpc");
    assert!(out.status.success(), "pimp rpc failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("utf8")
        .lines().filter(|l| !l.trim().is_empty())
        .map(|l| parse_json(l).unwrap_or_else(|e| panic!("invalid JSON '{l}': {e}")))
        .collect()
}

fn run_cli(args: &[&str]) -> String {
    let out = Command::new(pimp_bin()).args(args).output().expect("run pimp cli");
    assert!(out.status.success(), "pimp {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("utf8")
}

#[test]
fn rpc_ping_version_codec_and_10_pow_50_lossless() {
    let huge_nat = BigUint::from(10u32).pow(50);
    let huge_eid = &huge_nat * 3u32 + 2u32;
    let (huge_nat_s, huge_eid_s) = (huge_nat.to_string(), huge_eid.to_string());
    let reqs = vec![
        r#"{"id":1,"method":"ping"}"#.to_owned(),
        r#"{"id":2,"method":"version"}"#.to_owned(),
        format!(r#"{{"id":3,"method":"codec","params":{{"op":"decode_eid","id":{huge_eid_s}}}}}"#),
        format!(r#"{{"id":4,"method":"codec","params":{{"op":"decode_eid","id":"{huge_eid_s}"}}}}"#),
        r#"{"id":5,"method":"codec","params":{"op":"decode_fid","id":4}}"#.to_owned(),
        r#"{"id":6,"method":"codec","params":{"op":"decode_peid","id":"1"}}"#.to_owned(),
        r#"{"id":7,"method":"codec","params":{"op":"decode_pfid","id":0}}"#.to_owned(),
        r#"{"id":8,"method":"codec","params":{"op":"eid_to_lid","id":3}}"#.to_owned(),
        r#"{"id":9,"method":"codec","params":{"op":"lid_to_eid","id":"0"}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());
    for r in &resps {
        assert_eq!(r.get("ok").and_then(JsonValue::as_bool), Some(true));
        assert_eq!(r.get("protocol").and_then(JsonValue::as_str), Some("pimp-rpc-1"));
    }
    assert_eq!(resps[0].get("result").unwrap().get("pong").and_then(JsonValue::as_bool), Some(true));
    let ver = resps[1].get("result").unwrap();
    assert_eq!(ver.get("crate_version").and_then(JsonValue::as_str), Some(env!("CARGO_PKG_VERSION")));
    assert_eq!(ver.get("protocol").and_then(JsonValue::as_str), Some("pimp-rpc-1"));
    for idx in [2, 3] {
        let r = resps[idx].get("result").unwrap();
        assert_eq!(r.get("id").and_then(JsonValue::as_str), Some(huge_eid_s.as_str()));
        assert_eq!(r.get("formatted").and_then(JsonValue::as_str), Some(huge_nat_s.as_str()));
    }
    assert_eq!(resps[4].get("result").unwrap().get("outputs").unwrap().as_u64().unwrap(), 2);
    assert_eq!(resps[5].get("result").unwrap().get("formatted").and_then(JsonValue::as_str), Some("[P0=PID(1)] P0"));
    assert_eq!(resps[6].get("result").unwrap().get("outputs").unwrap().as_u64().unwrap(), 1);
    assert!(resps[7].get("result").unwrap().get("lid").and_then(JsonValue::as_str).is_some());
    assert_eq!(resps[8].get("result").unwrap().get("eid").and_then(JsonValue::as_str), Some("0"));
}

#[test]
fn rpc_eval_eid_lid_symbolic_and_peid() {
    let huge_nat = BigUint::from(10u32).pow(50);
    let huge_eid = &huge_nat * 3u32 + 2u32;
    let reqs = vec![
        r#"{"id":1,"method":"eval","params":{"eid":"7"}}"#.to_owned(),
        format!(r#"{{"id":2,"method":"eval","params":{{"eid":"{huge_eid}"}}}}"#),
        r#"{"id":3,"method":"eval","params":{"lid":0}}"#.to_owned(),
        r#"{"id":4,"method":"eval","params":{"lid":"441"}}"#.to_owned(),
        r#"{"id":5,"method":"eval","params":{"lid":"49893849","mode":"symbolic"}}"#.to_owned(),
        r#"{"id":6,"method":"eval","params":{"peid":"1"}}"#.to_owned(),
        r#"{"id":7,"method":"eval","params":{"peid":14}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let r0 = resps[0].get("result").unwrap();
    assert_eq!(r0.get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(r0.get("normal_eid").and_then(JsonValue::as_str), Some("0"));
    assert_eq!(r0.get("nat").and_then(JsonValue::as_str), Some("1"));

    let r1 = resps[1].get("result").unwrap();
    assert_eq!(r1.get("nat").and_then(JsonValue::as_str), Some(huge_nat.to_string().as_str()));
    assert_eq!(r1.get("steps").unwrap().as_u64().unwrap(), 0);

    assert_eq!(resps[2].get("result").unwrap().get("normal_lid").and_then(JsonValue::as_str), Some("0"));
    assert_eq!(resps[3].get("result").unwrap().get("is_cycle").and_then(JsonValue::as_bool), Some(true));

    let r4 = resps[4].get("result").unwrap();
    assert_eq!(r4.get("is_church").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(r4.get("label").and_then(JsonValue::as_str), Some("N(2^(2^50331648))"));
    assert_eq!(r4.get("mod_7").unwrap().as_u64().unwrap(), 2);
    assert_eq!(r4.get("mod_1000").unwrap().as_u64().unwrap(), 936);

    assert_eq!(resps[5].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(resps[6].get("result").unwrap().get("nat").and_then(JsonValue::as_str), Some("1"));
}

#[test]
fn rpc_run_inline_loop_and_compile_pid_add_poly() {
    let src = "program $add(x, y) { 0=[r]\n(x||r)\n(y||r)\n}\n\
        program $mul(x, y) { 0=[r]\n[x (y||r, t) (t||y)]\n}\n\
        program $fib(a, b, c) { 0=[a, b, c]\n(a||c)\n(b||a, c)\n(c||b)\n}\n\
        function $twice(f, x) = f(f(x))\n\
        function $poly(x, y) = $add($mul(x, x), y)\n\
        function $fib_loop(n) {\n  a, b, c = loop(0, 1, 0) for (n) {\n    a, b, c = $fib(a, b, c)\n    return a, b, c\n  }\n  return a\n}\n\
        eval $fib_loop(10)\neval $poly(7, 5)\n";
    let src_j = to_json_string(&JsonValue::Str(src.to_owned()));
    let reqs = vec![
        format!(r#"{{"id":1,"method":"run","params":{{"source":{src_j}}}}}"#),
        format!(r#"{{"id":2,"method":"compile_pid","params":{{"source":{src_j},"name":"$add"}}}}"#),
        format!(r#"{{"id":3,"method":"compile_pid","params":{{"source":{src_j},"name":"$poly"}}}}"#),
        format!(r#"{{"id":4,"method":"compile_pid","params":{{"source":{src_j},"name":"$twice"}}}}"#),
        r#"{"id":5,"method":"compile_pid","params":{"peid":"1"}}"#.to_owned(),
        r#"{"id":6,"method":"compile_pid","params":{"pfid":0}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let JsonValue::Array(outs) = resps[0].get("result").unwrap().get("outputs").unwrap() else { panic!("outputs") };
    assert_eq!(outs.len(), 2);
    let JsonValue::Array(v0) = outs[0].get("values").unwrap() else { panic!("values0") };
    let JsonValue::Array(v1) = outs[1].get("values").unwrap() else { panic!("values1") };
    assert_eq!(v0[0].get("nat").and_then(JsonValue::as_str), Some("55"));
    assert_eq!(v1[0].get("nat").and_then(JsonValue::as_str), Some("54"));
    let st1 = outs[1].get("stats").unwrap();
    assert_eq!(st1.get("fused_blind_hit").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(st1.get("blind_calls").unwrap().as_u64().unwrap(), 1);

    let add_pid = resps[1].get("result").unwrap().get("pid").and_then(JsonValue::as_str).unwrap();
    let poly_pid = resps[2].get("result").unwrap().get("pid").and_then(JsonValue::as_str).unwrap();
    assert!(!add_pid.is_empty() && !poly_pid.is_empty() && poly_pid != add_pid);
    assert_eq!(resps[3].get("result").unwrap().get("fusible").and_then(JsonValue::as_bool), Some(false));
    assert!(resps[4].get("result").unwrap().get("lid").and_then(JsonValue::as_str).is_some());
    assert!(resps[5].get("result").unwrap().get("lid").and_then(JsonValue::as_str).is_some());

    let pid_res = run_rpc_batch(&[format!(r#"{{"id":7,"method":"compile_pid","params":{{"pid":"{add_pid}"}}}}"#)]);
    let add_limb = pid_res[0].get("result").unwrap();
    assert_eq!(add_limb.get("nodes").unwrap().as_u64().unwrap(), 19);
    assert_eq!(add_limb.get("width").unwrap().as_u64().unwrap(), 3);
    let blc = add_limb.get("blc").and_then(JsonValue::as_str).unwrap();
    assert!(!blc.is_empty() && blc.bytes().all(|b| b == b'0' || b == b'1'));
    assert!(add_limb.get("lid").and_then(JsonValue::as_str).is_some());
    assert!(add_limb.get("lam").and_then(JsonValue::as_str).is_some_and(|s| s.contains('λ')));
}

#[test]
fn rpc_census_and_error_envelopes() {
    let reqs = vec![
        r#"{"id":1,"method":"census","params":{"kind":"eid","start":"0","count":50}}"#.to_owned(),
        r#"{"id":2,"method":"census","params":{"kind":"fid","start":0,"count":"30"}}"#.to_owned(),
        r#"{"id":3,"method":"census","params":{"kind":"peid","start":0,"count":30}}"#.to_owned(),
        "{not valid json".to_owned(),
        r#"{"id":99,"method":"no_such_method"}"#.to_owned(),
        r#"{"id":"bad","method":"codec","params":{"op":"decode_eid"}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let c0 = resps[0].get("result").unwrap();
    assert_eq!(c0.get("count").and_then(JsonValue::as_str), Some("50"));
    assert!(c0.get("normal_forms").and_then(JsonValue::as_str).is_some());
    let JsonValue::Array(top) = c0.get("top_classes").unwrap() else { panic!("top_classes") };
    assert!(!top.is_empty());
    assert_eq!(resps[1].get("result").unwrap().get("count").and_then(JsonValue::as_str), Some("30"));
    assert_eq!(resps[2].get("result").unwrap().get("count").and_then(JsonValue::as_str), Some("30"));

    assert_eq!(resps[3].get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(resps[3].get("id"), Some(&JsonValue::Null));
    assert_eq!(resps[3].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("parse_error"));
    assert_eq!(resps[4].get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(resps[4].get("id").unwrap().as_u64().unwrap(), 99);
    assert_eq!(resps[4].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("method_not_found"));
    assert_eq!(resps[5].get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(resps[5].get("id").and_then(JsonValue::as_str), Some("bad"));
    assert_eq!(resps[5].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("invalid_params"));
}

#[test]
fn cli_v02_commands_and_json_flags() {
    let ev = parse_json(run_cli(&["eval-eid", "7", "--json"]).trim()).unwrap();
    assert_eq!(ev.get("normal_eid").and_then(JsonValue::as_str), Some("0"));
    assert_eq!(ev.get("nat").and_then(JsonValue::as_str), Some("1"));
    let cen = parse_json(run_cli(&["census-eid", "0", "25", "--json"]).trim()).unwrap();
    assert_eq!(cen.get("count").and_then(JsonValue::as_str), Some("25"));

    let hybrid = example_path("arithmetic_hybrid.xd");
    let hybrid_s = hybrid.to_str().unwrap();
    let run_j = parse_json(run_cli(&["run", hybrid_s, "--json"]).trim()).unwrap();
    let JsonValue::Array(outs) = run_j.get("outputs").unwrap() else { panic!("outputs") };
    assert_eq!(outs[3].get("stats").unwrap().get("fused_blind_hit").and_then(JsonValue::as_bool), Some(true));
    assert!(run_cli(&["run", hybrid_s, "--stats"]).contains("fused=true"));

    let add_pid = run_cli(&["compile-pid", hybrid_s, "$add"]).trim().to_owned();
    let poly_pid = run_cli(&["compile-pid", hybrid_s, "$poly"]).trim().to_owned();
    assert!(add_pid.parse::<BigUint>().is_ok() && poly_pid.parse::<BigUint>().is_ok());

    let p2l = run_cli(&["pid-to-lid", &add_pid]);
    assert!(p2l.contains("nodes = 19") && p2l.contains("width = 3") && p2l.contains("blc   ="));
    assert!(run_cli(&["peid-to-lid", "1"]).contains("-> LID("));
    assert!(run_cli(&["fid-to-lid", "0"]).contains("-> LID("));
}

#[test]
fn rpc_prove_lid_eid_pid_and_compile_pid_golf() {
    let hybrid = example_path("arithmetic_hybrid.xd");
    let add_pid = run_cli(&["compile-pid", hybrid.to_str().unwrap(), "$add"]).trim().to_owned();
    let reqs = vec![
        r#"{"id":1,"method":"prove","params":{"lid":"441"}}"#.to_owned(),
        r#"{"id":2,"method":"prove","params":{"eid":"2"}}"#.to_owned(),
        r#"{"id":3,"method":"prove","params":{"eid":"7"}}"#.to_owned(),
        r#"{"id":4,"method":"prove","params":{"pid":"16669","init":[1,1,0,0],"stop_var":1}}"#.to_owned(),
        format!(r#"{{"id":5,"method":"compile_pid","params":{{"pid":"{add_pid}","golf":true}}}}"#),
        r#"{"id":6,"method":"compile_pid","params":{"peid":"1","golf":true,"metric":"blc"}}"#.to_owned(),
        r#"{"id":7,"method":"prove","params":{}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());
    for r in &resps[..6] {
        assert_eq!(r.get("ok").and_then(JsonValue::as_bool), Some(true));
    }

    let r0 = resps[0].get("result").unwrap();
    assert_eq!(r0.get("kind").and_then(JsonValue::as_str), Some("lid"));
    assert_eq!(r0.get("target").and_then(JsonValue::as_str), Some("441"));
    assert_eq!(r0.get("verdict").and_then(JsonValue::as_str), Some("NonTerminating"));
    assert_eq!(r0.get("backend").and_then(JsonValue::as_str), Some("limb_prove_tree"));
    assert!(r0.get("cert_tag").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
    assert!(r0.get("lean_cert").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let r1 = resps[1].get("result").unwrap();
    assert_eq!(r1.get("verdict").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(r1.get("backend").and_then(JsonValue::as_str), Some("direct_nat"));

    let r2 = resps[2].get("result").unwrap();
    assert_eq!(r2.get("verdict").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(r2.get("backend").and_then(JsonValue::as_str), Some("pimp_dag"));

    let r3 = resps[3].get("result").unwrap();
    assert_eq!(r3.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(r3.get("verdict").and_then(JsonValue::as_str), Some("NonTerminating"));
    assert_eq!(r3.get("backend").and_then(JsonValue::as_str), Some("blind_pool"));
    assert!(r3.get("cert_tag").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
    assert!(r3.get("lean_cert").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let g_add = resps[4].get("result").unwrap();
    assert_eq!(g_add.get("kind").and_then(JsonValue::as_str), Some("pid"));
    let bn = g_add.get("before_nodes").unwrap().as_u64().unwrap();
    let an = g_add.get("after_nodes").unwrap().as_u64().unwrap();
    assert!(bn > 0 && an <= bn);
    assert!(g_add.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
    assert!(g_add.get("blc").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let g_pe = resps[5].get("result").unwrap();
    assert_eq!(g_pe.get("kind").and_then(JsonValue::as_str), Some("peid"));
    let pe_bn = g_pe.get("before_nodes").unwrap().as_u64().unwrap();
    let pe_an = g_pe.get("after_nodes").unwrap().as_u64().unwrap();
    assert!(pe_bn > 0 && pe_an <= pe_bn);
    assert!(g_pe.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    assert_eq!(resps[6].get("ok").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(resps[6].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("invalid_params"));
}

#[test]
fn cli_v03_prove_golf_and_symbolic_lid() {
    let om = parse_json(run_cli(&["prove", "lid", "441", "--json"]).trim()).unwrap();
    assert_eq!(om.get("verdict").and_then(JsonValue::as_str), Some("NonTerminating"));
    assert_eq!(om.get("backend").and_then(JsonValue::as_str), Some("limb_prove_tree"));
    assert!(om.get("lean_cert").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let b = parse_json(run_cli(&["prove", "pid", "16669", "1,1,0,0", "1", "--json"]).trim()).unwrap();
    assert_eq!(b.get("verdict").and_then(JsonValue::as_str), Some("NonTerminating"));
    assert_eq!(b.get("backend").and_then(JsonValue::as_str), Some("blind_pool"));
    assert!(b.get("cert_tag").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
    assert!(b.get("lean_cert").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let g19 = parse_json(run_cli(&["pid-to-lid", "19", "--golf", "--json"]).trim()).unwrap();
    assert_eq!(g19.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(g19.get("id").and_then(JsonValue::as_str), Some("19"));
    let bn = g19.get("before_nodes").unwrap().as_u64().unwrap();
    let an = g19.get("after_nodes").unwrap().as_u64().unwrap();
    assert!(bn > 0 && an <= bn);
    assert!(g19.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let g19_txt = run_cli(&["pid-to-lid", "19", "--golf"]);
    assert!(g19_txt.contains("->") && g19_txt.contains("blc_bits") && g19_txt.contains("links_lean_cert"));

    let sym = run_cli(&["symbolic-lid", "49893849"]);
    assert!(sym.contains("size_rank"));
    assert!(sym.contains("mod_7     = 2"));
    assert!(sym.contains("mod_1000  = 936"));
}

#[test]
fn cli_v04_json_without_golf_and_budget_flags() {
    let p3065 = parse_json(run_cli(&["pid-to-lid", "3065", "--json"]).trim()).unwrap();
    assert_eq!(p3065.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(p3065.get("pid").and_then(JsonValue::as_str), Some("3065"));
    assert_eq!(p3065.get("nodes").unwrap().as_u64().unwrap(), 19);
    assert_eq!(p3065.get("width").unwrap().as_u64().unwrap(), 3);
    let blc = p3065.get("blc").and_then(JsonValue::as_str).unwrap();
    assert!(!blc.is_empty() && blc.bytes().all(|b| b == b'0' || b == b'1'));
    assert!(p3065.get("lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
    assert!(p3065.get("lam").and_then(JsonValue::as_str).is_some_and(|s| s.contains('λ')));

    let pe1 = parse_json(run_cli(&["peid-to-lid", "1", "--json"]).trim()).unwrap();
    assert_eq!(pe1.get("kind").and_then(JsonValue::as_str), Some("peid"));
    assert_eq!(pe1.get("peid").and_then(JsonValue::as_str), Some("1"));
    assert!(pe1.get("lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    let rpc_match = run_rpc_batch(&[
        r#"{"id":1,"method":"compile_pid","params":{"pid":"3065"}}"#.to_owned(),
        r#"{"id":2,"method":"compile_pid","params":{"peid":"1"}}"#.to_owned(),
    ]);
    assert_eq!(rpc_match[0].get("result").unwrap(), &p3065);
    assert_eq!(rpc_match[1].get("result").unwrap(), &pe1);

    let g = parse_json(
        run_cli(&["pid-to-lid", "19", "--golf", "--max-steps", "128", "--max-nodes", "2048", "--au", "--json"]).trim(),
    ).unwrap();
    assert_eq!(g.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(g.get("id").and_then(JsonValue::as_str), Some("19"));
    assert!(g.get("after_nodes").unwrap().as_u64().unwrap() <= g.get("before_nodes").unwrap().as_u64().unwrap());
    assert!(g.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));
}

#[test]
fn rpc_v04_version_eval_lid_aliases_golf_and_internal_error() {
    let reqs = vec![
        r#"{"id":1,"method":"version"}"#.to_owned(),
        r#"{"id":2,"method":"eval","params":{"lid":0}}"#.to_owned(),
        r#"{"id":3,"method":"eval","params":{"lid":"441"}}"#.to_owned(),
        r#"{"id":4,"method":"eval","params":{"lid":0,"steps":500,"nodes":1024}}"#.to_owned(),
        r#"{"id":5,"method":"eval","params":{"lid":"49893849","mode":"symbolic","work":8192}}"#.to_owned(),
        r#"{"id":6,"method":"compile_pid","params":{"pid":"19","golf":true,"metric":"rank","steps":128,"nodes":2048,"enable_au":true}}"#.to_owned(),
        r#"{"id":7,"method":"compile_pid","params":{"pid":"0"}}"#.to_owned(),
        r#"{"id":8,"method":"prove","params":{"pid":"0","init":[0],"stop_var":0}}"#.to_owned(),
        r#"{"id":9,"method":"census","params":{"kind":"eid","start":0,"count":10,"steps":500,"nodes":1024}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());

    let ver = resps[0].get("result").unwrap();
    assert_eq!(ver.get("project").and_then(JsonValue::as_str), Some("Pimp-PLIM"));
    assert_eq!(ver.get("repository").and_then(JsonValue::as_str), Some("Plim"));
    assert_eq!(ver.get("crate_version").and_then(JsonValue::as_str), Some(env!("CARGO_PKG_VERSION")));
    let JsonValue::Array(fmts) = ver.get("formats").unwrap() else { panic!("formats") };
    assert_eq!(fmts.len(), 4);

    let r1 = resps[1].get("result").unwrap();
    assert_eq!(r1.get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(r1.get("is_cycle").and_then(JsonValue::as_bool), Some(false));
    assert_eq!(r1.get("normal_lid").and_then(JsonValue::as_str), Some("0"));
    assert!(r1.get("formatted").and_then(JsonValue::as_str).is_some_and(|s| s.contains('λ')));

    let r2 = resps[2].get("result").unwrap();
    assert_eq!(r2.get("status").and_then(JsonValue::as_str), Some("Cycle"));
    assert_eq!(r2.get("is_cycle").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(r2.get("normal_lid"), Some(&JsonValue::Null));
    assert_eq!(r2.get("formatted"), Some(&JsonValue::Null));

    let r3 = resps[3].get("result").unwrap();
    assert_eq!(r3.get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(r3.get("normal_lid").and_then(JsonValue::as_str), Some("0"));

    let r4 = resps[4].get("result").unwrap();
    assert_eq!(r4.get("is_church").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(r4.get("mod_7").unwrap().as_u64().unwrap(), 2);
    assert_eq!(r4.get("mod_1000").unwrap().as_u64().unwrap(), 936);

    let r5 = resps[5].get("result").unwrap();
    assert_eq!(r5.get("kind").and_then(JsonValue::as_str), Some("pid"));
    assert_eq!(r5.get("id").and_then(JsonValue::as_str), Some("19"));
    assert!(r5.get("compressed_lid").and_then(JsonValue::as_str).is_some_and(|s| !s.is_empty()));

    for idx in [6, 7] {
        assert_eq!(resps[idx].get("ok").and_then(JsonValue::as_bool), Some(false));
        assert_eq!(resps[idx].get("error").unwrap().get("code").and_then(JsonValue::as_str), Some("internal_error"));
    }
    assert_eq!(resps[8].get("ok").and_then(JsonValue::as_bool), Some(true));
    assert_eq!(resps[8].get("result").unwrap().get("count").and_then(JsonValue::as_str), Some("10"));
}

#[test]
fn rpc_rc1_null_alias_budget_rule_contract() {
    // Frozen `limb-rpc-1` <-> `pimp-rpc-1` null-alias rule:
    // - `{"max_steps": null, "steps": 0}` falls through to alias `steps = 0` -> StepLimit on LID 441 (Ω).
    // - `{"max_steps": null}` (without alias) uses the default budget -> Cycle on LID 441 (Ω).
    // - `{"max_steps": null, "steps": 500}` falls through to alias `500` -> Cycle on LID 441 (Ω).
    let reqs = vec![
        r#"{"id":1,"method":"eval","params":{"lid":"441","max_steps":null,"steps":0}}"#.to_owned(),
        r#"{"id":2,"method":"eval","params":{"lid":"441","max_steps":null}}"#.to_owned(),
        r#"{"id":3,"method":"eval","params":{"lid":"441","max_steps":null,"steps":500}}"#.to_owned(),
        r#"{"id":4,"method":"eval","params":{"eid":"1","max_steps":null,"steps":500}}"#.to_owned(),
        r#"{"id":5,"method":"eval","params":{"eid":"1","max_steps":null}}"#.to_owned(),
        r#"{"id":6,"method":"compile_pid","params":{"pid":"19","golf":true,"max_steps":null,"steps":128,"max_nodes":null}}"#.to_owned(),
    ];
    let resps = run_rpc_batch(&reqs);
    assert_eq!(resps.len(), reqs.len());
    for r in &resps {
        assert_eq!(r.get("ok").and_then(JsonValue::as_bool), Some(true));
    }
    assert_eq!(resps[0].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("StepLimit"));
    assert_eq!(resps[1].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("Cycle"));
    assert_eq!(resps[2].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("Cycle"));
    assert_eq!(resps[3].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(resps[4].get("result").unwrap().get("status").and_then(JsonValue::as_str), Some("NormalForm"));
    assert_eq!(resps[5].get("result").unwrap().get("id").and_then(JsonValue::as_str), Some("19"));
}
