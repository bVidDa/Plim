//! Unified formal prover (`pimp prove`) and certified β-compression (`--golf`) CLI commands
//! plus shared JSON serializers for `pimp-rpc-1`. Zero floats.

use crate::json::{to_json_string, JsonValue};
use crate::rpc_format::{compile_pid_to_limb_with, pid_limb_info_json};
use crate::{die, parse_big, usage};
use num_bigint::BigUint;
use pimp_codec::{decode_peid, peid_to_lid_with, NatToLimb, PidCompileOpts};
use pimp_eval::{
    default_pool, golf_peid_with_opts, golf_pid_with_opts, prove_blind_stop, prove_eid, prove_lid,
    GolfConfig, GolfMetric, GolfReport, ProveBackend, ProveReport, ProveVerdict,
};

const DEFAULT_BLIND_HORIZON: u64 = 1_000_000_000;

fn j_obj(pairs: Vec<(&str, JsonValue)>) -> JsonValue { JsonValue::Object(pairs.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()) }
fn j_str(s: impl Into<String>) -> JsonValue { JsonValue::Str(s.into()) }
fn j_opt_str(v: Option<&str>) -> JsonValue { v.map_or(JsonValue::Null, |s| JsonValue::Str(s.to_owned())) }
fn j_opt_big(v: Option<&BigUint>) -> JsonValue { v.map_or(JsonValue::Null, JsonValue::biguint_str) }
fn j_usize(n: usize) -> JsonValue { JsonValue::Num(n.to_string()) }
fn j_u64(n: u64) -> JsonValue { JsonValue::Num(n.to_string()) }

/// Canonical string name for a [`ProveVerdict`].
#[must_use]
pub fn verdict_name(verdict: ProveVerdict) -> &'static str {
    match verdict {
        ProveVerdict::NormalForm => "NormalForm",
        ProveVerdict::NonTerminating => "NonTerminating",
        ProveVerdict::Unknown => "Unknown",
    }
}

/// Canonical string name for a [`ProveBackend`].
#[must_use]
pub fn backend_name(backend: ProveBackend) -> &'static str {
    match backend {
        ProveBackend::LimbProveTree => "limb_prove_tree",
        ProveBackend::BlindPool => "blind_pool",
        ProveBackend::PimpDag => "pimp_dag",
        ProveBackend::DirectNat => "direct_nat",
    }
}

/// Parse a golf compression metric (`"nodes"`, `"blc"`, or `"rank"`/`"lid"`).
pub fn parse_metric(s: &str) -> Result<GolfMetric, String> {
    match s {
        "nodes" => Ok(GolfMetric::Nodes),
        "blc" => Ok(GolfMetric::Blc),
        "rank" | "lid" => Ok(GolfMetric::Lid),
        _ => Err(format!("unknown golf metric '{s}' (expected nodes|blc|rank)")),
    }
}

/// Serialize a [`ProveReport`] into its canonical `pimp-rpc-1` / `--json` representation.
#[must_use]
pub fn prove_report_json(kind: &str, target: &str, rep: &ProveReport) -> JsonValue {
    j_obj(vec![
        ("kind", j_str(kind)),
        ("target", j_str(target)),
        ("verdict", j_str(verdict_name(rep.verdict))),
        ("backend", j_str(backend_name(rep.backend))),
        ("cert_tag", j_opt_str(rep.cert_tag.as_deref())),
        ("lean_cert", j_opt_str(rep.lean_cert.as_deref())),
        ("detail", j_str(&rep.detail)),
        ("normal_form", j_opt_str(rep.normal_form.as_deref())),
    ])
}

/// Serialize a [`GolfReport`] into its canonical `pimp-rpc-1` / `--json` representation.
#[must_use]
pub fn golf_report_json(kind: &str, id: &BigUint, rep: &GolfReport) -> JsonValue {
    j_obj(vec![
        ("kind", j_str(kind)),
        ("id", JsonValue::biguint_str(id)),
        ("before_nodes", j_usize(rep.before_nodes)),
        ("after_nodes", j_usize(rep.after_nodes)),
        ("before_blc_bits", j_usize(rep.before_blc_bits)),
        ("after_blc_bits", j_usize(rep.after_blc_bits)),
        ("compressed_lid", j_opt_big(rep.compressed_lid.as_ref())),
        ("blc", j_str(&rep.blc)),
        ("lam", j_str(&rep.lam)),
        ("steps", j_u64(rep.steps)),
        ("links_lean_cert", j_opt_str(rep.links_lean_cert.as_deref())),
    ])
}

fn print_prove_report(kind: &str, target: &str, rep: &ProveReport) {
    println!("{kind}({target}):");
    println!("  verdict     = {}", verdict_name(rep.verdict));
    println!("  backend     = {}", backend_name(rep.backend));
    println!("  cert_tag    = {}", rep.cert_tag.as_deref().unwrap_or("-"));
    println!("  detail      = {}", rep.detail);
    if let Some(nf) = &rep.normal_form {
        println!("  normal_form = {nf}");
    }
    if let Some(cert) = &rep.lean_cert {
        println!("  lean_cert   = {cert}");
    }
}

fn print_golf_report(label: &str, id: &BigUint, rep: &GolfReport) {
    let lid_str = rep
        .compressed_lid
        .as_ref()
        .map_or_else(|| "-".to_owned(), ToString::to_string);
    println!("{label}({id}) [golf]:");
    println!("  nodes           = {} -> {}", rep.before_nodes, rep.after_nodes);
    println!("  blc_bits        = {} -> {}", rep.before_blc_bits, rep.after_blc_bits);
    println!("  lid             = {lid_str}");
    println!("  blc             = {}", rep.blc);
    println!("  lam             = {}", rep.lam);
    println!("  steps           = {}", rep.steps);
    println!("  links_lean_cert = {}", rep.links_lean_cert.as_deref().unwrap_or("-"));
}

fn parse_csv_bigs(raw: &str) -> Vec<BigUint> {
    if raw.is_empty() {
        return Vec::new();
    }
    raw.split(',').map(|seg| parse_big(seg.trim())).collect()
}

struct GolfFlags<'a> {
    pos: Vec<&'a str>,
    opt: bool,
    golf: bool,
    config: GolfConfig,
    json_out: bool,
}

fn parse_usize_flag(flag: &str, raw: &str) -> usize {
    raw.parse::<usize>().unwrap_or_else(|_| die(&format!("invalid value for {flag}: {raw}")))
}

fn parse_golf_flags(tail: &[String]) -> GolfFlags<'_> {
    let mut pos = Vec::new();
    let mut opt = false;
    let mut golf = false;
    let mut config = GolfConfig { metric: GolfMetric::Nodes, ..GolfConfig::default() };
    let mut json_out = false;
    let mut i = 0;
    while i < tail.len() {
        match tail[i].as_str() {
            "--opt" => opt = true,
            "--golf" => golf = true,
            "--json" => json_out = true,
            "--au" => config.enable_au = true,
            "--metric" => {
                i += 1;
                let val = tail.get(i).unwrap_or_else(|| die("missing value after --metric (expected nodes|blc|rank)"));
                config.metric = parse_metric(val).unwrap_or_else(|e| die(&e));
            }
            "--max-steps" | "--steps" => {
                let flag = tail[i].as_str();
                i += 1;
                let val = tail.get(i).unwrap_or_else(|| die(&format!("missing value after {flag}")));
                config.max_steps = parse_usize_flag(flag, val);
            }
            "--max-nodes" | "--nodes" => {
                let flag = tail[i].as_str();
                i += 1;
                let val = tail.get(i).unwrap_or_else(|| die(&format!("missing value after {flag}")));
                config.max_nodes = parse_usize_flag(flag, val);
            }
            arg if arg.starts_with("--metric=") => {
                config.metric = parse_metric(&arg["--metric=".len()..]).unwrap_or_else(|e| die(&e));
            }
            arg if arg.starts_with("--max-steps=") => {
                config.max_steps = parse_usize_flag("--max-steps", &arg["--max-steps=".len()..]);
            }
            arg if arg.starts_with("--steps=") => {
                config.max_steps = parse_usize_flag("--steps", &arg["--steps=".len()..]);
            }
            arg if arg.starts_with("--max-nodes=") => {
                config.max_nodes = parse_usize_flag("--max-nodes", &arg["--max-nodes=".len()..]);
            }
            arg if arg.starts_with("--nodes=") => {
                config.max_nodes = parse_usize_flag("--nodes", &arg["--nodes=".len()..]);
            }
            arg if arg.starts_with("--") => die(&format!("unknown flag: {arg}")),
            arg => pos.push(arg),
        }
        i += 1;
    }
    GolfFlags { pos, opt, golf, config, json_out }
}

/// CLI handler for `pimp prove eid|lid|pid ...`.
pub fn cmd_prove(args: &[String]) {
    if args.len() < 3 {
        usage();
    }
    let kind = args[1].as_str();
    let mut deep = false;
    let mut json_out = false;
    let mut pos = Vec::new();
    for arg in &args[2..] {
        match arg.as_str() {
            "--deep" => deep = true,
            "--json" => json_out = true,
            other if other.starts_with("--") => die(&format!("unknown flag: {other}")),
            other => pos.push(other),
        }
    }
    let (target, rep) = match kind {
        "eid" => {
            let Some(raw) = pos.first() else { usage() };
            let eid = parse_big(raw);
            let rep = prove_eid(&eid, deep).unwrap_or_else(|e| die(&format!("prove error: {e}")));
            (eid.to_string(), rep)
        }
        "lid" => {
            let Some(raw) = pos.first() else { usage() };
            let lid = parse_big(raw);
            (lid.to_string(), prove_lid(&lid, deep))
        }
        "pid" => {
            if pos.len() < 3 {
                usage();
            }
            let pid = parse_big(pos[0]);
            let init = parse_csv_bigs(pos[1]);
            let stop_var: usize = pos[2]
                .parse()
                .unwrap_or_else(|_| die(&format!("invalid stop_var: {}", pos[2])));
            let horizon = pos
                .get(3)
                .map_or_else(|| BigUint::from(DEFAULT_BLIND_HORIZON), |s| parse_big(s));
            let mut pool = default_pool();
            let rep = prove_blind_stop(&pid, &init, stop_var, &horizon, &mut pool)
                .unwrap_or_else(|e| die(&format!("prove error: {e}")));
            (pid.to_string(), rep)
        }
        _ => usage(),
    };
    if json_out {
        println!("{}", to_json_string(&prove_report_json(kind, &target, &rep)));
    } else {
        print_prove_report(kind, &target, &rep);
    }
}

/// CLI handler for `pimp pid-to-lid <PID> [--opt] [--golf] [--metric nodes|blc|rank] [--max-steps N] [--max-nodes N] [--au] [--json]`.
pub fn cmd_pid_to_lid(args: &[String]) {
    let flags = parse_golf_flags(&args[1..]);
    let Some(raw_pid) = flags.pos.first() else { usage() };
    let pid = parse_big(raw_pid);
    let compile_opts = PidCompileOpts { optimize: flags.opt };
    if !flags.golf {
        let info = compile_pid_to_limb_with(&pid, compile_opts)
            .unwrap_or_else(|e| die(&format!("compile error: {e}")));
        if flags.json_out {
            println!("{}", to_json_string(&pid_limb_info_json(&pid, &info)));
            return;
        }
        println!("PID({pid}):");
        println!("  nodes = {}", info.nodes);
        println!("  width = {}", info.width);
        println!("  blc   = {}", info.blc);
        println!("  lid   = {}", info.lid);
        println!("  lam   = {}", info.lam);
        return;
    }
    let rep = golf_pid_with_opts(&pid, &flags.config, compile_opts)
        .unwrap_or_else(|e| die(&format!("golf error: {e}")))
        .unwrap_or_else(|| die(&format!("golf returned no result for PID({pid})")));
    if flags.json_out {
        println!("{}", to_json_string(&golf_report_json("pid", &pid, &rep)));
    } else {
        print_golf_report("PID", &pid, &rep);
    }
}

/// CLI handler for `pimp peid-to-lid <PEID> [max_nat=256] [--opt] [--golf] [--metric nodes|blc|rank] [--max-steps N] [--max-nodes N] [--au] [--json]`.
pub fn cmd_peid_to_lid(args: &[String]) {
    let flags = parse_golf_flags(&args[1..]);
    let Some(raw_peid) = flags.pos.first() else { usage() };
    let n = parse_big(raw_peid);
    let max_nat: u64 = flags.pos.get(1).and_then(|s| s.parse().ok()).unwrap_or(256);
    let be = decode_peid(&n).unwrap_or_else(|e| die(&format!("decode error: {e}")));
    let compile_opts = PidCompileOpts { optimize: flags.opt };
    if !flags.golf {
        let rank = peid_to_lid_with(&be, &mut NatToLimb::Unfold { max_nat }, compile_opts)
            .unwrap_or_else(|e| die(&format!("conversion error: {e}")));
        let lid = rank.to_biguint();
        if flags.json_out {
            let val = j_obj(vec![
                ("kind", j_str("peid")),
                ("peid", JsonValue::biguint_str(&n)),
                ("lid", JsonValue::biguint_str(&lid)),
            ]);
            println!("{}", to_json_string(&val));
            return;
        }
        println!("PEID({n}) -> LID({lid})");
        return;
    }
    let rep = golf_peid_with_opts(&be, max_nat, &flags.config, compile_opts)
        .unwrap_or_else(|e| die(&format!("golf error: {e}")))
        .unwrap_or_else(|| die(&format!("golf returned no result for PEID({n})")));
    if flags.json_out {
        println!("{}", to_json_string(&golf_report_json("peid", &n, &rep)));
    } else {
        print_golf_report("PEID", &n, &rep);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_metric_variants_and_rejection() {
        assert_eq!(parse_metric("nodes"), Ok(GolfMetric::Nodes));
        assert_eq!(parse_metric("blc"), Ok(GolfMetric::Blc));
        assert_eq!(parse_metric("rank"), Ok(GolfMetric::Lid));
        assert_eq!(parse_metric("lid"), Ok(GolfMetric::Lid));
        assert!(parse_metric("bogus").is_err());
    }

    #[test]
    fn parse_golf_flags_accepts_budgets_opt_and_au() {
        let args: Vec<String> = [
            "19", "--opt", "--golf", "--metric", "rank", "--max-steps", "128", "--nodes=2048", "--au", "--json",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        let f = parse_golf_flags(&args);
        assert_eq!(f.pos, vec!["19"]);
        assert!(f.opt && f.golf && f.json_out && f.config.enable_au);
        assert_eq!(f.config.metric, GolfMetric::Lid);
        assert_eq!((f.config.max_steps, f.config.max_nodes), (128, 2048));
    }

    #[test]
    fn prove_and_golf_json_schemas() {
        let rep = ProveReport {
            verdict: ProveVerdict::NonTerminating,
            backend: ProveBackend::LimbProveTree,
            cert_tag: Some("omega".to_owned()),
            lean_cert: Some("cert".to_owned()),
            detail: "divergent".to_owned(),
            normal_form: None,
        };
        let j = prove_report_json("lid", "441", &rep);
        assert_eq!(j.get("kind").and_then(JsonValue::as_str), Some("lid"));
        assert_eq!(j.get("target").and_then(JsonValue::as_str), Some("441"));
        assert_eq!(j.get("verdict").and_then(JsonValue::as_str), Some("NonTerminating"));
        assert_eq!(j.get("backend").and_then(JsonValue::as_str), Some("limb_prove_tree"));
        assert_eq!(j.get("normal_form"), Some(&JsonValue::Null));

        let g = GolfReport {
            before_nodes: 19,
            after_nodes: 15,
            before_blc_bits: 40,
            after_blc_bits: 32,
            compressed_lid: Some(BigUint::from(123u32)),
            blc: "0010".to_owned(),
            lam: "λx.x".to_owned(),
            steps: 2,
            links_lean_cert: Some("link".to_owned()),
            nodes: Vec::new(),
        };
        let gj = golf_report_json("pid", &BigUint::from(19u32), &g);
        assert_eq!(gj.get("id").and_then(JsonValue::as_str), Some("19"));
        assert_eq!(gj.get("before_nodes").unwrap().as_u64().unwrap(), 19);
        assert_eq!(gj.get("after_nodes").unwrap().as_u64().unwrap(), 15);
        assert_eq!(gj.get("compressed_lid").and_then(JsonValue::as_str), Some("123"));
        assert_eq!(gj.get("links_lean_cert").and_then(JsonValue::as_str), Some("link"));
    }
}
