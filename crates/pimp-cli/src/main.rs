//! Command-line interface for Pimp (`v0.2.0`).

mod cmd_rpc;
mod json;

use json::to_json_string;
use num_bigint::BigUint;
use pimp_codec::{
    decode_eid, decode_fid, decode_peid, decode_pfid, eid_to_lid, encode_eid, format_bridged_expr,
    format_bridged_func, format_expr, format_func, lid_to_eid, peid_to_lid, NatToLimb,
};
use pimp_eval::{
    census_eids, census_fids, census_peids, eval_lid_symbolic, CensusReport, EvalBudget,
    EvalSession, EvalStatus,
};
use pimp_xd::{load_script_with_imports, run_script_file, RunOptions, Script, Stmt, XdSession};
use std::env;
use std::path::Path;
use std::process;

fn usage() -> ! {
    eprintln!(
        "pimp v{} — canonical functional language (eid-v1 / fid-v1 / peid-v1 / pfid-v1)\n\
         \n\
         Usage:\n\
           pimp decode-eid <N> [context=0]\n\
           pimp decode-fid <N> [context=0]\n\
           pimp decode-peid <N>\n\
           pimp decode-pfid <N>\n\
           pimp eid-to-lid <N> [max_nat=256]\n\
           pimp lid-to-eid <N>\n\
           pimp pid-to-lid <PID>\n\
           pimp peid-to-lid <PEID> [max_nat=256]\n\
           pimp fid-to-lid <FID> [max_nat=256]\n\
           pimp compile-pid <script.xd> <$name>\n\
           pimp symbolic-lid <N>\n\
           pimp eval-eid <N> [max_steps=20000] [--json]\n\
           pimp census-eid <START> <COUNT> [max_steps=5000] [--json]\n\
           pimp census-fid <START> <COUNT> [max_steps=5000] [--json]\n\
           pimp census-peid <START> <COUNT> [max_steps=5000] [--json]\n\
           pimp run <script.xd> [--ids] [--stats] [--no-limb] [--json]\n\
           pimp rpc",
        env!("CARGO_PKG_VERSION")
    );
    process::exit(2);
}

fn die(msg: &str) -> ! {
    eprintln!("{msg}");
    process::exit(1);
}

fn parse_big(s: &str) -> BigUint {
    s.parse::<BigUint>()
        .unwrap_or_else(|_| die(&format!("invalid non-negative integer: {s}")))
}

fn opt_id(v: &Option<BigUint>) -> String {
    v.as_ref().map_or_else(|| "-".to_string(), ToString::to_string)
}

fn print_census(label: &str, rep: &CensusReport) {
    println!(
        "{label} [{} .. {}):\n  normal_forms       = {} / {}\n  cycles             = {}\n  direct_nat_nf      = {}\n  church_nat_read    = {}\n  distinct_nf_eids   = {}\n  step_limits        = {}\n  node_limits        = {}\n  expand_limits      = {}\n  max_steps_seen     = {}",
        rep.start,
        &rep.start + BigUint::from(rep.count),
        rep.normal_forms,
        rep.count,
        rep.cycles,
        rep.direct_nat_nf,
        rep.church_nat_readable,
        rep.distinct_nf_eids,
        rep.step_limits,
        rep.node_limits,
        rep.expand_limits,
        rep.max_steps_seen,
    );
    if !rep.top_classes.is_empty() {
        println!("  top_classes:");
        for (i, cls) in rep.top_classes.iter().take(5).enumerate() {
            println!(
                "    #{}: count={} nf_id={} min_id={} fmt={}",
                i + 1,
                cls.count,
                cls.nf_eid,
                cls.min_eid,
                cls.sample_fmt,
            );
        }
    }
}

fn cmd_run(args: &[String]) {
    let show_ids = args[1..].iter().any(|a| a == "--ids");
    let show_stats = args[1..].iter().any(|a| a == "--stats");
    let no_limb = args[1..].iter().any(|a| a == "--no-limb");
    let json_out = args[1..].iter().any(|a| a == "--json");
    let Some(path) = args[1..].iter().find(|a| !a.starts_with("--")) else {
        usage();
    };
    let opts = RunOptions {
        budget: EvalBudget::default(),
        enable_limb_opt: !no_limb,
    };
    let report = run_script_file(Path::new(path), opts)
        .unwrap_or_else(|e| die(&format!("runtime error: {e}")));
    if json_out {
        println!("{}", to_json_string(&cmd_rpc::run_report_json(&report.symbols, &report.outputs)));
        return;
    }
    if show_ids {
        for sym in &report.symbols {
            let pids_str = if sym.pids.is_empty() {
                "-".to_string()
            } else {
                sym.pids.iter().map(ToString::to_string).collect::<Vec<_>>().join(",")
            };
            println!(
                "{:?} {} (arity={}, assigns={}, outputs={}) => PID=[{}] PFID={} PEID={} FID={} EID={}",
                sym.kind, sym.name, sym.arity, sym.assigns, sym.outputs,
                pids_str, opt_id(&sym.pfid), opt_id(&sym.peid), opt_id(&sym.fid), opt_id(&sym.eid),
            );
        }
    }
    for (idx, out) in report.outputs.iter().enumerate() {
        if out.values.len() == 1 {
            let v = &out.values[0];
            if let Some(n) = &v.nat_value {
                println!("eval[{idx}] = {n}  (nf={}, steps={})", v.formatted, v.steps);
            } else {
                println!("eval[{idx}] = {}  (steps={})", v.formatted, v.steps);
            }
        } else {
            let parts: Vec<String> = out
                .values
                .iter()
                .map(|v| v.nat_value.as_ref().map_or_else(|| v.formatted.clone(), ToString::to_string))
                .collect();
            println!("eval[{idx}] = ({})", parts.join(", "));
        }
        if show_stats {
            let s = &out.stats;
            println!(
                "  stats: limb_steps={} limb_nodes={}->{} blind_calls={} (t1={}, tn={}) total_logical_steps={} zero_shortcuts={} fused={}",
                s.limb_steps, s.limb_input_nodes, s.limb_output_nodes, s.blind_calls,
                s.blind_t1_calls, s.blind_tn_calls, s.total_logical_steps, s.zero_shortcuts,
                s.fused_blind_hit,
            );
        }
    }
}

fn cmd_eval_eid(args: &[String]) {
    let json_out = args[1..].iter().any(|a| a == "--json");
    let pos: Vec<&str> = args[1..].iter().filter(|a| *a != "--json").map(String::as_str).collect();
    if pos.is_empty() {
        usage();
    }
    let n = parse_big(pos[0]);
    let max_steps: usize = pos.get(1).and_then(|s| s.parse().ok()).unwrap_or(20_000);
    let budget = EvalBudget { max_steps, ..EvalBudget::default() };
    let mut session = EvalSession::new(budget);
    if json_out {
        match cmd_rpc::eval_eid_json(&mut session, &n, 0, budget) {
            Ok(val) => println!("{}", to_json_string(&val)),
            Err(e) => die(&format!("eval error: {e}")),
        }
        return;
    }
    let res = session.eval_eid_fast(&n, 0, budget).unwrap_or_else(|e| die(&format!("eval error: {e}")));
    println!("eid    = {n}");
    println!("status = {} (steps={})", cmd_rpc::status_name(res.status, res.is_cycle), res.steps);
    if res.status == EvalStatus::NormalForm && !res.is_cycle {
        if let Some(nf_expr) = &res.expr {
            if let Ok(nf_eid) = encode_eid(nf_expr, 0) {
                println!("normal = {}  [EID={nf_eid}]", format_expr(nf_expr, 0));
            }
        }
        let nat = res
            .sym_nat
            .as_ref()
            .and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits))
            .or_else(|| {
                res.expr.as_ref().and_then(|nf| {
                    session
                        .eval_expr_as_sym_nat(nf, 0, budget)
                        .and_then(|sn| sn.to_biguint_bounded(budget.max_pow_bits))
                })
            });
        if let Some(nat) = nat {
            println!("nat    = {nat}");
        }
    }
}

fn cmd_census(args: &[String]) {
    let json_out = args[1..].iter().any(|a| a == "--json");
    let pos: Vec<&str> = args[1..].iter().filter(|a| *a != "--json").map(String::as_str).collect();
    if pos.len() < 2 {
        usage();
    }
    let start = parse_big(pos[0]);
    let count: u64 = pos[1].parse().unwrap_or_else(|_| usage());
    let max_steps: usize = pos.get(2).and_then(|s| s.parse().ok()).unwrap_or(5_000);
    let budget = EvalBudget { max_steps, ..EvalBudget::default() };
    let (kind, rep) = match args[0].as_str() {
        "census-eid" => ("eid", census_eids(&start, count, 0, budget)),
        "census-fid" => ("fid", census_fids(&start, count, 0, budget)),
        _ => ("peid", census_peids(&start, count, budget)),
    };
    if json_out {
        println!("{}", to_json_string(&cmd_rpc::census_report_json(kind, &rep)));
    } else {
        print_census(&args[0], &rep);
    }
}

fn cmd_compile_pid(args: &[String]) {
    if args.len() < 3 {
        usage();
    }
    let path = &args[1];
    let name = &args[2];
    let script = load_script_with_imports(Path::new(path))
        .unwrap_or_else(|e| die(&format!("load error: {e}")));
    let defs = Script {
        stmts: script.stmts.into_iter().filter(|s| !matches!(s, Stmt::Eval { .. })).collect(),
    };
    let mut session = XdSession::default();
    session.exec_script(&defs, RunOptions::default())
        .unwrap_or_else(|e| die(&format!("compile error: {e}")));
    if !session.env.has_symbol(name) {
        die(&format!("symbol '{name}' not found in {path}"));
    }
    match session.compile_function_to_pid(name) {
        Ok(Some(pid)) => println!("{pid}"),
        Ok(None) => die(&format!("symbol '{name}' is not fusible to a canonical Blind PID")),
        Err(e) => die(&format!("compile-pid error: {e}")),
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    match args[0].as_str() {
        "rpc" => cmd_rpc::run_rpc_stdio(),
        "decode-eid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let ctx: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
            let expr = decode_eid(&n, ctx).unwrap_or_else(|e| die(&format!("decode error: {e}")));
            println!("EID({n}) = {}", format_expr(&expr, ctx));
            println!("nodes = {}", expr.nodes.len());
        }
        "decode-fid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let ctx: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
            let func = decode_fid(&n, ctx).unwrap_or_else(|e| die(&format!("decode error: {e}")));
            println!("FID({n}):\n{}", format_func(&func, ctx));
        }
        "decode-peid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let be = decode_peid(&n).unwrap_or_else(|e| die(&format!("decode error: {e}")));
            println!("PEID({n}) = {}", format_bridged_expr(&be));
            println!("pids  = {}", be.pids.len());
            println!("nodes = {}", be.expr.nodes.len());
        }
        "decode-pfid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let bf = decode_pfid(&n).unwrap_or_else(|e| die(&format!("decode error: {e}")));
            println!("PFID({n}):\n{}", format_bridged_func(&bf));
        }
        "eid-to-lid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let max_nat: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
            let rank = eid_to_lid(&n, 0, &mut NatToLimb::Unfold { max_nat })
                .unwrap_or_else(|e| die(&format!("conversion error: {e}")));
            println!("EID({n}) -> LID({})", rank.to_biguint());
        }
        "lid-to-eid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let eid = lid_to_eid(&n.clone().into(), 0)
                .unwrap_or_else(|e| die(&format!("conversion error: {e}")));
            println!("LID({n}) -> EID({eid})");
            if let Ok(expr) = decode_eid(&eid, 0) {
                println!("expr = {}", format_expr(&expr, 0));
            }
        }
        "pid-to-lid" => {
            if args.len() < 2 { usage(); }
            let pid = parse_big(&args[1]);
            let info = cmd_rpc::compile_pid_to_limb(&pid)
                .unwrap_or_else(|e| die(&format!("compile error: {e}")));
            println!("PID({pid}):");
            println!("  nodes = {}", info.nodes);
            println!("  width = {}", info.width);
            println!("  blc   = {}", info.blc);
            println!("  lid   = {}", info.lid);
            println!("  lam   = {}", info.lam);
        }
        "peid-to-lid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let max_nat: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
            let be = decode_peid(&n).unwrap_or_else(|e| die(&format!("decode error: {e}")));
            let rank = peid_to_lid(&be, &mut NatToLimb::Unfold { max_nat })
                .unwrap_or_else(|e| die(&format!("conversion error: {e}")));
            println!("PEID({n}) -> LID({})", rank.to_biguint());
        }
        "fid-to-lid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let max_nat: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
            let lid = cmd_rpc::fid_to_lid_big(&n, max_nat)
                .unwrap_or_else(|e| die(&format!("conversion error: {e}")));
            println!("FID({n}) -> LID({lid})");
        }
        "compile-pid" => cmd_compile_pid(&args),
        "symbolic-lid" => {
            if args.len() < 2 { usage(); }
            let n = parse_big(&args[1]);
            let res = eval_lid_symbolic(&n, 16_384, 65_536)
                .unwrap_or_else(|| die(&format!("symbolic analysis returned None for LID({n})")));
            println!("LID({n}):");
            println!("  is_church = {}", res.is_church);
            println!("  label     = {}", res.label);
            println!("  size_rank = {}", res.size_rank);
            println!("  exact     = {}", opt_id(&res.value_exact));
            println!("  mod_7     = {}", res.mod_7.map_or_else(|| "-".to_string(), |v| v.to_string()));
            println!("  mod_1000  = {}", res.mod_1000.map_or_else(|| "-".to_string(), |v| v.to_string()));
            println!("  work      = {}", res.work);
        }
        "eval-eid" => cmd_eval_eid(&args),
        "census-eid" | "census-fid" | "census-peid" => cmd_census(&args),
        "run" => cmd_run(&args),
        _ => usage(),
    }
}
