//! Command-line interface for Pimp (`v0.0.4`).

use num_bigint::BigUint;
use pimp_codec::{
    decode_eid, decode_fid, decode_peid, decode_pfid, eid_to_lid, encode_eid, format_bridged_expr,
    format_bridged_func, format_expr, format_func, lid_to_eid, NatToLimb,
};
use pimp_eval::{
    census_eids, census_fids, census_peids, eval_as_nat, eval_eid, eval_lid_symbolic, CensusReport,
    EvalBudget, EvalStatus,
};
use pimp_xd::{run_script_file, RunOptions};
use std::env;
use std::path::Path;
use std::process;

fn usage() -> ! {
    eprintln!(
        "pimp v0.0.4 — canonical functional language (eid-v1 / fid-v1 / peid-v1 / pfid-v1)\n\
         \n\
         Usage:\n\
           pimp decode-eid <N> [context=0]\n\
           pimp decode-fid <N> [context=0]\n\
           pimp decode-peid <N>\n\
           pimp decode-pfid <N>\n\
           pimp eid-to-lid <N> [max_nat=256]\n\
           pimp lid-to-eid <N>\n\
           pimp symbolic-lid <N>\n\
           pimp eval-eid <N> [max_steps=20000]\n\
           pimp census-eid <START> <COUNT> [max_steps=5000]\n\
           pimp census-fid <START> <COUNT> [max_steps=5000]\n\
           pimp census-peid <START> <COUNT> [max_steps=5000]\n\
           pimp run <script.xd> [--ids] [--stats] [--no-limb]"
    );
    process::exit(2);
}

fn parse_big(s: &str) -> BigUint {
    s.parse::<BigUint>().unwrap_or_else(|_| {
        eprintln!("invalid non-negative integer: {s}");
        process::exit(1);
    })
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
    if args.len() < 2 {
        usage();
    }
    let path = &args[1];
    let show_ids = args.iter().any(|a| a == "--ids");
    let show_stats = args.iter().any(|a| a == "--stats");
    let no_limb = args.iter().any(|a| a == "--no-limb");
    let opts = RunOptions {
        budget: EvalBudget::default(),
        enable_limb_opt: !no_limb,
    };
    let report = run_script_file(Path::new(path), opts).unwrap_or_else(|e| {
        eprintln!("runtime error: {e}");
        process::exit(1);
    });
    if show_ids {
        for sym in &report.symbols {
            let pids_str = if sym.pids.is_empty() {
                "-".to_string()
            } else {
                sym.pids
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            };
            println!(
                "{:?} {} (arity={}, assigns={}, outputs={}) => PID=[{}] PFID={} PEID={} FID={} EID={}",
                sym.kind,
                sym.name,
                sym.arity,
                sym.assigns,
                sym.outputs,
                pids_str,
                opt_id(&sym.pfid),
                opt_id(&sym.peid),
                opt_id(&sym.fid),
                opt_id(&sym.eid),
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
                .map(|v| {
                    v.nat_value
                        .as_ref()
                        .map_or_else(|| v.formatted.clone(), ToString::to_string)
                })
                .collect();
            println!("eval[{idx}] = ({})", parts.join(", "));
        }
        if show_stats {
            let s = &out.stats;
            println!(
                "  stats: limb_steps={} limb_nodes={}->{} blind_calls={} (t1={}, tn={}) total_logical_steps={} zero_shortcuts={}",
                s.limb_steps,
                s.limb_input_nodes,
                s.limb_output_nodes,
                s.blind_calls,
                s.blind_t1_calls,
                s.blind_tn_calls,
                s.total_logical_steps,
                s.zero_shortcuts,
            );
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() {
        usage();
    }

    match args[0].as_str() {
        "decode-eid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            let ctx: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
            match decode_eid(&n, ctx) {
                Ok(expr) => {
                    println!("EID({n}) = {}", format_expr(&expr, ctx));
                    println!("nodes = {}", expr.nodes.len());
                }
                Err(e) => {
                    eprintln!("decode error: {e}");
                    process::exit(1);
                }
            }
        }
        "decode-fid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            let ctx: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(0);
            match decode_fid(&n, ctx) {
                Ok(func) => println!("FID({n}):\n{}", format_func(&func, ctx)),
                Err(e) => {
                    eprintln!("decode error: {e}");
                    process::exit(1);
                }
            }
        }
        "decode-peid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            match decode_peid(&n) {
                Ok(be) => {
                    println!("PEID({n}) = {}", format_bridged_expr(&be));
                    println!("pids  = {}", be.pids.len());
                    println!("nodes = {}", be.expr.nodes.len());
                }
                Err(e) => {
                    eprintln!("decode error: {e}");
                    process::exit(1);
                }
            }
        }
        "decode-pfid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            match decode_pfid(&n) {
                Ok(bf) => println!("PFID({n}):\n{}", format_bridged_func(&bf)),
                Err(e) => {
                    eprintln!("decode error: {e}");
                    process::exit(1);
                }
            }
        }
        "eid-to-lid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            let max_nat: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(256);
            match eid_to_lid(&n, 0, &mut NatToLimb::Unfold { max_nat }) {
                Ok(rank) => println!("EID({n}) -> LID({})", rank.to_biguint()),
                Err(e) => {
                    eprintln!("conversion error: {e}");
                    process::exit(1);
                }
            }
        }
        "lid-to-eid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            match lid_to_eid(&n.clone().into(), 0) {
                Ok(eid) => {
                    println!("LID({n}) -> EID({eid})");
                    if let Ok(expr) = decode_eid(&eid, 0) {
                        println!("expr = {}", format_expr(&expr, 0));
                    }
                }
                Err(e) => {
                    eprintln!("conversion error: {e}");
                    process::exit(1);
                }
            }
        }
        "symbolic-lid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            match eval_lid_symbolic(&n, 16_384, 65_536) {
                Some(res) => {
                    println!("LID({n}):");
                    println!("  is_church = {}", res.is_church);
                    println!("  label     = {}", res.label);
                    println!("  exact     = {}", opt_id(&res.value_exact));
                    println!("  mod_7     = {}", res.mod_7);
                    println!("  mod_1000  = {}", res.mod_1000);
                    println!("  work      = {}", res.work);
                }
                None => {
                    eprintln!("symbolic analysis returned None for LID({n})");
                    process::exit(1);
                }
            }
        }
        "eval-eid" => {
            if args.len() < 2 {
                usage();
            }
            let n = parse_big(&args[1]);
            let max_steps: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20_000);
            let budget = EvalBudget {
                max_steps,
                ..EvalBudget::default()
            };
            let expr = decode_eid(&n, 0).unwrap_or_else(|e| {
                eprintln!("decode error: {e}");
                process::exit(1);
            });
            let res = eval_eid(&n, 0, budget).unwrap();
            println!("input  = {}", format_expr(&expr, 0));
            println!("status = {:?} (steps={})", res.status, res.steps);
            if res.status == EvalStatus::NormalForm {
                if let Some(nf_expr) = res.term.to_expr(0) {
                    let nf_eid = encode_eid(&nf_expr, 0).unwrap();
                    println!("normal = {}  [EID={nf_eid}]", format_expr(&nf_expr, 0));
                }
                if let Some(nat) = eval_as_nat(&res.term, budget) {
                    println!("nat    = {nat}");
                }
            }
        }
        "census-eid" | "census-fid" | "census-peid" => {
            if args.len() < 3 {
                usage();
            }
            let start = parse_big(&args[1]);
            let count: u64 = args[2].parse().unwrap_or_else(|_| usage());
            let max_steps: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5_000);
            let budget = EvalBudget {
                max_steps,
                ..EvalBudget::default()
            };
            let rep = match args[0].as_str() {
                "census-eid" => census_eids(&start, count, 0, budget),
                "census-fid" => census_fids(&start, count, 0, budget),
                _ => census_peids(&start, count, budget),
            };
            print_census(&args[0], &rep);
        }
        "run" => cmd_run(&args),
        _ => usage(),
    }
}
