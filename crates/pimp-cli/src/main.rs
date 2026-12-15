//! Command-line interface for Pimp (`v0.1.0`).

use num_bigint::BigUint;
use pimp_codec::{decode_eid, decode_fid, encode_eid, format_expr, format_func};
use pimp_eval::{census_eids, census_fids, eval_as_nat, eval_eid, EvalBudget, EvalStatus};
use pimp_xd::{parse_script, run_script};
use std::env;
use std::fs;
use std::process;

fn usage() -> ! {
    eprintln!(
        "pimp v0.1.0 — canonical functional language (eid-v1 / fid-v1)\n\
         \n\
         Usage:\n\
           pimp decode-eid <N> [context=0]\n\
           pimp decode-fid <N> [context=0]\n\
           pimp eval-eid <N> [max_steps=20000]\n\
           pimp census-eid <START> <COUNT> [max_steps=5000]\n\
           pimp census-fid <START> <COUNT> [max_steps=5000]\n\
           pimp run <script.xd> [--ids]"
    );
    process::exit(2);
}

fn parse_big(s: &str) -> BigUint {
    s.parse::<BigUint>().unwrap_or_else(|_| {
        eprintln!("invalid non-negative integer: {s}");
        process::exit(1);
    })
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
                Ok(func) => {
                    println!("FID({n}):\n{}", format_func(&func, ctx));
                }
                Err(e) => {
                    eprintln!("decode error: {e}");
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
        "census-eid" | "census-fid" => {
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
            let rep = if args[0] == "census-eid" {
                census_eids(&start, count, 0, budget)
            } else {
                census_fids(&start, count, 0, budget)
            };
            println!(
                "{} [{} .. {}):\n  normal_forms       = {} / {}\n  direct_nat_nf      = {}\n  church_nat_read    = {}\n  distinct_nf_eids   = {}\n  step_limits        = {}\n  node_limits        = {}\n  expand_limits      = {}\n  max_steps_seen     = {}",
                args[0],
                rep.start,
                &rep.start + BigUint::from(rep.count),
                rep.normal_forms,
                rep.count,
                rep.direct_nat_nf,
                rep.church_nat_readable,
                rep.distinct_nf_eids,
                rep.step_limits,
                rep.node_limits,
                rep.expand_limits,
                rep.max_steps_seen
            );
        }
        "run" => {
            if args.len() < 2 {
                usage();
            }
            let path = &args[1];
            let show_ids = args.iter().any(|a| a == "--ids");
            let src = fs::read_to_string(path).unwrap_or_else(|e| {
                eprintln!("failed to read '{path}': {e}");
                process::exit(1);
            });
            let script = parse_script(&src).unwrap_or_else(|e| {
                eprintln!("parse error: {e}");
                process::exit(1);
            });
            let report = run_script(&script, EvalBudget::default()).unwrap_or_else(|e| {
                eprintln!("runtime error: {e}");
                process::exit(1);
            });
            if show_ids {
                for sym in &report.symbols {
                    println!(
                        "{} (arity={}, assigns={}, outputs={}) => FID={} EID={}",
                        sym.name,
                        sym.arity,
                        sym.assigns,
                        sym.outputs,
                        sym.fid
                            .as_ref()
                            .map_or_else(|| "-".to_string(), |v| v.to_string()),
                        sym.eid
                            .as_ref()
                            .map_or_else(|| "-".to_string(), |v| v.to_string()),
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
                                .map_or_else(|| v.formatted.clone(), |n| n.to_string())
                        })
                        .collect();
                    println!("eval[{idx}] = ({})", parts.join(", "));
                }
            }
        }
        _ => usage(),
    }
}
