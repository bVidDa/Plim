//! Migrated Blind-TIPL `.xd` example & compiler parity suite (from `Blind@9e8ae90`).
//! Verifies all 4 migrated `examples/*.xd`, large-integer `$run_counter` arithmetic,
//! multi-output global projections, `enable_limb_opt` parity, import sandbox, and nested calls.

use num_bigint::BigUint;
use pimp_eval::{EvalBudget, EvalStatus};
use pimp_xd::{
    load_script_with_imports, parse_script, run_script_file, run_script_with_options, EvalOutput,
    RunOptions, XdSession,
};
use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

fn example_path(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples")
        .join(name)
}

fn nats_of(out: &EvalOutput) -> Vec<BigUint> {
    out.values
        .iter()
        .map(|v| {
            assert_eq!(v.status, EvalStatus::NormalForm);
            v.nat_value.clone().expect("expected exact Nat output")
        })
        .collect()
}

fn vec_big(xs: &[u64]) -> Vec<BigUint> {
    xs.iter().copied().map(BigUint::from).collect()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("pimp_xd_rc1_{tag}_{}_{nanos}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn migrated_blind_examples_exact_results_and_opt_parity() {
    let cases: [(&str, Vec<Vec<u64>>); 4] = [
        ("arithmetic.xd", vec![vec![16], vec![132], vec![8, 3], vec![63]]),
        ("binomial_inverse.xd", vec![vec![5050], vec![100, 0], vec![31, 4]]),
        ("stern_brocot.xd", vec![vec![9, 1, 1], vec![11, 1, 1], vec![11, 5, 5]]),
        (
            "counter_machine.xd",
            vec![
                vec![17, 43, 7, 1],
                vec![10, 50, 7, 0],
                vec![70, 30, 7, 1],
                vec![100, 0, 7, 1],
            ],
        ),
    ];

    for (name, expected) in cases {
        let path = example_path(name);
        let opt_rep = run_script_file(&path, RunOptions { budget: EvalBudget::default(), enable_limb_opt: true })
            .unwrap_or_else(|e| panic!("failed {name} (opt=true): {e}"));
        let raw_rep = run_script_file(&path, RunOptions { budget: EvalBudget::default(), enable_limb_opt: false })
            .unwrap_or_else(|e| panic!("failed {name} (opt=false): {e}"));

        assert_eq!(opt_rep.outputs.len(), expected.len(), "output count mismatch in {name}");
        assert_eq!(raw_rep.outputs.len(), expected.len(), "raw output count mismatch in {name}");
        for (i, exp) in expected.iter().enumerate() {
            let got_opt = nats_of(&opt_rep.outputs[i]);
            let got_raw = nats_of(&raw_rep.outputs[i]);
            assert_eq!(got_opt, vec_big(exp), "{name} eval[{i}] opt mismatch");
            assert_eq!(got_raw, got_opt, "{name} eval[{i}] opt=true vs opt=false mismatch");
            assert!(
                opt_rep.outputs[i].stats.fused_blind_hit && opt_rep.outputs[i].stats.blind_calls == 1,
                "{name} eval[{i}] should fuse into 1 Blind call"
            );
        }
    }
}

#[test]
fn counter_machine_large_acc_and_ticks_boundary_sweep() {
    let base_src = fs::read_to_string(example_path("counter_machine.xd")).expect("read counter_machine.xd");
    let defs_only: String = base_src
        .lines()
        .filter(|l| !l.trim_start().starts_with("eval "))
        .collect::<Vec<_>>()
        .join("\n");
    let mut session = XdSession::default();
    let defs = parse_script(&defs_only).expect("parse counter defs");
    session.exec_script(&defs, RunOptions::default()).expect("load counter defs");

    let big64 = (BigUint::from(1u64) << 64) - BigUint::from(1u64);
    let big80 = BigUint::from(1u64) << 80;
    let accs = [BigUint::from(0u64), big64, big80];

    for ticks in [0u64, 8, 9, 20, 32, 33] {
        for guard in [0u64, 1] {
            for acc in &accs {
                let eval_src = format!("eval $run_counter({acc}, 100, 7, {guard}, {ticks})\n");
                let (_, outs) = session
                    .exec_script(&parse_script(&eval_src).unwrap(), RunOptions::default())
                    .expect("run_counter eval");
                let moved = if guard != 0 { (7 * ticks).min(100) } else { 0 };
                let expected = vec![
                    acc + BigUint::from(moved),
                    BigUint::from(100 - moved),
                    BigUint::from(7u64),
                    BigUint::from(guard),
                ];
                assert_eq!(nats_of(&outs[0]), expected, "acc={acc} guard={guard} ticks={ticks}");
                assert_eq!(outs[0].stats.blind_calls, 1);
            }
        }
    }
}

#[test]
fn expression_globals_projections_nested_and_session_reuse() {
    let src = r#"
program $const42() {
    0=[r]
    42=[c]
    (c||r)
}
program $pair() {
    0=[a, b]
    3=[x]
    5=[y]
    (x||a)
    (y||b)
}
program $pair2(x, y) {
    0=[a, b]
    (x||a)
    (y||b)
}
program $add(x, y) {
    0=[r]
    (x||r)
    (y||r)
}
program $mul(x, y) {
    0=[r]
    [x (y||r, t) (t||y)]
}
program $divmod(n, d) {
    0=[q, rem]
    1=[one, go]
    (n||rem, t)
    [t|go
        (rem, d||u)
        (one||ok, one_bak)
        (one_bak||one)
        (ok|d|trash)
        (u|d|rem, d_add)
        (u||d)
        (d_add||d)
        (go||trash)
        (ok||go, q)
    ]
}
program $step(x) {
    0=[r]
    (x||a)
    (a||b)
    (b||c)
    (c||r)
}

$q0 = $divmod(25, 4).0
$q1 = $divmod(25, 4).1
$p0 = $pair2(12, 30).0
$p1 = $pair2(12, 30).1

function $divmod_ops(n, d) {
    q, r = $divmod(n, d)
    return q, r, $add(q, r)
}

eval 0
eval 1
eval 42
eval $const42()
eval $pair()
eval $pair().0
eval $pair().1
eval $add($const42(), $pair().1)
eval $add($mul(6, 7), $divmod(100, 9).1)
eval $divmod($add($mul(6, 7), 5), 10)
eval $divmod($add($mul(6, 7), 5), 10).1
eval $q0
eval $q1
eval $add($q0, $q1)
eval $divmod($mul($q0, 10), $add($q1, 3))
eval $divmod_ops(25, 4)
eval $p0
eval $add($p0, $p1)
eval $step($step($step($step(5))))
eval $add(20, 22)
eval $add(1, 2)
"#;

    let expected: Vec<Vec<u64>> = vec![
        vec![0],
        vec![1],
        vec![42],
        vec![42],
        vec![3, 5],
        vec![3],
        vec![5],
        vec![47],
        vec![43],
        vec![4, 7],
        vec![7],
        vec![6],
        vec![1],
        vec![7],
        vec![15, 0],
        vec![6, 1, 7],
        vec![12],
        vec![42],
        vec![5],
        vec![42],
        vec![3],
    ];

    let script = parse_script(src).expect("parse migrated parity script");
    let opt_rep = run_script_with_options(&script, RunOptions { budget: EvalBudget::default(), enable_limb_opt: true })
        .expect("run opt=true");
    let raw_rep = run_script_with_options(&script, RunOptions { budget: EvalBudget::default(), enable_limb_opt: false })
        .expect("run opt=false");

    assert_eq!(opt_rep.outputs.len(), expected.len());
    for (i, exp) in expected.iter().enumerate() {
        let got_opt = nats_of(&opt_rep.outputs[i]);
        let got_raw = nats_of(&raw_rep.outputs[i]);
        assert_eq!(got_opt, vec_big(exp), "case[{i}] expected {exp:?}, got {got_opt:?}");
        assert_eq!(got_raw, got_opt, "case[{i}] opt=true vs opt=false mismatch");
    }

    // Explicit multi-output discipline: bare multi-output global without `.idx` is rejected cleanly.
    let bare_multi = "program $pair() { 0=[a, b]\n 3=[x]\n 5=[y]\n (x||a)\n (y||b)\n }\n$p = $pair()\neval 0\n";
    assert!(run_script_with_options(&parse_script(bare_multi).unwrap(), RunOptions::default()).is_err());
}

#[test]
fn import_sandbox_escape_cycle_and_repeated_imports() {
    let dir = fresh_temp_dir("sandbox");

    let escape = dir.join("escape.xd");
    fs::write(&escape, "import \"../secret.xd\"\neval 0\n").unwrap();
    assert!(load_script_with_imports(&escape).is_err(), "parent traversal must be rejected");

    let cyc_a = dir.join("a.xd");
    let cyc_b = dir.join("b.xd");
    fs::write(&cyc_a, "import \"b.xd\"\n").unwrap();
    fs::write(&cyc_b, "import \"a.xd\"\n").unwrap();
    assert!(load_script_with_imports(&cyc_a).is_err(), "cyclic import must be rejected");

    let lib = dir.join("small_lib.xd");
    let main_f = dir.join("main.xd");
    fs::write(&lib, "$v = 9\n").unwrap();
    fs::write(&main_f, "import \"small_lib.xd\"\nimport \"small_lib.xd\"\neval 7\neval $v\n").unwrap();
    let rep = run_script_file(&main_f, RunOptions::default()).expect("diamond/repeated import must succeed");
    assert_eq!(rep.outputs.len(), 2);
    assert_eq!(nats_of(&rep.outputs[0]), vec_big(&[7]));
    assert_eq!(nats_of(&rep.outputs[1]), vec_big(&[9]));

    let _ = fs::remove_dir_all(&dir);
}
