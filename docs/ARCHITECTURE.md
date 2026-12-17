# Architecture Reference (`Pimp-PLIM v0.6.0`)

**Pimp-PLIM** (repository [`Plim`](https://github.com/bVidDa/Plim)) is organized as a strict 4-crate Rust workspace (`62` `.rs` files, all `< 500` LOC, max `486` LOC, `0` floats across `64` Rust/Python files) paired with an independent Python oracle (`python/pimp/oracle.py`) and a `13`-module Lean `4.37.0` proof suite (`lean/Pimp/`, `124` audited theorems).

---

## 1. Crate DAG & External Dependencies

```text
  pimp-codec  (wasm32-clean)
       │
       ▼
  pimp-eval   (wasm32-clean; rayon native-only)
       │
       ▼
  pimp-xd     (wasm32-clean core; file import native-only)
       │
       ▼
  pimp-cli    (native `pimp` binary; zero external JSON/RPC crates)
```

| Crate | Workspace Deps | External Blind / Limb Crates | Other Crates | `wasm32` |
|---|---|---|---|---|
| `pimp-codec` | — | `blind-bigint`, `blind-codec`, `limb-codec` | `num-bigint`, `num-integer`, `num-traits` | Clean |
| `pimp-eval` | `pimp-codec` | `blind-bigint`, `blind-codec`, `blind-ir`, `blind-core`; `limb-codec`, `limb-eval`, `limb-prove`, `limb-index` | `num-bigint`, `num-integer`, `num-traits`, `rustc-hash`; `rayon` (`cfg(not(target_arch = "wasm32"))`) | Clean |
| `pimp-xd` | `pimp-codec`, `pimp-eval` | `blind-bigint`, `blind-codec`, `blind-ir`, `blind-core` | `num-bigint` | Clean core |
| `pimp-cli` | `pimp-codec`, `pimp-eval`, `pimp-xd` | `limb-codec` | `num-bigint` | Native CLI |

### Module Responsibilities
- **`crates/pimp-codec`**: Exact `BigUint` Elias-gamma (`GAMMA = 8`), `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs (frozen since `v0.1.0`), zero-alloc `u64` EID codec (`eid_u64.rs`), `O(1)` FID/PEID header peeks (`fid.rs`, `peid.rs`), fixed-PID affine slice (`slice.rs`), canonical $\lambda$/JS formatters, lossless `EID <-> LID` interop, and pure-$\beta$ `PID/PEID/FID/PFID -> LID` compilers (`pid_compile.rs`, `bridged_compile.rs`, and `--opt` compression in `pid_compile_opt.rs`).
- **`crates/pimp-eval`**: Pure-$\beta$ + native Church `Nat` evaluator, `FastDag` (`dag.rs`, `dag_fold.rs`) with `SymNat::Tetrate` & DAG-memoized Euler totient modulo (`sym_nat.rs`, `sym_nat_mod.rs`), push-sieve/streaming/64k-seed census (`affine.rs`, `affine_stream.rs`, `census.rs`, `census_fast.rs`), reusable `EvalSession` + `0`-open prover escalation (`session.rs`, `session_prove.rs`), `Y`-safe `Limb` bridge (`limb_bridge.rs`), persistent-`Pool` Blind bridge (`blind_bridge.rs`), acyclic `FastBlindPlan` (`blind_fuse.rs`), compacted & nested/`if` loop fusion (`loop_fuse.rs`, `loop_compact.rs`, `loop_nested.rs`), native pure-$\beta$ compiled-PID evaluator (`church_blind/`), and unified prover & `--golf` compressor (`prove_bridge.rs`).
- **`crates/pimp-xd`**: Strict JS-like `.xd` lexer/parser, Blind TIPL `program` block compiler, unified `loop` lowering (`loop_compile.rs`) with auto-canonical register permutation, transitive `PID`-table merging, sandboxed relative `import` loader (native), and stateful 3-tier `XdSession` runtime (`runtime.rs`, `runtime_helpers.rs`).
- **`crates/pimp-cli`**: CLI subcommands (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid [--opt] [--golf]`, `peid-to-lid [--opt] [--golf]`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `prove`, `eval-eid`, `census-eid [--summary-only]`, `census-fid`, `census-peid`, `census-slice --pids ...`, `run`, `rpc`) and zero-dependency RFC-8259 JSON/NDJSON engine (`json.rs`, `MAX_JSON_DEPTH = 64`, `rpc_format.rs`, `cmd_rpc.rs` implementing `pimp-rpc-1`).

---

## 2. Three-Tier Execution & Fusion Pipeline (`XdSession`)

`XdSession` owns one warm `EvalSession` (`Limb::Engine` + `DagEngine` + lazy warm `TreeProver`), one persistent `Blind::Pool`, cached `RegionIr`s (`ir_by_pid`), and pre-compiled `FastBlindPlan`s for fusible `$function`s. Every evaluation dispatches deterministically through three tiers:

```text
  .xd source ──▶ parse + compile ──▶ XdSession (EvalSession + Pool + ir_by_pid + FastBlindPlan cache)
                                            │
        ┌───────────────────────────────────┴───────────────────────────────────┐
        ▼                                   ▼                                   ▼
  Tier 0A: Pure Pimp                  Tier 0B: Direct FastBlindPlan       Tier 1 & Tier 2: Bridged
  (pids.is_empty())                   (saturated $prog/$fn/fused loop)    (higher-order / composed / Y)
        │                                   │                                   │
        ▼                                   ▼                                   ▼
  EvalSession::eval_expr_fast         eval_fast_plan on persistent Pool   Stage 1: Limb Partial Eval
  - Direct eval_lid (limb-arith)      - Zero lambda closures              - Abstract Curry Y at Var(p)
  - 94-rule affine.rs (census)        - <= 1 Blind::Pool call             - Abstract Nat(c) at p + has_y
  - DagEngine (SymNat / Repeat /      - T=1, T=n, stop_var, or            - Erase combinators via Limb
    8,192-node to_expr cap)             StepSpec::Unbounded               - Restore Nat(c) & Curry Y
  - Cycle vs prove_expr_if_open       - Exact res.steps.to_biguint()            │
                                                                                ▼
                                                                          Tier 1: try_fuse_expr_to_plan
                                                                          - Acyclic fusion (blind_fuse)
                                                                          - Multi-call loops (loop_fuse)
                                                                          - Intern RegionIr -> 1 Pool call
                                                                                │ (if non-fusible)
                                                                                ▼
                                                                          Tier 2: BorrowedBlindRuntime
                                                                          - Rules A, B1/B2, B3, B4, C
                                                                          - O(1) zero-state shortcut
```

### Tier 0A — `EvalSession`
- **Direct `eval_lid`:** Normalizes `LID`s directly on `Limb::Engine` (`limb-arith` affine shortcuts) with zero `LID <-> EID` roundtrip.
- **Push-sieve & streaming census (`affine.rs`, `affine_stream.rs`, `census_fast.rs`):** Auto-derived exception-free 1-step structural rules, `16,384`-slot pure-addition push-sieve, streaming `u64` compositional fast path, lazy `65,536`-entry 16-byte `SeedEntry` table, `FxHashMap` `u64` class tracking (`encode_eid_u64`), `O(1)`-RAM `census_eids_summary`, `O(1)` `peek_fid_u64`/`peek_peid_eid_u64`, fixed-PID `census_peid_slice`, and `0`-open prover escalation (`session_prove.rs` -> `1M` EIDs with `0` open in `380 ms` full / `195 ms` summary).
- **`FastDag` (`dag.rs`, `dag_fold.rs`, `sym_nat.rs`, `sym_nat_mod.rs`):** Hash-consed iterative DAG evaluator using `FxHashMap` and flat `Vec<CacheEntry>` caches, exact `SymNat` (`Small`/`Big`/`Expr`/`Tetrate`) with DAG-memoized non-coprime Euler totient modulo, `DagNode::DropLam`, `O(1)` Church tetration, Kleene `pred`, `sub(A, B)`, CPS pair-shift folding, cycle detection (`EvalStatus::Cycle`), `ExpandLimit` symbolic escalation, and `self.max_work.min(8_192)` `to_expr` cap.

### Tier 0B / Tier 1 — `FastBlindPlan`, `loop_compact` & `loop_nested`
- **Acyclic fusion (`blind_fuse.rs`):** Inlines first-order multi-call Blind pipelines into a single `RegionIr` and applies backward liveness (`live_rows`), single-use move coalescing (`coalesce_moves`), and flat L0 cone dead-op pruning (`blind_ir::prune_cone_dead_ops`).
- **Compacted & nested/`if` loop fusion (`loop_fuse.rs`, `loop_compact.rs`, `loop_nested.rs`):** Lowers first-order `for`, `for..while`, unbounded `while`, nested loops (depth `<= 4`), and 1-tick `if` conditionals into a single step `RegionIr` via the 4-phase invariant-preserving scratch-draining epilogue followed by 5 width-reduction passes + `Blind v3.1.0` post-compaction (`$fib_add_loop` `7 -> 3` regs, `$gcd` `17 -> 9` regs). Surgical Tier-0B dispatch (`runtime_helpers.rs`) accelerates loop calls with Blind arguments while preserving Tier-1 single-call straight-line fusion.
- **Lazy `PID` encoding & native `church_blind`:** Fused `RegionIr`s execute immediately in `Blind::Pool` with zero encoding overhead; canonical `PID` synthesis (`compile_plan_to_pid`) runs only on explicit request (`pimp compile-pid` / RPC `compile_pid`). Pure-$\beta$ compiled Blind `PID`s can also be recognized and accelerated directly via `pimp_eval::church_blind` against `&mut Pool`.

### Tier 2 — `Limb` `Y`-Safe Partial Evaluation & `BorrowedBlindRuntime`
- **Stage 1 (`limb_bridge.rs`):** `prepare_for_limb` abstracts canonical 11-node Curry `Y` subtrees at `Var(context)` and `Nat(c)` leaves at `context + has_y` (keeping opaque `PID`s at `0..context`), runs `Limb::Engine::normalize_tree` / `normalize_dag_tree` (unfolding DAG results via `limb_codec::dag_to_nodes`), and `restore_from_limb` restores `Nat` and `Y` losslessly.
- **Stage 2 (`BorrowedBlindRuntime`):** Evaluates remaining bridged terms against the persistent `Blind::Pool` under Rules **A** (`T = 1` CPS), **B1/B2** (`T = n` and composed stepper fusion), **B3** (bounded guarded `for..while` with exact `res.steps.to_biguint()`), **B4** (unbounded `while` via `first_zero_until` + certified `NonTerminating`), **C** (pure-$\beta$ + $O(1)$ `nat_const_lam_sound`), and $O(1)$ zero-state conservation.

---

## 3. `Limb-TILC` & `Blind-TIPL` Engine Integrations

| Upstream Engine | Integrated Primitives | Used By |
|---|---|---|
| **Limb-TILC** (`v1.1.0`) | `limb_prove::tree::TreeProver` (lazily warm inside `EvalSession`, `BlcVerify.lean` STLC/EvenBlock/LambdaI/CTL/Relay/peel, `EagerSmartDemand`) | `EvalSession::prove_expr_if_open`, `prove_bridge::prove_{eid,lid}`, `pimp prove`, RPC `prove` |
| **Limb-TILC** | `limb_codec::{encode, format_blc, dag_to_nodes}` | Single-pass `PID/FID -> LID` compiler (`pimp-codec`), Stage 1 DAG unfolding (`limb_bridge.rs`) |
| **Limb-TILC** | `limb_prove::golf_tree` + `GolfResult::link_steps()` + `Links.lean` | Pure-$\beta$ `--golf` compression on `pid-to-lid`, `peid-to-lid`, RPC `compile_pid` |
| **Limb-TILC** | `limb_eval::Engine` (`normalize`, `normalize_tree`, `symbolic_tree`, `limb-arith` affine shortcuts) | `EvalSession::eval_lid`, `symbolic-lid`, Stage 1 partial eval |
| **Blind-TIPL** (`v3.1.0`) | `blind_core::Pool::evaluate` (`PhaseAtlas`, `RegionSummary`, `L1H1-D0`, cycle/recurrence acceleration) | `eval_fast_plan`, `BorrowedBlindRuntime` Rules A / B1 / B2 / B3 |
| **Blind-TIPL** | `blind_core::Pool::first_zero_until` (`StopResult::{Found, Never, UpTo}`) | Rule B4, `StepSpec::Unbounded`, `prove_bridge::prove_blind_stop` |
| **Blind-TIPL** | `Pool::prove_never` / Lean 4 region theorem export (`21` `ProofAxiom` variants) | `pimp prove pid`, RPC `prove(pid)` |
| **Blind-TIPL** | `blind_ir::{lower_tree, prune_cone_dead_ops, RegionIr}`, `blind_codec` | `.xd` `program` compiler, `blind_fuse.rs`, `loop_fuse.rs`, `compile-pid` |

---

## 4. Ecosystem Responsibility Boundaries

| Concern | `Blind-TIPL` (`v3.1.0`) | `Limb-TILC` (`v1.1.0`) | `Pimp-PLIM` (`v0.6.0`) |
|---|---|---|---|
| **Repository** | `github.com/bVidDa/Blind` | `github.com/bVidDa/Limb` | `github.com/bVidDa/Plim` |
| **Canonical IDs** | `PID` (TIPL counter machines) | `LID` (pure-$\beta$ BLC $\lambda$-terms) | `EID`, `FID`, `PEID`, `PFID` (frozen `v0.1.0`) |
| **Core Model** | Register counter machines (`RegionIr`, L0/D0/`CALL`) | Pure-$\beta$ untyped $\lambda$-calculus (no $\eta$) | Pure-$\beta$ $\lambda$ + native Church `Nat` + bridged `PID` tables |
| **Acceleration** | `PhaseAtlas`, La Gran Tabla, ITS, GF(2)/MCM | `limb-arith` affine shortcuts, symbolic towers, `--golf` | Push-sieve/64k-seed census, `FastDag`/`Tetrate`, compacted & nested/`if` `FastBlindPlan`, `church_blind` |
| **Formal Prover** | `first_zero_until` + `21` `ProofAxiom`s + Lean 4 region export | `TreeProver` (`BlcVerify.lean` STLC/CTL/Relay/LambdaI) + `Links.lean` | Unified `pimp prove` / `0`-open `session_prove` + `13` Lean `4.37.0` modules (`124` theorems) |
| **Wire / RPC** | MCP / WASM / CLI | `limb-rpc-1` | `pimp-rpc-1` (`8` methods, harmonized with `limb-rpc-1`) |
| **Cross-Engine Role** | Counter-machine engine | Functional engine (plus opt-in `limb-blind`) | Unified `.xd` language, dual-engine compiler & `PID <-> LID` bridge |
