# Architecture Reference (`Pimp-PLIM v0.5.0-rc2`)

**Pimp-PLIM** (`pimp-plim`, repository [`Plim`](https://github.com/bVidDa/Plim)) is organized as a strict 4-crate Rust workspace (`39` `.rs` files, all `< 500` LOC, max `489` LOC, `0` floats across `41` Rust/Python files) paired with an independent Python oracle (`python/pimp/oracle.py`) and a `9`-module Lean `4.37.0` proof suite (`lean/Pimp/`).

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
| `pimp-eval` | `pimp-codec` | `blind-bigint`, `blind-codec`, `blind-ir`, `blind-core`; `limb-codec`, `limb-eval`, `limb-prove`, `limb-index` | `num-bigint`, `num-integer`, `num-traits`; `rayon` (`cfg(not(target_arch = "wasm32"))`) | Clean |
| `pimp-xd` | `pimp-codec`, `pimp-eval` | `blind-bigint`, `blind-codec`, `blind-ir`, `blind-core` | `num-bigint` | Clean core |
| `pimp-cli` | `pimp-codec`, `pimp-eval`, `pimp-xd` | `limb-codec` | `num-bigint` | Native CLI |

### Module Responsibilities
- **`crates/pimp-codec`**: Exact `BigUint` Elias-gamma (`GAMMA = 8`), `eid-v1`, `fid-v1`, `peid-v1`, `pfid-v1` codecs (frozen since `v0.1.0`), canonical $\lambda$/JS formatters, lossless `EID <-> LID` conversion, and single-pass canonical `PID / PEID / FID / PFID -> LID` pure-$\beta$ Church CPS compiler (`limb_codec::{encode, format_blc}`).
- **`crates/pimp-eval`**: Pure-$\beta$ + native Church `Nat` evaluator, `94`-rule `affine.rs` progression table, `SymNat` + hash-consed `DagEngine` (`dag.rs`), reusable `EvalSession`, `Y`-safe `Limb` bridge (`limb_bridge.rs`), persistent-`Pool` Blind bridge (`blind_bridge.rs`), acyclic `FastBlindPlan` fusion (`blind_fuse.rs`), multi-call `loop` fusion (`loop_fuse.rs`), unified prover & `--golf` compressor (`prove_bridge.rs`), and parallel census engine (`ChunkAcc`).
- **`crates/pimp-xd`**: Strict JS-like `.xd` lexer/parser, Blind TIPL `program` block compiler, unified `loop` lowering (`loop_compile`) with auto-canonical register permutation, transitive `PID`-table merging, sandboxed relative `import` loader (native), and stateful 3-tier `XdSession` runtime.
- **`crates/pimp-cli`**: CLI subcommands (`decode-*`, `eid-to-lid`, `lid-to-eid`, `pid-to-lid`, `peid-to-lid`, `fid-to-lid`, `compile-pid`, `symbolic-lid`, `prove`, `eval-eid`, `census-*`, `run`, `rpc`) and a zero-dependency RFC-8259 JSON/NDJSON engine (`json.rs`, `MAX_JSON_DEPTH = 64`, `cmd_rpc.rs` implementing `pimp-rpc-1`).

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
- **`affine.rs` (`census-eid`):** `94` pure-$\beta$ (zero-$\eta$) affine progression rules (`86` `OnceLock` mod-216 bucketed table rules + `8` inline `Nat` / `λ^{1..=7}. Nat` lanes + `28` `λ^{1..=7}. Var` leaves) with zero-allocation `u64` `ChunkAcc` (`70.27 %` hit rate on `0..100,000`; `1M` EIDs in `2.06 s`).
- **`DagEngine` (`dag.rs`):** Hash-consed iterative DAG evaluator with 3-tier exact `SymNat` (`Small`/`Big`/`Expr` above `8,192` bits), `Repeat(k, f)` fusion, $O(1)$ `nat_const_lam_sound`, cycle detection (`EvalStatus::Cycle`), and a `self.max_work.min(8_192)` cap on `to_expr` materialization.

### Tier 0B / Tier 1 — `FastBlindPlan` & `loop_fuse` 4-Phase Epilogue
- **Acyclic fusion (`blind_fuse.rs`):** Inlines first-order multi-call Blind pipelines into a single `RegionIr` and applies a 3-pass TIPL optimizer: (1) backward liveness (`live_rows`), (2) single-use move coalescing (`coalesce_moves`), and (3) flat L0 cone dead-op pruning (`blind_ir::prune_cone_dead_ops`).
- **Multi-call loop fusion (`loop_fuse.rs`):** Lowers first-order `for`, `for..while`, and unbounded `while` loops (including multi-call bodies like `$fib_add_loop` and CPS tuple destructuring like Euclidean `$gcd` via `$divmod`) into a single step `RegionIr` using a **4-phase invariant-preserving scratch-draining epilogue**:
  1. **Phase 1 — Save next state:** Copy next-iteration state registers into temporary registers.
  2. **Phase 2 — Drain scratch:** Emit deterministic drain rows `(r)` for all body scratch registers not in `keep` (*never* pruned by single-pass `live_rows` — see [DEAD_ENDS.md](DEAD_ENDS.md)).
  3. **Phase 3 — Restore state:** Move temps into canonical state registers.
  4. **Phase 4 — Restore invariants:** Copy backed-up outer `Param` / constant registers back for tick $t + 1$.
- **Lazy `PID` encoding:** Fused `RegionIr`s execute immediately in `Blind::Pool` with zero encoding overhead; canonical `PID` synthesis (`compile_plan_to_pid`) runs only on explicit request (`pimp compile-pid` / RPC `compile_pid`).

### Tier 2 — `Limb` `Y`-Safe Partial Evaluation & `BorrowedBlindRuntime`
- **Stage 1 (`limb_bridge.rs`):** `prepare_for_limb` abstracts canonical 11-node Curry `Y` subtrees at `Var(context)` and `Nat(c)` leaves at `context + has_y` (keeping opaque `PID`s at `0..context`), runs `Limb::Engine::normalize_tree` / `normalize_dag_tree` (unfolding DAG results via `limb_codec::dag_to_nodes`), and `restore_from_limb` restores `Nat` and `Y` losslessly.
- **Stage 2 (`BorrowedBlindRuntime`):** Evaluates remaining bridged terms against the persistent `Blind::Pool` under Rules **A** (`T = 1` CPS), **B1/B2** (`T = n` and composed stepper fusion), **B3** (bounded guarded `for..while` with exact `res.steps.to_biguint()`), **B4** (unbounded `while` via `first_zero_until` + certified `NonTerminating`), **C** (pure-$\beta$ + $O(1)$ `nat_const_lam_sound`), and $O(1)$ zero-state conservation.

---

## 3. `Limb-TILC` & `Blind-TIPL` Engine Integrations

| Upstream Engine | Integrated Primitives | Used By |
|---|---|---|
| **Limb-TILC** (`v0.9.0` API / `v1.0.0`) | `limb_prove::tree::TreeProver` (lazily warm inside `EvalSession`, `BlcVerify.lean` `14` tags, `BIx`, `BT2`, `EagerSmartDemand`) | `EvalSession::prove_expr_if_open`, `prove_bridge::prove_{eid,lid}`, `pimp prove`, RPC `prove` |
| **Limb-TILC** | `limb_codec::{encode, format_blc, dag_to_nodes}` | Single-pass `PID/FID -> LID` compiler (`pimp-codec`), Stage 1 DAG unfolding (`limb_bridge.rs`) |
| **Limb-TILC** | `limb_prove::golf_tree` + `GolfResult::link_steps()` + `Links.lean` | Pure-$\beta$ `--golf` compression on `pid-to-lid`, `peid-to-lid`, RPC `compile_pid` |
| **Limb-TILC** | `limb_eval::Engine` (`normalize`, `normalize_tree`, `symbolic_tree`, `limb-arith` affine shortcuts) | `EvalSession::eval_lid`, `symbolic-lid`, Stage 1 partial eval |
| **Blind-TIPL** (`v3.0.0`) | `blind_core::Pool::evaluate` (`PhaseAtlas`, cycle/fixed-point & recurrence acceleration) | `eval_fast_plan`, `BorrowedBlindRuntime` Rules A / B1 / B2 / B3 |
| **Blind-TIPL** | `blind_core::Pool::first_zero_until` (`StopResult::{Found, Never, UpTo}`) | Rule B4, `StepSpec::Unbounded`, `prove_bridge::prove_blind_stop` |
| **Blind-TIPL** | `prove_never_region_certificate` / Lean 4 region theorem export (`19` `ProofAxiom` variants) | `pimp prove pid`, RPC `prove(pid)` |
| **Blind-TIPL** | `blind_ir::{lower_tree, prune_cone_dead_ops, RegionIr}`, `blind_codec` | `.xd` `program` compiler, `blind_fuse.rs`, `loop_fuse.rs`, `compile-pid` |

---

## 4. Ecosystem Responsibility Boundaries

| Concern | `Blind-TIPL` (`v3.0.0`) | `Limb-TILC` (`v1.0.0`) | `Pimp-PLIM` (`v0.5.0`) |
|---|---|---|---|
| **Repository** | `github.com/bVidDa/Blind` | `github.com/bVidDa/Limb` | `github.com/bVidDa/Plim` |
| **Canonical IDs** | `PID` (TIPL counter machines) | `LID` (pure-$\beta$ BLC $\lambda$-terms) | `EID`, `FID`, `PEID`, `PFID` (frozen `v0.1.0`) |
| **Core Model** | Register counter machines (`RegionIr`, L0/D0/`CALL`) | Pure-$\beta$ untyped $\lambda$-calculus (no $\eta$) | Pure-$\beta$ $\lambda$ + native Church `Nat` + bridged `PID` tables |
| **Acceleration** | `PhaseAtlas`, La Gran Tabla, ITS, GF(2)/MCM | `limb-arith` affine shortcuts, symbolic towers, `--golf` | `94`-rule `affine.rs`, `DagEngine` `Repeat`/`SymNat`, `FastBlindPlan` + `loop_fuse` |
| **Formal Prover** | `first_zero_until` + `19` `ProofAxiom`s + Lean 4 region export | `TreeProver` (`BlcVerify.lean` `14` tags) + `Links.lean` | Unified `pimp prove` / RPC `prove` + `9` Lean `4.37.0` modules (`71` theorems) |
| **Wire / RPC** | MCP / WASM / CLI | `limb-rpc-1` | `pimp-rpc-1` (`8` methods, harmonized with `limb-rpc-1`) |
| **Cross-Engine Role** | Counter-machine engine | Functional engine (plus opt-in `limb-blind`) | Unified `.xd` language, dual-engine compiler & `PID <-> LID` bridge |
