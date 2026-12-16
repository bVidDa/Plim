# Documented Dead Ends (`Pimp-PLIM v0.5.0-rc2`)

This log records optimizations and shortcuts that were evaluated and rejected during development of **Pimp-PLIM**. Consult this document before proposing changes to `affine.rs`, `loop_fuse.rs`, or `dag.rs`.

---

## 1. Adding $\eta$-Conversion Shortcuts (`Nat(1) T -> T`) to `affine.rs`

- **Attempt:** Add an $O(1)$ affine progression rule in `crates/pimp-eval/src/affine.rs` collapsing `Nat(1) T` directly to `T` (treating Church numeral `1` as equivalent to the identity combinator `I = λv0. v0`).
- **Why it looked promising:** Extensionally on two arguments, `Nat(1) f x = f x = I f x`, and `Nat(1) T` appears frequently in low-`EID` censuses; redirecting it straight to `T` would raise the `affine.rs` hit rate without AST decoding.
- **Why it failed (exact wall):** `Pimp-PLIM` and `Limb-TILC` both enforce **pure-$\beta$ semantics without $\eta$-conversion**. In pure-$\beta$, `Nat(1) T` reduces to `λv0. T v0`, which is *not* $\beta$-equal to `T` (in particular, `I = λv0. v0 ≠ λv0. λv1. v0 v1 = Nat(1)`, machine-checked by `Pimp.Semantics.id_ne_one`). Collapsing `Nat(1) T -> T` produces wrong normal-form `EID`s (e.g., `1 0` reduces to `λx. 0 x`, not `0`) and breaks bit-exact parity with `Limb::Engine`.
- **Reproducible evidence:** `lean/Pimp/Semantics.lean` (`Pimp.Semantics.id_ne_one`, `Pimp.Semantics.zero_apply_eq_id`), the exhaustive `0..20,000` verification test in `crates/pimp-eval/src/affine.rs` comparing all `94` rules against `eval_eid` and `DagEngine`, and `cargo test -p pimp-eval --test speed_parity --release` (Suite A).
- **Condition to reopen:** Only inside a separate, explicitly opt-in $\beta\eta$-extensional mode or format (`eid-v2-eta`) with its own formal semantics; never in `eid-v1` or pure-$\beta$ `affine.rs`.

---

## 2. Running `live_rows` Dead-Code Elimination After Phase 2 Scratch Draining in `loop_fuse.rs`

- **Attempt:** Run the acyclic backward-liveness pass `blind_fuse::live_rows` on the assembled TIPL node list *after* appending Phase 2 scratch-draining rows `(r)` in `crates/pimp-eval/src/loop_fuse.rs`.
- **Why it looked promising:** `blind_fuse::optimize_fused_nodes` successfully uses `live_rows` to shrink acyclic multi-call pipelines (`$poly`, `$quot_and_rem_plus_one`), lowering register width and node count before `RegionIr` lowering.
- **Why it failed (exact wall):** A fused loop step `RegionIr` executes repeatedly for ticks $t = 0, 1, 2, \dots$. Phase 2 of the 4-phase epilogue emits single-source drain rows `(r)` (empty target list) for every body scratch register `r` not in `keep` so that scratch registers are deterministically zeroed before tick $t + 1$. Because `live_rows` is an acyclic single-pass liveness filter anchored only at pass-exit live registers, it classifies every drain row `(r)` as dead and deletes it. Residual non-zero counts in scratch registers then leak across iterations $t \to t + 1$, corrupting multi-call loops such as Euclidean `$gcd` (via `$divmod`).
- **Reproducible evidence:** `crates/pimp-eval/src/loop_fuse.rs` Step 5 (`// Step 5: 4-Phase Epilogue (NEVER run live_rows after adding Phase 2 drains!)`), `examples/loops_and_gcd.xd` (`$gcd(48, 18) = 6`, `$gcd(1071, 462) = 21`, `$fib_add_loop(100) = 354224848179261915075`), and `cargo test -p pimp-eval loop_fuse`.
- **Condition to reopen:** Only if `live_rows` is replaced by a cyclic/fixpoint liveness pass that models the loop back-edge from tick exit $t$ to tick entry $t + 1$ (preserving zero-precondition drains as live side effects across iterations).

---

## 3. Expanding `DagEngine::to_expr` Up to `self.max_work` (`160,000` Nodes) During `census-eid`

- **Attempt:** Allow `DagEngine::normalize_expr` in `crates/pimp-eval/src/dag.rs` to call `self.to_expr(nf, context, self.max_work)` with the full DAG work limit (`160,000` nodes) during `census-eid`.
- **Why it looked promising:** Reusing `self.max_work` avoided a second tuning constant and attempted to materialize canonical `Expr` trees and exact `nf_eid`s for every DAG-normalized term.
- **Why it failed (exact wall):** A compact shared DAG can represent an exponentially large unshared λ-tree. During `census-eid 0 1000000`, `EID(194254) = 17 (λv0. v0 (λv1. v0))` normalized quickly inside the DAG, but `to_expr` unshared it into `131,072` AST nodes and encoded a ~1M-digit `BigUint` `EID` in `2.0 s` — consuming `77 %` of the entire 1,000,000-EID census wall time. Capping `to_expr` at `self.max_work.min(8_192)` preserves exact `NormalForm` classification (`DagStatus::Normal`) while cutting `census-eid 0 1000000` to `2.06 s` (`~486k EIDs/s`).
- **Reproducible evidence:** `crates/pimp-eval/src/dag.rs` (`normalize_expr` calling `self.to_expr(nf, context, self.max_work.min(8_192))`), `pimp decode-eid 194254`, and `pimp census-eid 0 1000000` (`2.06 s`, `999,699` normal forms, `0` node/expand limits).
- **Condition to reopen:** Only if census equivalence-class deduplication hashes canonical shared DAG nodes directly instead of unsharing into preorder `Expr` trees and encoding million-digit `BigUint` `EID`s.
