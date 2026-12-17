# `pimp` Bridge & RPC Contract (`Pimp-PLIM v0.6.0` / `pimp-rpc-1`)

Versioned interoperability contract governing the machine-readable surfaces of **Pimp-PLIM `v0.6.0`** (GitHub / local repository: [`Plim`](https://github.com/bVidDa/Plim)), harmonized with **`limb-rpc-1`**:
- **Persistent NDJSON RPC server:** `pimp rpc` (protocol `"pimp-rpc-1"` over `stdin`/`stdout`, **8 methods**, warm `EvalSession` with direct `eval_lid` and lazy warm `TreeProver`)
- **One-shot CLI `--json`, formal proving & compilation commands:** consistent `--json` across CLI subcommands (including `pid-to-lid` and `peid-to-lid` with `--opt` and/or `--golf`, `census-eid --summary-only --no-prove-open`, and `census-slice --pids`), `prove eid|lid|pid`, `compile-pid`, and `fid-to-lid`
- **Canonical cross-engine identity:** exact frozen (`v0.1.0`) `EID` / `FID` / `PEID` / `PFID` bijections bridging [**Limb-TILC**](https://github.com/bVidDa/Limb) (`v1.1.0` — `LID` / BLC / warm `TreeProver` / `limb-arith`) and [**Blind-TIPL**](https://github.com/bVidDa/Blind) (`v3.1.0` — `PID` / `RegionIr` / `blind-core`)

---

## 1. Core Soundness Invariants

1. **Zero floating-point arithmetic (`0` floats):** No `f32` or `f64` exists anywhere in the JSON parser, RPC dispatcher, codecs, evaluators, provers, or telemetry. Every numeric quantity is an exact non-negative integer (`u64`, `usize`, or arbitrary-precision `BigUint`).
2. **Pure-$\beta$ semantics (zero $\eta$-conversion):** Every evaluator, `PID -> LID` compiler, `--golf` compressor, and codec preserves exact $\beta$-equivalence without $\eta$ (`I = λv0. v0` and `1 = λv0. λv1. v0 v1` are distinct $\beta$-normal forms).
3. **Distinct `Cycle` vs Lean-certified `NonTerminating` (Sacred Invariant #5):**
   - `EvalSession::eval_expr_fast` returns `"Cycle"` (`EvalStatus::Cycle`, `is_cycle = true`) on uncertified runtime cycles.
   - `"NonTerminating"` (`EvalStatus::NonTerminating`) is reported **only** when divergence is formally certified — via `EvalSession::prove_expr_if_open` / `limb_prove::tree::prove_tree` (`BlcVerify.lean`) or Blind's `Pool::first_zero_until` returning `StopResult::Never` (Rule B4).
   - Resource exhaustion always reports `"StepLimit"`, `"NodeLimit"`, or `"ExpandLimit"`.
4. **Honest nullable modular outputs:** Symbolic tower fields `mod_7` and `mod_1000` serialize as exact integers when known and JSON `null` (CLI `-`) when unavailable — never silent `0`.
5. **Warm session reuse:** `RpcSession` holds a single persistent `pimp_xd::XdSession` — combining one warm `EvalSession` (`Limb::Engine` + `DagEngine`), one persistent `Blind::Pool`, cached `RegionIr`s (`ir_by_pid`), and pre-compiled `FastBlindPlan`s (including fused multi-call loops) — eliminating cold-start allocation and re-analysis overhead across requests.

---

## 2. Exact Arithmetic & Serialization Wire Rules

Implemented by the zero-dependency RFC-8259 parser/writer in `crates/pimp-cli/src/json.rs`:

| Domain | Rust Type | JSON Output (`pimp rpc` / `--json`) | JSON Request Input |
|---|---|---|---|
| Bijective IDs (`EID`, `FID`, `PEID`, `PFID`, `PID`, `LID`, `compressed_lid`) | `BigUint` | Exact base-10 JSON string (`"73240390182405748261338786279952257"`) | Dual: JSON integer **or** base-10 string |
| Evaluated `Nat` values, `horizon`, & `total_logical_steps` | `BigUint` | Exact base-10 JSON string (`"354224848179261915075"`) | Dual: JSON integer **or** base-10 string |
| Census counters (`start`, `end`, `count`, `normal_forms`, ...) | `BigUint` / `u64` / `usize` | Exact base-10 JSON string (`"1000000"`) | Dual: JSON integer **or** base-10 string |
| Small metadata (`arity`, `nodes`, `width`, `steps`, `before_nodes`, `after_nodes`, `before_blc_bits`, `after_blc_bits`, `limb_steps`, `blind_calls`, `work`) | `u64` / `usize` | JSON integer (`19`) | Dual: JSON integer **or** base-10 string |
| Optional symbolic residues (`mod_7`, `mod_1000`) | `Option<u64>` | JSON integer **or** `null` (never fake `0`) | — |
| Exact BLC bitstrings, Lean certificates, `size_rank`, & formatted λ/JS expressions | `String` / `Option<String>` | JSON string **or** `null` | JSON string |

- **IEEE-754 safety:** All `BigUint` values (IDs, arbitrary-precision naturals, logical step totals, and census counts) serialize as base-10 JSON strings so JavaScript/JSON clients never lose precision above $2^{53} - 1$.
- **Verbatim numeric lexemes:** `parse_json` stores parsed JSON numbers verbatim as `JsonValue::Num(String)` without ever invoking float parsing; `as_u64()` and `as_biguint()` accept both `JsonValue::Num` and `JsonValue::Str` consisting exclusively of ASCII digits `[0-9]+`, rejecting negative numbers, fractions, and scientific notation.
- **Nesting guard:** `MAX_JSON_DEPTH = 64` caps array/object nesting depth during parsing; deeper payloads fail with `parse_error`.

---

## 3. Transport & Envelopes (`pimp rpc` / `pimp-rpc-1`)

Launch `pimp rpc`. Write one UTF-8 JSON request object per newline (`\n`) on `stdin`; read one compact single-line JSON response flushed immediately on `stdout`. Blank/whitespace-only lines are ignored. The server terminates cleanly on `stdin` EOF or broken `stdout` pipe.

### Request Envelope
```json
{"id": 1, "method": "eval", "params": {"eid": "7"}}
```
- `id`: any JSON value (echoed verbatim in the response; defaults to `null` if omitted).
- `method`: required string naming one of the **8** RPC methods.
- `params`: optional JSON object (omitted or `null` is treated as `{}`).

### Success Response Envelope
```json
{"id": 1, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "eid", "eid": "7", "context": 0, "status": "NormalForm", "is_cycle": false, "steps": 1, "normal_eid": "0", "formatted": "λv0. v0", "nat": "1"}}
```

### Error Response Envelope
```json
{"id": 1, "ok": false, "protocol": "pimp-rpc-1", "error": {"code": "invalid_params", "message": "eval requires one of 'eid', 'lid', or 'peid'"}}
```

### Error Codes (`pimp-rpc-1` ↔ `limb-rpc-1` Unified Set)
| Code | Condition |
|---|---|
| `parse_error` | Malformed RFC-8259 JSON, trailing tokens, invalid escape/surrogate, or nesting depth `> 64`. |
| `invalid_request` | Request is not a JSON object or is missing a string `"method"` field. |
| `method_not_found` | Unknown `"method"` name. |
| `invalid_params` | `"params"` is not an object, missing required field, invalid integer/type, or unknown `op`/`kind`/`metric`. |
| `not_found` | Requested `.xd` symbol name does not exist in `compile_pid` (`source`/`path` + `name`). |
| `internal_error` | Codec error, `.xd` parse/compile/runtime error, Blind/Limb evaluation or prover failure, or `max_nat` limit exceeded *(unified with `limb-rpc-1`, replacing `v0.3.0`'s `exec_error`)*. |

### Dual Budget Parameter Aliases (`limb-rpc-1` Harmonization)
To allow identical client payloads across `pimp-rpc-1` and `limb-rpc-1`, budget fields accept both `pimp` (`max_*`) and `limb` (short) parameter names across `eval`, `run`, `census`, and `compile_pid` (`golf`):
- **`max_steps` / `steps`** — step budget
- **`max_nodes` / `nodes`** — node budget
- **`max_work` / `work`** — symbolic DAG work budget
- **Null-alias rule (frozen across `limb-rpc-1` ↔ `pimp-rpc-1`):** an explicit `null` on the primary key falls back to the alias if present (e.g., `{"max_steps": null, "steps": 500}` uses `500`), and falls back to the method default if neither key is non-null (e.g., `{"max_steps": null}` uses the default).

---

## 4. Method Reference (8 Methods)

### 4.1 `ping`
Health check / latency probe against the warm `RpcSession`.

- **Params:** `{}`
- **Result:** `{"pong": true}`

```json
// Request
{"id": 1, "method": "ping"}
// Response
{"id": 1, "ok": true, "protocol": "pimp-rpc-1", "result": {"pong": true}}
```

---

### 4.2 `version`
Reports the canonical ecosystem project/repository identity, crate version, RPC protocol ID, and frozen codec format identifiers.

- **Params:** `{}`
- **Result:** `{"project": "Pimp-PLIM", "repository": "Plim", "crate_version": str, "protocol": "pimp-rpc-1", "formats": ["eid-v1", "fid-v1", "peid-v1", "pfid-v1"]}`

```json
// Request
{"id": 2, "method": "version"}
// Response
{"id": 2, "ok": true, "protocol": "pimp-rpc-1", "result": {"project": "Pimp-PLIM", "repository": "Plim", "crate_version": "0.6.0", "protocol": "pimp-rpc-1", "formats": ["eid-v1", "fid-v1", "peid-v1", "pfid-v1"]}}
```

---

### 4.3 `codec`
Decodes canonical `EID`, `FID`, `PEID`, or `PFID` integers and performs lossless `EID <-> LID` conversion.

- **Params:**
  - `op` (required str): `"decode_eid" | "decode_fid" | "decode_peid" | "decode_pfid" | "eid_to_lid" | "lid_to_eid"`
  - `id` (required int|str): non-negative exact integer ID
  - `context` (optional int|str, default `0`): binder depth (used by `decode_eid`, `decode_fid`, `eid_to_lid`, `lid_to_eid`)
  - `max_nat` (optional int|str, default `256`): maximum `Nat(c)` unfolded by `eid_to_lid`
- **Result by `op`:**
  - `decode_eid`: `{"op", "id": str, "context": u64, "formatted": str, "js": str, "nodes": usize}`
  - `decode_fid`: `{"op", "id": str, "context": u64, "arity": u64, "assigns": usize, "outputs": usize, "formatted": str, "js": str}`
  - `decode_peid`: `{"op", "id": str, "pids": [str], "nodes": usize, "formatted": str}`
  - `decode_pfid`: `{"op", "id": str, "pids": [str], "arity": u64, "assigns": usize, "outputs": usize, "formatted": str}`
  - `eid_to_lid`: `{"op", "eid": str, "context": u64, "lid": str}`
  - `lid_to_eid`: `{"op", "lid": str, "context": u64, "eid": str, "formatted": str}`

```json
// Request
{"id": 3, "method": "codec", "params": {"op": "decode_peid", "id": "1"}}
// Response
{"id": 3, "ok": true, "protocol": "pimp-rpc-1", "result": {"op": "decode_peid", "id": "1", "pids": ["1"], "nodes": 1, "formatted": "[P0=PID(1)] P0"}}
```

---

### 4.4 `eval`
Evaluates a single canonical `EID`, `LID` (normal or symbolic tower mode), or bridged `PEID` using the warm `EvalSession` and persistent `Blind::Pool`.
- **Direct `eval_lid` fast path:** `eval` with `lid` (`mode = "normal"`) invokes `EvalSession::eval_lid` directly with **zero `LID <-> EID` roundtrip**, directly leveraging `limb-arith` affine shortcuts.

- **Params:**
  - Exactly one target: `eid` (int|str), `lid` (int|str), or `peid` (int|str)
  - Optional: `context` (int|str, default `0`), `max_steps` / `steps` (int|str, default `20000`), `max_nodes` / `nodes` (int|str, default `8192`)
  - For `lid` only: `mode` (`"normal"` default | `"symbolic"`), `max_work` / `work` (default `16384`), `max_bits` (default `65536`)
- **Result:**
  - `eid`: `{"kind": "eid", "eid": str, "context": u64, "status": str, "is_cycle": bool, "steps": usize, "normal_eid": str|null, "formatted": str|null, "nat": str|null}`
  - `lid` (`mode = "normal"`): `{"kind": "lid", "mode": "normal", "lid": str, "context": u64, "status": str, "is_cycle": bool, "steps": usize, "normal_lid": str|null, "formatted": str|null}`
  - `lid` (`mode = "symbolic"`): `{"kind": "lid", "mode": "symbolic", "lid": str, "is_church": bool, "label": str, "size_rank": str, "exact": str|null, "mod_7": u64|null, "mod_1000": u64|null, "work": usize}`
  - `peid`: `{"kind": "peid", "peid": str, "pids": [str], "status": str, "formatted": str, "nat": str|null, "stats": {"blind_calls": u64, "blind_t1_calls": u64, "blind_tn_calls": u64, "total_logical_steps": str, "zero_shortcuts": u64}}`
- **Status values:** `"NormalForm" | "NonTerminating" | "Cycle" | "StepLimit" | "NodeLimit" | "ExpandLimit"`.

```json
// Request (symbolic tower)
{"id": 4, "method": "eval", "params": {"lid": 49893849, "mode": "symbolic"}}
// Response
{"id": 4, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "lid", "mode": "symbolic", "lid": "49893849", "is_church": true, "label": "N(2^(2^50331648))", "size_rank": ">2^(2^50331648)", "exact": null, "mod_7": 2, "mod_1000": 936, "work": 67}}
```

---

### 4.5 `run`
Parses, compiles, and executes a unified `.xd` script (inline `source` or sandboxed file `path` with relative `import` support) on the warm `XdSession`.

- **Params:**
  - `source` (str) **or** `path` (str)
  - `enable_limb_opt` (optional bool, default `true`): toggle Stage 1 `Limb` partial evaluation
  - `persist` (optional bool, default `false`): if `false`, clears `xd.env` and `xd.fast_plans` before running while keeping the warm `Blind::Pool`, `ir_by_pid`, and `EvalSession`; if `true`, preserves top-level `$program`/`$function`/`$global` bindings across consecutive `run` calls
  - `max_steps` / `steps` (optional int|str, default `20000`), `max_nodes` / `nodes` (optional int|str, default `8192`)
- **Result:**
  - `symbols`: array of `{"name": str, "kind": "program"|"function"|"global", "arity": u64, "assigns": usize, "outputs": usize, "fid": str|null, "eid": str|null, "pfid": str|null, "peid": str|null, "pids": [str]}`
  - `outputs`: array of `{"values": [{"formatted": str, "nat": str|null, "steps": usize, "status": str}], "stats": {"fused_blind_hit": bool, "limb_steps": u64, "limb_input_nodes": usize, "limb_output_nodes": usize, "blind_calls": u64, "blind_t1_calls": u64, "blind_tn_calls": u64, "total_logical_steps": str, "zero_shortcuts": u64}}`
  - Value `status` uses the same 6-value enum: `"NormalForm" | "NonTerminating" | "Cycle" | "StepLimit" | "NodeLimit" | "ExpandLimit"`.

```json
// Request
{"id": 5, "method": "run", "params": {"source": "program $add(x, y) { 0=[r] (x||r) (y||r) }\neval $add(20, 22)"}}
// Response
{"id": 5, "ok": true, "protocol": "pimp-rpc-1", "result": {"symbols": [{"name": "$add", "kind": "program", "arity": 2, "assigns": 0, "outputs": 1, "fid": null, "eid": null, "pfid": null, "peid": null, "pids": ["3065"]}], "outputs": [{"values": [{"formatted": "42", "nat": "42", "steps": 1, "status": "NormalForm"}], "stats": {"fused_blind_hit": true, "limb_steps": 0, "limb_input_nodes": 0, "limb_output_nodes": 0, "blind_calls": 1, "blind_t1_calls": 1, "blind_tn_calls": 0, "total_logical_steps": "1", "zero_shortcuts": 0}}]}}
```

---

### 4.6 `census`
Runs a parallel normal-form equivalence-class census over a contiguous ID range (`eid`, `fid`, `peid`, or fixed-PID `peid_slice`).

- **Params:**
  - `kind` (required str): `"eid" | "fid" | "peid" | "peid_slice"`
  - `start` (required int|str): inclusive start ID (`start_eid` for `"peid_slice"`)
  - `count` (required int|str): number of IDs to evaluate
  - `context` (optional int|str, default `0`): binder depth (for `"eid"` / `"fid"`)
  - `summary_only` (optional bool, default `false`, for `"eid"` only): `O(1)`-RAM summary mode skipping class maps (`distinct_nf_eids = "0"`, `top_classes = []`, exact parity on all counters)
  - `prove_open` (optional bool, default `true`, for `"eid"` only): when `false`, skips `TreeProver` escalation on budget-limited terms for multi-million-EID scan speed (`--no-prove-open`)
  - `pids` (required `[int|str]` for `"peid_slice"` only): strictly increasing positive Blind `PID`s (empty `[]` allowed)
  - `max_steps` / `steps` (optional int|str, default `5000`), `max_nodes` / `nodes` (optional int|str, default `8192`) — preserves the RC1 `null`-alias budget rule
- **Result:** All counts serialized as exact base-10 strings (`non_terminating` is the formally certified subset of `cycles`, `non_terminating <= cycles`):
  - Standard (`eid` / `fid` / `peid`): `{"kind", "start", "end", "count", "normal_forms", "cycles", "non_terminating", "step_limits", "node_limits", "expand_limits", "direct_nat_nf", "church_nat_readable", "distinct_nf_eids", "max_steps_seen", "top_classes": [{"nf_eid", "count", "min_eid", "sample_fmt"}]}`
  - Slice (`peid_slice`): all standard fields above plus `"pids": [str]`, `"offset": str`, `"shift": u64`, `"stride": str`, `"first_peid": str`.

```json
// Request
{"id": 6, "method": "census", "params": {"kind": "eid", "start": 0, "count": 100, "summary_only": true}}
// Response
{"id": 6, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "eid", "start": "0", "end": "100", "count": "100", "normal_forms": "100", "cycles": "0", "non_terminating": "0", "step_limits": "0", "node_limits": "0", "expand_limits": "0", "direct_nat_nf": "33", "church_nat_readable": "67", "distinct_nf_eids": "0", "max_steps_seen": "5", "top_classes": []}}
```

---

### 4.7 `compile_pid`
Cross-compiles canonical IDs in either direction using single-pass `PID -> LID` & `FID -> LID` compilation (`limb_codec::{encode, format_blc}` directly with zero redundant compilation or `EID` roundtrips), with optional certified pure-$\beta$ `--golf` compression (`Limb::golf_tree` + `Links.lean`) and configurable `GolfConfig`:
1. **Blind/Pimp $\to$ Limb (`pid`, `peid`, or `pfid`):** compiles a Blind `PID`, bridged `PEID`, or bridged `PFID` into its canonical closed pure-$\beta$ `Limb` `LID` (plus exact BLC bitstring, formatted λ-term, node count, and width for `pid`). Setting `"opt": true` enables pure-$\beta$ (zero-$\eta$) `pid_compile_opt` compression (`default: false`, 100% unchanged when omitted), composable with `"golf": true` under `"metric": "nodes" | "blc" | "lid" | "rank"` (default `"nodes"`), with optional `GolfConfig` overrides `max_steps`/`steps`, `max_nodes`/`nodes`, and `enable_au`.
2. **`.xd` $\to$ Blind `PID` (`source` or `path` + `name`):** compiles a `.xd` `$program` or fusible `$function` (`FastBlindPlan`) lazily to its canonical Blind `PID`.

- **Params (one of four forms):**
  - `{"pid": int|str, "opt"?: bool (default false), "golf"?: bool (default false), "metric"?: "nodes"|"blc"|"lid"|"rank", "max_steps"|"steps"?: int|str, "max_nodes"|"nodes"?: int|str, "enable_au"?: bool}`
  - `{"peid": int|str, "max_nat"?: int|str (default 256), "opt"?: bool (default false), "golf"?: bool (default false), "metric"?: "nodes"|"blc"|"lid"|"rank", "max_steps"|"steps"?: int|str, "max_nodes"|"nodes"?: int|str, "enable_au"?: bool}`
  - `{"pfid": int|str, "max_nat"?: int|str (default 256), "opt"?: bool (default false)}`
  - `{"source"|"path": str, "name": str, "enable_limb_opt"?: bool (default true)}`
- **Result:**
  - `pid` (`golf = false`): `{"kind": "pid", "pid": str, "lid": str, "blc": str, "lam": str, "nodes": usize, "width": usize}`
  - `peid` (`golf = false`): `{"kind": "peid", "peid": str, "lid": str}`
  - `pid` or `peid` (`golf = true`): `{"kind": "pid"|"peid", "id": str, "before_nodes": usize, "after_nodes": usize, "before_blc_bits": usize, "after_blc_bits": usize, "compressed_lid": str|null, "blc": str, "lam": str, "steps": u64, "links_lean_cert": str|null}`
  - `pfid`: `{"kind": "pfid", "pfid": str, "lid": str}`
  - `xd`: `{"kind": "xd", "name": str, "fusible": bool, "pid": str|null}`

```json
// Request (canonical Blind $add PID 3065 -> Limb LID, 19 normal-form nodes)
{"id": 7, "method": "compile_pid", "params": {"pid": "3065"}}
// Response (abbreviated lid/blc)
{"id": 7, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "pid", "pid": "3065", "lid": "...", "blc": "0000000001...", "lam": "λv0. λv1. λv2. λv3. ...", "nodes": 19, "width": 3}}
```

```json
// Request (certified pure-beta --golf compression on PID 19)
{"id": 8, "method": "compile_pid", "params": {"pid": "19", "golf": true, "metric": "nodes"}}
// Response (abbreviated blc/lam/cert)
{"id": 8, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "pid", "id": "19", "before_nodes": ..., "after_nodes": ..., "before_blc_bits": ..., "after_blc_bits": ..., "compressed_lid": "...", "blc": "...", "lam": "...", "steps": ..., "links_lean_cert": "..."}}
```

---

### 4.8 `prove`
Unified formal termination / non-termination prover bridging `limb_prove::tree::prove_tree` (`BlcVerify.lean` 14 tags) and `blind_core::Pool::first_zero_until` + `prove_never_region_certificate` / Lean 4 region theorem export (19 `ProofAxiom` variants).

- **Params (one of three forms):**
  - `{"eid": int|str, "deep"?: bool (default false)}`
  - `{"lid": int|str, "deep"?: bool (default false)}`
  - `{"pid": int|str, "init": [int|str, ...], "stop_var": usize, "horizon"?: int|str (default "1000000000")}`
- **Result:**
  - `{"kind": "eid"|"lid"|"pid", "target": str, "verdict": "NormalForm"|"NonTerminating"|"Unknown", "backend": "limb_prove_tree"|"blind_pool"|"pimp_dag"|"direct_nat", "cert_tag": str|null, "lean_cert": str|null, "detail": str, "normal_form": str|null}`
- **Blind `prove(pid)` Lean-certificate note:** `prove` on a Blind `pid` can return `verdict: "NonTerminating"` with `lean_cert: null` (and `cert_tag: "blind_never"`) when `Blind`'s solver certifies `StopResult::Never` using an axiom that does not yet have a Lean 4 exporter. Clients should check `verdict` for the solver certification and treat `lean_cert` as an optional standalone Lean 4 export payload.

```json
// Request (prove Omega divergence via Limb BlcVerify.lean)
{"id": 9, "method": "prove", "params": {"lid": "441"}}
// Response (lean_cert abbreviated)
{"id": 9, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "lid", "target": "441", "verdict": "NonTerminating", "backend": "limb_prove_tree", "cert_tag": "table(curated)", "lean_cert": "T 1 0 1 ... / B 010001101000011010 0 0", "detail": "...", "normal_form": null}}
```

```json
// Request (prove Blind counter PID 16669 guard register x1 never reaches 0)
{"id": 10, "method": "prove", "params": {"pid": "16669", "init": ["1", "1", "0", "0"], "stop_var": 1}}
// Response (lean_cert abbreviated)
{"id": 10, "ok": true, "protocol": "pimp-rpc-1", "result": {"kind": "pid", "target": "16669", "verdict": "NonTerminating", "backend": "blind_pool", "cert_tag": "blind_never(no_consumer)", "lean_cert": "...theorem never_zero (t : Nat) : (runSteps t initState).x1 > 0...", "detail": "...", "normal_form": null}}
```

---

## 5. One-Shot CLI `--json` & `v0.6.0` Commands

The CLI shares the exact JSON serializers in `crates/pimp-cli/src/rpc_format.rs` and `crates/pimp-cli/src/cmd_prove.rs` so `--json` output matches `pimp rpc` payloads field-for-field. Both `pimp pid-to-lid <PID> --json` and `pimp peid-to-lid <PEID> [max_nat] --json` emit JSON **with or without `--opt` / `--golf`** (matching the `compile_pid` RPC schema), and `--golf` exposes full `GolfConfig` controls (`--max-steps`/`--steps`, `--max-nodes`/`--nodes`, `--au`, and `--metric nodes|blc|lid|rank`):

```text
pimp rpc
pimp compile-pid  <script.xd> <$name>
pimp pid-to-lid   <PID> [--opt] [--golf] [--metric nodes|blc|lid|rank] [--max-steps|--steps N] [--max-nodes|--nodes N] [--au] [--json]
pimp peid-to-lid  <PEID> [max_nat=256] [--opt] [--golf] [--metric nodes|blc|lid|rank] [--max-steps|--steps N] [--max-nodes|--nodes N] [--au] [--json]
pimp fid-to-lid   <FID> [max_nat=256]
pimp prove eid    <N> [--deep] [--json]
pimp prove lid    <N> [--deep] [--json]
pimp prove pid    <PID> <init0,init1,...> <stop_var> [horizon=1000000000] [--json]
pimp eval-eid     <N> [max_steps=20000] [--json]
pimp census-eid   <START> <COUNT> [max_steps=5000] [--summary-only] [--json]
pimp census-fid   <START> <COUNT> [max_steps=5000] [--json]
pimp census-peid  <START> <COUNT> [max_steps=5000] [--json]
pimp census-slice --pids <P0,P1,...> <START_EID> <COUNT> [max_steps=5000] [--json]
pimp run          <script.xd> [--ids] [--stats] [--no-limb] [--json]
```
