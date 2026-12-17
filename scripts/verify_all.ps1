<#
.SYNOPSIS
  Runs the complete Pimp-PLIM v0.6.0 verification gate (7 stages).
.DESCRIPTION
  Windows PowerShell 5.1 compatible end-to-end verification script:
    1. Zero-float audit (`f32`/`f64` count == 0 across `crates/` and `python/`)
    2. `cargo test --profile fast-test --workspace` (speed_parity, rpc, v06_cli, demos, cross_oracle, differential & all unit tests)
    3. `cargo clippy --workspace --all-targets -- -D warnings`
    4. `cargo check -p pimp-codec -p pimp-eval -p pimp-xd --target wasm32-unknown-unknown`
    5. `python python/pimp/oracle.py`
    6. Rust CLI vs Python oracle differential cross-check on EID/FID/PEID/PFID 0..50
    7. `.\scripts\verify_lean.ps1` (13 Lean 4.37.0 modules / 124 theorems / 0 sorry)
  Exits non-zero immediately on any failure.
#>

[CmdletBinding()]
param()

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$RepoRoot = Split-Path -Parent $PSScriptRoot
$TotalTimer = [System.Diagnostics.Stopwatch]::StartNew()
$StepCount = 7

function Write-Banner {
    param([string]$Tag, [string]$Message, [string]$Color = "Cyan")
    Write-Host ("[{0}] {1}" -f $Tag, $Message) -ForegroundColor $Color
}

function Fail-Step {
    param([int]$Index, [string]$Name, [System.Diagnostics.Stopwatch]$Timer, [string]$Reason)
    $Timer.Stop()
    $TotalTimer.Stop()
    Write-Host ""
    Write-Banner "FAIL" ("Step {0}/{1}: {2} ({3:F2}s) - {4}" -f $Index, $StepCount, $Name, $Timer.Elapsed.TotalSeconds, $Reason) "Red"
    exit 1
}

function Pass-Step {
    param([int]$Index, [string]$Name, [System.Diagnostics.Stopwatch]$Timer)
    $Timer.Stop()
    Write-Banner "PASS" ("Step {0}/{1}: {2} ({3:F2}s)" -f $Index, $StepCount, $Name, $Timer.Elapsed.TotalSeconds) "Green"
    Write-Host ""
}

Push-Location $RepoRoot
try {
    # Ensure sccache / wrapper overrides cannot interfere with Rust builds.
    $env:RUSTC_WRAPPER = ""

    Write-Host "======================================================================"
    Write-Host " Pimp-PLIM v0.6.0 Full Verification Gate"
    Write-Host " Repo: $RepoRoot"
    Write-Host "======================================================================"
    Write-Host ""

    # ----------------------------------------------------------------------
    # Step 1: Zero-float audit (f32 / f64 count == 0 across crates/ & python/)
    # ----------------------------------------------------------------------
    $StepName = "Zero-float audit (crates/ & python/)"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 1/$StepCount`: $StepName"
    $SourceFiles = @(Get-ChildItem -Path (Join-Path $RepoRoot "crates"), (Join-Path $RepoRoot "python") -Recurse -File -Include *.rs, *.py)
    $FloatHits = @()
    if ($SourceFiles.Count -gt 0) {
        $FloatHits = @($SourceFiles | Select-String -Pattern '\bf(32|64)\b')
    }
    if ($FloatHits.Count -ne 0) {
        foreach ($Hit in $FloatHits) {
            Write-Host "  $Hit" -ForegroundColor Red
        }
        Fail-Step 1 $StepName $StepTimer "Found $($FloatHits.Count) f32/f64 occurrence(s)"
    }
    Write-Host ("  Scanned {0} Rust/Python source files: 0 f32/f64 occurrences." -f $SourceFiles.Count)
    Pass-Step 1 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 2: cargo test --profile fast-test --workspace
    # ----------------------------------------------------------------------
    $StepName = "cargo test --profile fast-test --workspace"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 2/$StepCount`: $StepName"
    & cargo test --profile fast-test --workspace
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 2 $StepName $StepTimer "cargo test exited with code $LASTEXITCODE"
    }
    Pass-Step 2 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 3: cargo clippy --workspace --all-targets -- -D warnings
    # ----------------------------------------------------------------------
    $StepName = "cargo clippy --workspace --all-targets -- -D warnings"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 3/$StepCount`: $StepName"
    & cargo clippy --workspace --all-targets -- -D warnings
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 3 $StepName $StepTimer "cargo clippy exited with code $LASTEXITCODE"
    }
    Pass-Step 3 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 4: wasm32-unknown-unknown target check
    # ----------------------------------------------------------------------
    $StepName = "cargo check wasm32-unknown-unknown (pimp-codec, pimp-eval, pimp-xd)"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 4/$StepCount`: $StepName"
    & cargo check -p pimp-codec -p pimp-eval -p pimp-xd --target wasm32-unknown-unknown
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 4 $StepName $StepTimer "wasm32 cargo check exited with code $LASTEXITCODE"
    }
    Pass-Step 4 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 5: Python independent reference oracle
    # ----------------------------------------------------------------------
    $StepName = "python python/pimp/oracle.py"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 5/$StepCount`: $StepName"
    & python (Join-Path (Join-Path (Join-Path $RepoRoot "python") "pimp") "oracle.py")
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 5 $StepName $StepTimer "oracle.py exited with code $LASTEXITCODE"
    }
    Pass-Step 5 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 6: Rust CLI vs Python oracle differential cross-check (0..50)
    # ----------------------------------------------------------------------
    $StepName = "Rust CLI vs Python oracle differential cross-check (EID/FID/PEID/PFID 0..50)"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 6/$StepCount`: $StepName"

    & cargo build --profile fast-test -p pimp-cli
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 6 $StepName $StepTimer "cargo build -p pimp-cli exited with code $LASTEXITCODE"
    }
    $IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
    $PimpExeName = if ($IsWin) { "pimp.exe" } else { "pimp" }
    $PimpExe = Join-Path (Join-Path (Join-Path $RepoRoot "target") "fast-test") $PimpExeName
    if (-not (Test-Path -LiteralPath $PimpExe)) {
        Fail-Step 6 $StepName $StepTimer "Compiled CLI binary not found at $PimpExe"
    }

    $DiffScript = @'
import subprocess
import sys
from pathlib import Path

repo_root = Path(sys.argv[1])
pimp_exe = sys.argv[2]
sys.path.insert(0, str(repo_root / "python"))

from pimp import oracle


def js_var_name(level: int, context: int, arity: int, assigns_visible: int) -> str:
    if level < context:
        return f"P{level}"
    rel_param = level - context
    if rel_param < arity:
        return f"x{rel_param}"
    rel_assign = rel_param - arity
    if rel_assign < assigns_visible:
        return f"a{rel_assign}"
    return f"v{rel_assign - assigns_visible}"


def fmt_expr_js_scoped(nodes, context: int, arity: int, assigns_visible: int) -> str:
    def go(idx: int, d: int):
        node = nodes[idx]
        d_in = d + node.k
        prefix = ""
        if node.k > 0:
            binders = ", ".join(
                js_var_name(d + i, context, arity, assigns_visible)
                for i in range(node.k)
            )
            prefix = f"({binders}) => "
        if node.kind == "var":
            return prefix + js_var_name(node.val, context, arity, assigns_visible), idx + 1
        if node.kind == "nat":
            return prefix + str(node.val), idx + 1
        arg_indices = [node.val]
        head_idx = idx + 1
        while nodes[head_idx].k == 0 and nodes[head_idx].kind == "app":
            arg_indices.append(nodes[head_idx].val)
            head_idx += 1
        arg_indices.reverse()
        head_s, cur = go(head_idx, d_in)
        if nodes[head_idx].k > 0:
            head_s = f"({head_s})"
        arg_strs = []
        for expected_idx in arg_indices:
            assert cur == expected_idx, f"right-index mismatch {cur} != {expected_idx}"
            arg_s, cur = go(cur, d_in)
            arg_strs.append(arg_s)
        return prefix + f"{head_s}({', '.join(arg_strs)})", cur

    if not nodes:
        return ""
    return go(0, context + arity + assigns_visible)[0]


def fmt_bridged_expr_js(be: oracle.BridgedExpr) -> str:
    body = fmt_expr_js_scoped(be.expr, len(be.pids), 0, 0)
    if not be.pids:
        return body
    header = ", ".join(f"P{i}=PID({pid})" for i, pid in enumerate(be.pids))
    return f"[{header}] {body}"


def fmt_bridged_func_js(bf: oracle.BridgedFunc) -> str:
    ctx = len(bf.pids)
    fn = bf.func
    params = ", ".join(f"x{i}" for i in range(fn.arity))
    lines = [f"function({params}) {{"]
    for i, assign in enumerate(fn.assigns):
        rhs = fmt_expr_js_scoped(assign, ctx, fn.arity, i)
        lines.append(f"    a{i} = {rhs}")
    rets = ", ".join(
        fmt_expr_js_scoped(r, ctx, fn.arity, len(fn.assigns)) for r in fn.returns
    )
    lines.append(f"    return {rets}")
    lines.append("}")
    body = "\n".join(lines)
    if not bf.pids:
        return body
    header = ", ".join(f"P{i}=PID({pid})" for i, pid in enumerate(bf.pids))
    return f"[{header}]\n{body}"


def run_cli(*args: str) -> str:
    proc = subprocess.run(
        [pimp_exe, *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"CLI failed for {args}: rc={proc.returncode} stderr={proc.stderr!r}")
    return proc.stdout.replace("\r\n", "\n").rstrip("\n")


checked = 0
for n in range(51):
    # EID
    nodes = oracle.decode_eid(n)
    assert oracle.encode_eid(nodes) == n
    exp_eid = f"EID({n}) = {oracle.format_eid(nodes)}\nnodes = {len(nodes)}"
    got_eid = run_cli("decode-eid", str(n))
    if got_eid != exp_eid:
        raise AssertionError(f"EID({n}) mismatch:\n  expected: {exp_eid!r}\n  got:      {got_eid!r}")
    checked += 1

    # FID
    fn = oracle.decode_fid(n)
    assert oracle.encode_fid(fn) == n
    exp_fid = f"FID({n}):\n{oracle.format_fid(fn)}"
    got_fid = run_cli("decode-fid", str(n))
    if got_fid != exp_fid:
        raise AssertionError(f"FID({n}) mismatch:\n  expected: {exp_fid!r}\n  got:      {got_fid!r}")
    checked += 1

    # PEID
    be = oracle.decode_peid(n)
    assert oracle.encode_peid(be) == n
    exp_peid = f"PEID({n}) = {fmt_bridged_expr_js(be)}\npids  = {len(be.pids)}\nnodes = {len(be.expr)}"
    got_peid = run_cli("decode-peid", str(n))
    if got_peid != exp_peid:
        raise AssertionError(f"PEID({n}) mismatch:\n  expected: {exp_peid!r}\n  got:      {got_peid!r}")
    checked += 1

    # PFID
    bf = oracle.decode_pfid(n)
    assert oracle.encode_pfid(bf) == n
    exp_pfid = f"PFID({n}):\n{fmt_bridged_func_js(bf)}"
    got_pfid = run_cli("decode-pfid", str(n))
    if got_pfid != exp_pfid:
        raise AssertionError(f"PFID({n}) mismatch:\n  expected: {exp_pfid!r}\n  got:      {got_pfid!r}")
    checked += 1

print(f"  Differential cross-check passed: EID/FID/PEID/PFID 0..50 ({checked}/{checked} exact matches).")
'@

    $DiffScript | & python - $RepoRoot $PimpExe
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 6 $StepName $StepTimer "Differential cross-check exited with code $LASTEXITCODE"
    }
    Pass-Step 6 $StepName $StepTimer

    # ----------------------------------------------------------------------
    # Step 7: Lean 4.37.0 formal verification suite (13 modules / 124 theorems)
    # ----------------------------------------------------------------------
    $StepName = "Lean 4.37.0 formal verification (scripts/verify_lean.ps1)"
    $StepTimer = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Banner "RUN " "Step 7/$StepCount`: $StepName"
    $LeanScript = Join-Path $PSScriptRoot "verify_lean.ps1"
    $PsExe = if ($IsWin) { "powershell" } else { "pwsh" }
    & $PsExe -NoProfile -ExecutionPolicy Bypass -File $LeanScript
    if ($LASTEXITCODE -ne 0) {
        Fail-Step 7 $StepName $StepTimer "verify_lean.ps1 exited with code $LASTEXITCODE"
    }
    Pass-Step 7 $StepName $StepTimer

    $TotalTimer.Stop()
    Write-Host "======================================================================"
    Write-Banner "PASS" ("ALL {0} VERIFICATION STAGES PASSED in {1:F2}s." -f $StepCount, $TotalTimer.Elapsed.TotalSeconds) "Green"
    Write-Host "======================================================================"
    exit 0
}
finally {
    Pop-Location
}
