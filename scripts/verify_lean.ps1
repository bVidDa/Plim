<#
.SYNOPSIS
  Verifies all Pimp-PLIM Lean 4 proof modules using the pinned local Lean 4.37.0 toolchain.
.DESCRIPTION
  Compiles Pimp.Gamma, Pimp.Eid, Pimp.Fid, Pimp.Peid, Pimp.Interop, Pimp.Format, Pimp.SymNat,
  Pimp.Semantics, Pimp.DagFusion, Pimp.PidCompile, Pimp.LoopFuse, Pimp.Affine, and Pimp.Audit
  in dependency order, checks exit codes, verifies zero `sorryAx` and zero custom/compiler
  axioms in `#print axioms` output, and reports total compile time.
#>

[CmdletBinding()]
param()

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$IsWin = ($env:OS -eq "Windows_NT") -or ($PSVersionTable.Platform -eq "Win32NT")
$LeanExeName = if ($IsWin) { "lean.exe" } else { "lean" }
$HomeDir = if ($env:USERPROFILE) { $env:USERPROFILE } elseif ($env:HOME) { $env:HOME } else { [Environment]::GetFolderPath("UserProfile") }
$PinnedCandidate = Join-Path (Join-Path (Join-Path (Join-Path (Join-Path $HomeDir ".elan") "toolchains") "leanprover--lean4---v4.37.0") "bin") $LeanExeName
$LeanExe = $null
if (Test-Path -LiteralPath $PinnedCandidate) {
    $LeanExe = $PinnedCandidate
} else {
    $LeanCmd = Get-Command lean -ErrorAction SilentlyContinue
    if ($LeanCmd) {
        $LeanExe = $LeanCmd.Source
    }
}
if (-not $LeanExe) {
    Write-Error "Lean 4.37.0 binary not found (checked $PinnedCandidate and PATH)."
    exit 1
}

$RepoRoot = Split-Path -Parent $PSScriptRoot
$LeanRoot = Join-Path $RepoRoot "lean"
$BuildRoot = Join-Path $LeanRoot "build"
$PimpBuildDir = Join-Path $BuildRoot "Pimp"

New-Item -ItemType Directory -Force -Path $PimpBuildDir | Out-Null

# Ensure Lean finds compiled .olean modules in lean/build
$env:LEAN_PATH = $BuildRoot

$Modules = @(
    "Gamma",
    "Eid",
    "Fid",
    "Peid",
    "Interop",
    "Format",
    "SymNat",
    "Semantics",
    "DagFusion",
    "PidCompile",
    "LoopFuse",
    "Affine",
    "Audit"
)

$Stopwatch = [System.Diagnostics.Stopwatch]::StartNew()
$AuditOutput = @()
$AllOutput = @()

Write-Host "Using Lean: $LeanExe"
& $LeanExe --version
if ($LASTEXITCODE -ne 0) {
    Write-Error "Failed to query Lean version (exit $LASTEXITCODE)."
    exit $LASTEXITCODE
}

foreach ($Mod in $Modules) {
    $SrcFile = Join-Path (Join-Path $LeanRoot "Pimp") "$Mod.lean"
    $OutFile = Join-Path $PimpBuildDir "$Mod.olean"
    $ModTimer = [System.Diagnostics.Stopwatch]::StartNew()

    Write-Host "Compiling Pimp.$Mod ..."
    $Output = & $LeanExe -R $LeanRoot -o $OutFile $SrcFile 2>&1
    $ExitCode = $LASTEXITCODE
    $ModTimer.Stop()

    $Lines = @($Output | ForEach-Object { $_.ToString() })
    $AllOutput += $Lines

    if ($Mod -eq "Audit") {
        $AuditOutput = $Lines
    }

    if ($Output) {
        $Output | ForEach-Object { Write-Host $_ }
    }

    if ($ExitCode -ne 0) {
        Write-Error "Lean compilation failed for Pimp.$Mod (exit $ExitCode)."
        exit $ExitCode
    }

    Write-Host ("  OK Pimp.{0} ({1:F2}s)" -f $Mod, $ModTimer.Elapsed.TotalSeconds)
}

$Stopwatch.Stop()

# Verify zero sorry warnings anywhere and only core Lean axioms in Pimp.Audit #print axioms output
$SorryWarnings = @($AllOutput | Where-Object { $_ -match "declaration uses 'sorry'" -or $_ -match "\bsorryAx\b" })
if ($SorryWarnings.Count -gt 0) {
    Write-Error ("Found sorry / sorryAx in Lean output:`n" + ($SorryWarnings -join "`n"))
    exit 1
}

$AxiomLines = @($AuditOutput | Where-Object { $_ -match "^'.+' depends on axioms:" -or $_ -match "^'.+' does not depend on any axioms$" })
if ($AxiomLines.Count -eq 0) {
    Write-Error "No '#print axioms' output detected from Pimp.Audit."
    exit 1
}

$AllowedAxioms = @("propext", "Quot.sound", "Classical.choice")
$Violations = @()

foreach ($Line in $AxiomLines) {
    if ($Line -match "sorryAx") {
        $Violations += "Found sorryAx: $Line"
    } elseif ($Line -match "^'.+' depends on axioms:\s*\[(.+)\]\s*$") {
        $Used = $Matches[1].Split(",") | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne "" }
        foreach ($Ax in $Used) {
            if ($AllowedAxioms -notcontains $Ax) {
                $Violations += "Disallowed axiom '$Ax' in: $Line"
            }
        }
    }
}

if ($Violations.Count -gt 0) {
    Write-Error ("Axiom verification failed:`n" + ($Violations -join "`n"))
    exit 1
}

Write-Host ""
Write-Host ("ALL {0} LEAN MODULES & {1} THEOREM AXIOM CHECKS PASSED (zero sorryAx, zero custom axioms) in {2:F2}s." -f `
    $Modules.Count, $AxiomLines.Count, $Stopwatch.Elapsed.TotalSeconds)
exit 0
