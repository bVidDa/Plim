<#
.SYNOPSIS
  Switches the 8 Blind-TIPL and Limb-TILC workspace dependencies in root Cargo.toml
  between local sibling path checkouts and pinned GitHub tags.
.DESCRIPTION
  Windows PowerShell 5.1 compatible helper script for Pimp-PLIM.
  Rewrites ONLY the 8 `limb-*` and `blind-*` lines inside `[workspace.dependencies]`
  in root `Cargo.toml`, leaving all other sections and dependencies untouched.
.PARAMETER Mode
  Target dependency mode: "local" (default) or "github".
.PARAMETER BlindTag
  Git tag to pin for https://github.com/bVidDa/Blind when -Mode github (default: "v3.0.2").
.PARAMETER LimbTag
  Git tag to pin for https://github.com/bVidDa/Limb when -Mode github (default: "v1.0.2").
.EXAMPLE
  .\scripts\switch_deps.ps1 -Mode github -BlindTag v3.0.2 -LimbTag v1.0.2
.EXAMPLE
  .\scripts\switch_deps.ps1 -Mode local
#>

[CmdletBinding()]
param(
    [ValidateSet("local", "github")]
    [string]$Mode = "local",

    [string]$BlindTag = "v3.0.2",

    [string]$LimbTag = "v1.0.2"
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

if ($Mode -eq "github") {
    if ([string]::IsNullOrWhiteSpace($BlindTag) -or $BlindTag -match '["\r\n]') {
        throw "Invalid -BlindTag value: '$BlindTag'"
    }
    if ([string]::IsNullOrWhiteSpace($LimbTag) -or $LimbTag -match '["\r\n]') {
        throw "Invalid -LimbTag value: '$LimbTag'"
    }
}

$RepoRoot = Split-Path -Parent $PSScriptRoot
$CargoToml = Join-Path $RepoRoot "Cargo.toml"
if (-not (Test-Path -LiteralPath $CargoToml)) {
    throw "Root Cargo.toml not found at: $CargoToml"
}

$Utf8NoBom = New-Object System.Text.UTF8Encoding($false)
$Raw = [System.IO.File]::ReadAllText($CargoToml, $Utf8NoBom)

$Newline = "`n"
if ($Raw.Contains("`r`n")) {
    $Newline = "`r`n"
}

$Lines = $Raw -split "\r?\n", -1

$LimbCrates = @("limb-codec", "limb-eval", "limb-prove", "limb-index")
$BlindCrates = @("blind-bigint", "blind-codec", "blind-ir", "blind-core")
$Seen = @{}

$InWorkspaceDeps = $false
$UpdatedLines = New-Object System.Collections.Generic.List[string]

foreach ($Line in $Lines) {
    if ($Line -match '^\s*\[([^\]]+)\]\s*$') {
        $Section = $Matches[1].Trim()
        $InWorkspaceDeps = ($Section -eq "workspace.dependencies")
        $UpdatedLines.Add($Line)
        continue
    }

    if ($InWorkspaceDeps -and $Line -match '^(\s*)((?:limb|blind)-[a-z0-9-]+)\s*=\s*\{.*\}\s*$') {
        $Indent = $Matches[1]
        $Crate = $Matches[2]

        if ($LimbCrates -contains $Crate) {
            if ($Seen.ContainsKey($Crate)) {
                throw "Duplicate workspace dependency entry for '$Crate' in $CargoToml"
            }
            $Seen[$Crate] = $true
            if ($Mode -eq "local") {
                $UpdatedLines.Add(("{0}{1} = {{ path = ""../Limb/crates/{1}"" }}" -f $Indent, $Crate))
            }
            else {
                $UpdatedLines.Add(("{0}{1} = {{ git = ""https://github.com/bVidDa/Limb"", tag = ""{2}"" }}" -f $Indent, $Crate, $LimbTag))
            }
            continue
        }

        if ($BlindCrates -contains $Crate) {
            if ($Seen.ContainsKey($Crate)) {
                throw "Duplicate workspace dependency entry for '$Crate' in $CargoToml"
            }
            $Seen[$Crate] = $true
            if ($Mode -eq "local") {
                $UpdatedLines.Add(("{0}{1} = {{ path = ""../Blind/crates/{1}"" }}" -f $Indent, $Crate))
            }
            else {
                $UpdatedLines.Add(("{0}{1} = {{ git = ""https://github.com/bVidDa/Blind"", tag = ""{2}"" }}" -f $Indent, $Crate, $BlindTag))
            }
            continue
        }
    }

    $UpdatedLines.Add($Line)
}

$ExpectedCount = $LimbCrates.Count + $BlindCrates.Count
if ($Seen.Count -ne $ExpectedCount) {
    $Missing = @($LimbCrates + $BlindCrates | Where-Object { -not $Seen.ContainsKey($_) })
    throw ("Expected {0} Blind/Limb dependencies in [workspace.dependencies], updated {1}. Missing: {2}" -f `
        $ExpectedCount, $Seen.Count, ($Missing -join ", "))
}

$UpdatedContent = [string]::Join($Newline, $UpdatedLines.ToArray())
[System.IO.File]::WriteAllText($CargoToml, $UpdatedContent, $Utf8NoBom)

if ($Mode -eq "local") {
    Write-Host "Switched 8 Blind/Limb workspace dependencies in Cargo.toml to local sibling paths."
}
else {
    Write-Host ("Switched 8 Blind/Limb workspace dependencies in Cargo.toml to GitHub tags (Blind={0}, Limb={1})." -f $BlindTag, $LimbTag)
}
