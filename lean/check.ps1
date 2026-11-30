[CmdletBinding()]
param([string] $LeanBin = "")

$ErrorActionPreference = "Stop"
$proofRoot = $PSScriptRoot
$buildDir = Join-Path $proofRoot ".build"
if (!$LeanBin) {
    $LeanBin = (Get-Command lean -ErrorAction Stop).Source
}
$version = & $LeanBin --version
if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.19\.0[,)]') {
    throw "This verification is pinned to Lean 4.19.0. Found: $version"
}
[System.IO.Directory]::CreateDirectory($buildDir) | Out-Null
$modules = @("Cylinder","Certificates","Distance","Separation","Upper","Threshold",
    "Rectangle","Chart","Criterion","Layout","Bands","PlainZero","PlainOne","JoinedOne",
    "JoinedTwo","CappedTwo","Small","ShortCases","FiniteTheorem","Main","Audit")
$previousPath = $env:LEAN_PATH
$previousTemp = $env:TEMP
$previousTmp = $env:TMP
$lines = [System.Collections.Generic.List[string]]::new()
$lines.Add([string]$version)
$proofName = "Cylinder.mutualVisibilityNumber_eq"
$expectedAxioms = @("Classical.choice","Quot.sound","propext")
$observedAxioms = $false
Push-Location -LiteralPath $buildDir
try {
    $env:LEAN_PATH = $buildDir
    $env:TEMP = $buildDir
    $env:TMP = $buildDir
    foreach ($m in $modules) {
        $source = Join-Path $proofRoot ($m + ".lean")
        $out = Join-Path $buildDir ($m + ".olean")
        $messages = @(& $LeanBin "--root=$proofRoot" -DwarningAsError=true -o $out $source 2>&1)
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $m. $($messages -join [Environment]::NewLine)" }
        $lines.Add("PASS $m")
        Write-Output ("PASS " + $m)
        foreach ($msg in $messages) {
            $lines.Add([string]$msg)
            if ([string]$msg -match ("^'" + [regex]::Escape($proofName) + "' depends on axioms: \[(.*)\]$")) {
                $actual = @(($Matches[1] -split ",") | ForEach-Object { $_.Trim() } | Sort-Object)
                if (Compare-Object $expectedAxioms $actual) { throw "Unexpected axioms: $msg" }
                $observedAxioms = $true
            }
        }
    }
    if (!$observedAxioms) { throw "Missing main-theorem axiom report" }
    $deep = @(& $LeanBin "--root=$proofRoot" --trust=0 -DwarningAsError=true (Join-Path $proofRoot "Audit.lean") 2>&1)
    if ($LASTEXITCODE -ne 0) { throw "Trust-level-zero check failed. $($deep -join [Environment]::NewLine)" }
    $lines.Add("PASS Audit --trust=0")
    foreach ($msg in $deep) { $lines.Add([string]$msg) }
    $lines.Add("All 21 source modules, negative controls and the axiom audit passed.")
    $logFile = Join-Path $proofRoot "verification.log"
    [System.IO.File]::WriteAllLines($logFile,$lines,[System.Text.UTF8Encoding]::new($false))
    Write-Output $lines[$lines.Count-1]
}
finally {
    Pop-Location
    $env:LEAN_PATH = $previousPath
    $env:TEMP = $previousTemp
    $env:TMP = $previousTmp
}
