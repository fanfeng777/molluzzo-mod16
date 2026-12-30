param(
    [string]$Lean = 'lean',
    [string]$BuildDir = (Join-Path $PSScriptRoot '.build')
)
$ErrorActionPreference = 'Stop'
$oldSearch = $env:LEAN_PATH
[void][IO.Directory]::CreateDirectory($BuildDir)
$build = (Resolve-Path -LiteralPath $BuildDir).Path
$clock = [Diagnostics.Stopwatch]::StartNew()
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_PATH = $build
    & $Lean --version
    if ($LASTEXITCODE -ne 0) {throw 'Lean executable unavailable'}
    $order = @('Counting','Definition','Second','Formula','Ends','EndCount','PrefixRelation','PeriodLower','ShortDelay','Packed','Checks','Criterion','Records','Molluzzo16','Reductions','Results','Conclusions','Summation','Audit')
    foreach ($mod in $order) {
        Write-Output ("Checking {0}.lean" -f $mod)
        & $Lean -DwarningAsError=true -o (Join-Path $build ($mod+'.olean')) ($mod+'.lean')
        if ($LASTEXITCODE -ne 0) {throw ('Rejected module '+$mod)}
    }
    Write-Output 'Rechecking the proof declarations from a fresh Std environment'
    $replayed = & $Lean -DwarningAsError=true --run ReplayProject.lean 2>&1
    $replayExit = $LASTEXITCODE
    $replayed | ForEach-Object {Write-Output $_.ToString()}
    if ($replayExit -ne 0 -or ($replayed -match 'PANIC|error:|warning:|uncaught exception')) {throw 'Replay validation failed'}
    $clock.Stop()
    Write-Output ("Elapsed seconds {0}" -f [Math]::Round($clock.Elapsed.TotalSeconds,1))
    Write-Output 'PASS'
} finally {
    $env:LEAN_PATH = $oldSearch
    Pop-Location
}
