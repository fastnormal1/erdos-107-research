# Compiles the modules of mkbuild.py in order: HXCore, then the leaves (up to $Par at a time), then All.
# Each run is watched: killed above $MaxGB of working set. Log: build.log in the build dir.
param($Dir, $Par = 2, $MaxGB = 7.5)
$L = 'D:\lean\elan\toolchains\leanprover--lean4---v4.33.1\bin\lean.exe'
$env:LEAN_PATH = $Dir
$mods = Get-Content (Join-Path $Dir 'modules.txt') | Where-Object { $_ }
$log = Join-Path $Dir 'build.log'
function Start-Mod($m) {
  $a = @('-R', $Dir, '-o', (Join-Path $Dir "$m.olean"), (Join-Path $Dir "$m.lean"))
  $p = Start-Process -FilePath $L -ArgumentList $a -RedirectStandardOutput (Join-Path $Dir "$m.out") `
    -RedirectStandardError (Join-Path $Dir "$m.err") -PassThru -NoNewWindow
  [pscustomobject]@{ m = $m; p = $p; sw = [Diagnostics.Stopwatch]::StartNew(); peak = 0 }
}
function Wait-Mods($run, $limit) {
  while (@($run | Where-Object { -not $_.p.HasExited }).Count -ge $limit) {
    Start-Sleep -Milliseconds 500
    foreach ($r in $run) {
      if ($r.p.HasExited) { continue }
      try { $r.p.Refresh(); $ws = $r.p.WorkingSet64; if ($ws -gt $r.peak) { $r.peak = $ws } } catch { $ws = 0 }
      if ($ws -gt $MaxGB * 1GB) { $r.p.Kill(); $r | Add-Member killed $true -Force; Add-Content $log "$($r.m) KILLED at $([math]::Round($ws/1GB,2)) GB" }
    }
  }
}
function Report($r) {
  $e = (Get-Content (Join-Path $Dir "$($r.m).out") -Raw) + (Get-Content (Join-Path $Dir "$($r.m).err") -Raw)
  $err = if ($r.killed) { 'NOT BUILT (killed)' } elseif ($e -match 'error') { 'ERRORS' } else { 'ok' }
  Add-Content $log "$($r.m) $err wall $([math]::Round($r.sw.Elapsed.TotalSeconds)) s peak $([math]::Round($r.peak/1GB,2)) GB"
}
Set-Content $log "start $(Get-Date -Format s)"
$first = Start-Mod $mods[0]; Wait-Mods @($first) 1; $first.p.WaitForExit(); Report $first
$run = @()
foreach ($m in $mods[1..($mods.Count - 2)]) {
  Wait-Mods $run $Par
  foreach ($r in @($run | Where-Object { $_.p.HasExited -and -not $_.done })) { Report $r; $r | Add-Member done $true }
  $run += Start-Mod $m
}
Wait-Mods $run 1
foreach ($r in $run) { $r.p.WaitForExit(); if (-not $r.done) { Report $r } }
$last = Start-Mod $mods[-1]; Wait-Mods @($last) 1; $last.p.WaitForExit(); Report $last
Add-Content $log "end $(Get-Date -Format s)"
Get-Content $log
