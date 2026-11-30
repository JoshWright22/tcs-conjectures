# Watchdog for the tcs-conjectures loop (task TcsConjecturesWatch, every 10 min). If the loop is switched on but
# its task is disabled, or the loop log hasn't moved for 45 minutes while no loop is running, it starts the loop.
$state = Join-Path $env:LOCALAPPDATA "crosscheck"
New-Item -ItemType Directory -Force $state | Out-Null
$flag = Join-Path $state "loop.txt"
$log = Join-Path $state "loop.log"
$wlog = Join-Path $state "watch.log"
@{ t = (Get-Date -Format o) } | ConvertTo-Json -Compress | Out-File -Encoding utf8 (Join-Path $state "watch.json")
if ((Test-Path $flag) -and (Get-Content $flag -Raw).Trim() -eq "off") { exit }
$q = schtasks /query /tn TcsConjecturesLoop /fo csv /nh 2>$null
if ("$q" -match 'Disabled') {
    schtasks /change /tn TcsConjecturesLoop /enable | Out-Null
    Add-Content -Encoding utf8 $wlog "$(Get-Date -Format 'yyyy-MM-dd HH:mm') loop task was disabled while the loop is on: enabled it"
}
$m = $null
try { $m = [System.Threading.Mutex]::OpenExisting("Global\TcsConjecturesLoop") } catch {}
$stale = -not (Test-Path $log) -or ((Get-Date) - (Get-Item $log).LastWriteTime).TotalMinutes -gt 45
if (-not $m -and $stale) {
    schtasks /run /tn TcsConjecturesLoop | Out-Null
    Add-Content -Encoding utf8 $wlog "$(Get-Date -Format 'yyyy-MM-dd HH:mm') no loop running and log quiet 45+ min: started it"
}
