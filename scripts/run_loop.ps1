# The tcs-conjectures loop (Josh 11/29: "setup an automatic usage thing similar to my app bot that works on a public repo").
# Modeled on Claude-General\_Tools\run_apply_auto.ps1. Task "TcsConjecturesLoop" (hidden through run_hidden.vbs)
# checks every 5 minutes and restarts this script if it ended; the script stops starting rounds after 3 h and ends
# itself before the task's 6 h limit. Each round is scripts/round.py, queued through firefighter; up to two rounds run
# at once (Josh 11/29: "make sure we are spinning up agents in paralell if we have usage to spare"). Each round decides
# for itself whether Claude (Fable 5.2) may join: pace.py --lean, plus a Claude lease, so the weekly pace is never
# passed; GPT and Gemini don't count against it, so a round without Claude still runs.
# On/off: %LOCALAPPDATA%\crosscheck\loop.txt ("off" stops it after the rounds in progress).
# Log: %LOCALAPPDATA%\crosscheck\loop.log · one JSON line per round: %LOCALAPPDATA%\crosscheck\rounds.jsonl
$repo = Split-Path $PSScriptRoot -Parent
$state = Join-Path $env:LOCALAPPDATA "crosscheck"
New-Item -ItemType Directory -Force $state | Out-Null
$log = Join-Path $state "loop.log"
$flag = Join-Path $state "loop.txt"
$reports = Join-Path $state "rounds.jsonl"
$maxParallel = 2   # 32 GB RAM: a Mathlib-importing Lean process peaks at 4-12 GB
function LoopOn { -not ((Test-Path $flag) -and (Get-Content $flag -Raw).Trim() -eq "off") }
function Say($m) { "$(Get-Date -Format 'yyyy-MM-dd HH:mm') $m" | Out-File -Append -Encoding utf8 $log }
Set-Location $repo
$env:CLAUDE_CONFIG_DIR = Join-Path $env:USERPROFILE ".claude-real"   # the hub account
$env:DISPATCH_HOOKS_OFF = "1"   # headless sessions never pop up on Josh's board
$env:PYTHONIOENCODING = "utf-8"
$env:PATH = (Join-Path $env:USERPROFILE ".elan\bin") + ";" + $env:PATH

# One loop at a time (the apply loop's 11/9 lesson: two copies fighting over one log wrote 1,793 empty reports)
if (-not $env:TCS_LOOP_CHILD) {
    $loopMutex = New-Object System.Threading.Mutex($false, "Global\TcsConjecturesLoop")
    $mine = $false
    try { $mine = $loopMutex.WaitOne(0) } catch [System.Threading.AbandonedMutexException] { $mine = $true }
    if (-not $mine) { exit }
    $env:TCS_LOOP_CHILD = "1"
}
$started = if ($env:TCS_LOOP_STARTED) { [datetime]$env:TCS_LOOP_STARTED } else { Get-Date }
$env:TCS_LOOP_STARTED = $started.ToString("o")
function Stamp { (Get-FileHash $PSCommandPath -Algorithm SHA1).Hash }
$codeAtStart = Stamp
$procStart = Get-Date

# The watchdog task checks this loop every 10 minutes; this loop checks the watchdog in turn
function CheckWatchdog {
    $q = schtasks /query /tn TcsConjecturesWatch /fo csv /nh 2>$null
    if ("$q" -match 'Disabled') { schtasks /change /tn TcsConjecturesWatch /enable | Out-Null; Say "watchdog was disabled: enabled it" }
    $w = Join-Path $state "watch.json"
    if ((Test-Path $w) -and ((Get-Date) - (Get-Item $w).LastWriteTime).TotalMinutes -gt 30) {
        Say "watchdog hasn't checked in for 30+ min: started it"; schtasks /run /tn TcsConjecturesWatch | Out-Null
    }
}

$ff = Join-Path $env:LOCALAPPDATA "Programs\firefighter\firefighter.exe"
function StartRound {
    $id = Get-Date -Format "HHmmss"
    $out = Join-Path $state "round-$id.out"
    $job = Start-Job -ArgumentList $repo, $ff, $out -ScriptBlock {
        param($repo, $ff, $out)
        Set-Location $repo
        $t0 = Get-Date
        if (Test-Path $ff) {
            & $ff run --minutes 180 --name "tcs-conjectures round" --project lean-conjectures --evict never --bid 2 -- py -3.12 scripts\round.py *>&1 | Out-File -Encoding utf8 $out
        } else {
            & py -3.12 scripts\round.py *>&1 | Out-File -Encoding utf8 $out
        }
        $res = (Get-Content $out -Encoding utf8 | Where-Object { $_ -match '^ROUND RESULT ' } | Select-Object -Last 1) -replace '^ROUND RESULT ', ''
        @{ res = $res; minutes = [math]::Round(((Get-Date) - $t0).TotalMinutes, 1); started = $t0.ToString('yyyy-MM-dd HH:mm'); out = $out }
    }
    Say "round started ($out)"
    return $job
}

$jobs = @()
$idle = 0
function Running { @($jobs | Where-Object { $_.State -eq 'Running' }).Count }
while ((LoopOn) -and (((Get-Date) - $started).TotalMinutes -lt 180)) {
    CheckWatchdog
    # collect finished rounds
    foreach ($j in @($jobs | Where-Object { $_.State -ne 'Running' })) {
        $r = Receive-Job $j -ErrorAction SilentlyContinue | Select-Object -Last 1
        Remove-Job $j -Force -ErrorAction SilentlyContinue
        $jobs = @($jobs | Where-Object { $_.Id -ne $j.Id })
        $line = @{ when = (Get-Date -Format 'yyyy-MM-dd HH:mm'); started = $r.started; minutes = $r.minutes; result = $r.res; out = $r.out } | ConvertTo-Json -Compress
        Add-Content -Encoding utf8 $reports $line
        Say "round finished: $line"
        # a round that did nothing (nothing queued, a crash) is no round: five quick ones in a row end this run
        if (-not $r.res -or $r.res -match '"idle"' -or $r.minutes -lt 3) { $idle++ } else { $idle = 0 }
    }
    if ($idle -ge 5) { Say "5 empty or crashed rounds in a row: ending this run"; break }
    if ((Running) -lt $maxParallel) {
        $jobs += StartRound
        Start-Sleep 90   # stagger: the second round picks the next row after the first marked its own
        continue
    }
    if ($idle -gt 0) { Start-Sleep 60 }
    Start-Sleep 30
    if (((Get-Date) - $procStart).TotalMinutes -ge 30 -and (Stamp) -ne $codeAtStart -and (Running) -eq 0) {
        Say "run_loop.ps1 changed: restarting on it"
        & powershell.exe -NoProfile -ExecutionPolicy Bypass -File $PSCommandPath
        exit
    }
}
# let the rounds in progress finish (the mutex keeps a second loop from starting meanwhile)
if ($jobs) { Wait-Job $jobs -Timeout (150 * 60) | Out-Null }
foreach ($j in $jobs) {
    $r = Receive-Job $j -ErrorAction SilentlyContinue | Select-Object -Last 1
    if ($r) { Add-Content -Encoding utf8 $reports (@{ when = (Get-Date -Format 'yyyy-MM-dd HH:mm'); started = $r.started; minutes = $r.minutes; result = $r.res; out = $r.out } | ConvertTo-Json -Compress) }
}
Say "loop run ended"
