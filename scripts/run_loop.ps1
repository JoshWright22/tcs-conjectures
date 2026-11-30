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
$maxParallel = 3   # Josh 11/29 "ignore pacing on this project this week"; firefighter still governs RAM (6 GB declared each)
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
$ffBroken = Join-Path $state "ff-broken.txt"
# Firefighter health (Josh 11/29: "we need to be very sure that firefighter doesnt break or when it does the agents
# can fix it"): rounds go through firefighter while it answers `status`; when it is missing, hangs or a repair agent
# marked it broken, rounds run directly (still at most two, still pace-gated) and the mark is re-tested every 30 min.
$script:ffCheckedAt = (Get-Date).AddHours(-1)
$script:ffLast = $false
function FFHealthy {
    # cached for 5 minutes: the loop wakes every 30 s and must not hammer firefighter (11/29 log spam)
    if (((Get-Date) - $script:ffCheckedAt).TotalMinutes -lt 5) { return $script:ffLast }
    $script:ffCheckedAt = Get-Date
    $script:ffLast = FFCheck
    return $script:ffLast
}
function FFCheck {
    if (-not (Test-Path $ff)) { return $false }
    if ((Test-Path $ffBroken) -and ((Get-Date) - (Get-Item $ffBroken).LastWriteTime).TotalMinutes -lt 30) { return $false }
    $p = Start-Process -FilePath $ff -ArgumentList 'status' -NoNewWindow -PassThru -RedirectStandardOutput (Join-Path $state "ff-status.txt") -RedirectStandardError (Join-Path $state "ff-status.err")
    $null = $p.Handle   # without the handle cached, ExitCode reads empty after WaitForExit (19:03 11/29)
    if (-not $p.WaitForExit(60000)) { try { $p.Kill() } catch {}; Say "firefighter status hung 60 s: running rounds directly"; return $false }
    if ($p.ExitCode -ne 0) { Say "firefighter status exit $($p.ExitCode): running rounds directly"; return $false }
    if (Test-Path $ffBroken) { Remove-Item $ffBroken -Force; Say "firefighter healthy again: rounds go through it" }
    return $true
}
function Repair($out) {
    # a repair agent (GPT, else Fable when the pace allows, else Gemini) looks at the failed round in the background
    Start-Process -FilePath "py" -ArgumentList @('-3.12', 'scripts\fixer.py', "`"$out`"") -WorkingDirectory $repo -WindowStyle Hidden `
        -RedirectStandardOutput (Join-Path $state "fixer-last.out") -RedirectStandardError (Join-Path $state "fixer-last.err") | Out-Null
    Say "repair agent started for $out (fixes.jsonl)"
}
function StartRound($useFF) {
    $id = Get-Date -Format "yyyyMMdd-HHmmss"
    $out = Join-Path $state "round-$id.out"
    $job = Start-Job -ArgumentList $repo, $ff, $out, $useFF, $id -ScriptBlock {
        param($repo, $ff, $out, $useFF, $id)
        Set-Location $repo
        $t0 = Get-Date
        if ($useFF) {
            # firefighter thread 11/29 (01704da5): declare the 12 GB peak so two rounds never grow to 24 GB together;
            # --request-id so a retry never queues a second copy; --evict never (Lean rounds can't checkpoint)
            & $ff run --minutes 180 --ram 6 --request-id "tcs-round-$id" --name "tcs-conjectures round" --project lean-conjectures --evict never --bid 2 -- py -3.12 scripts\round.py *>&1 | Out-File -Encoding utf8 $out
        } else {
            & py -3.12 scripts\round.py *>&1 | Out-File -Encoding utf8 $out
        }
        # When firefighter gave no round (refused, or Defender killed its client and with it the round), the main loop
        # sees no result, starts a repair agent, and the next FFHealthy check decides between firefighter and ONE
        # direct round. Never two direct rounds: two ungoverned 12 GB Lean builds beside the human (firefighter thread).
        $res = (Get-Content $out -Encoding utf8 | Where-Object { $_ -match '^ROUND RESULT ' } | Select-Object -Last 1) -replace '^ROUND RESULT ', ''
        @{ res = $res; minutes = [math]::Round(((Get-Date) - $t0).TotalMinutes, 1); started = $t0.ToString('yyyy-MM-dd HH:mm'); out = $out; ff = $useFF }
    }
    Say "round started ($out)"
    return $job
}

$jobs = @()
$idle = 0
$scoutTry = (Get-Date).AddHours(-1)
$script:progressAt = Get-Date
$scoutProc = $null
# Scout (Josh 11/29: "keep working with fable to find something keep looking online for better ways or ideas"):
# every 30 min the loop offers scout.py a turn; it runs Fable at most every 6 h and only when the pace allows
function MaybeScout {
    if (((Get-Date) - $script:scoutTry).TotalMinutes -lt 30) { return }
    if ($script:scoutProc -and -not $script:scoutProc.HasExited) { return }
    $script:scoutTry = Get-Date
    $script:scoutProc = Start-Process -FilePath "py" -ArgumentList @('-3.12', 'scripts\scout.py') -WorkingDirectory $repo -WindowStyle Hidden -PassThru `
        -RedirectStandardOutput (Join-Path $state "scout-last.out") -RedirectStandardError (Join-Path $state "scout-last.err")
}
function Running { @($jobs | Where-Object { $_.State -eq 'Running' }).Count }
while ((LoopOn) -and (((Get-Date) - $started).TotalMinutes -lt 180)) {
    CheckWatchdog
    MaybeScout
    # README progress at least hourly (Josh 11/29: "update readme regularly so I can look at progress")
    if (((Get-Date) - $script:progressAt).TotalMinutes -ge 60) {
        $script:progressAt = Get-Date
        & py -3.12 scripts\site_gen.py --commit *>&1 | Out-File -Append -Encoding utf8 $log
    }
    # collect finished rounds
    foreach ($j in @($jobs | Where-Object { $_.State -ne 'Running' })) {
        $r = Receive-Job $j -ErrorAction SilentlyContinue | Select-Object -Last 1
        Remove-Job $j -Force -ErrorAction SilentlyContinue
        $jobs = @($jobs | Where-Object { $_.Id -ne $j.Id })
        $line = @{ when = (Get-Date -Format 'yyyy-MM-dd HH:mm'); started = $r.started; minutes = $r.minutes; result = $r.res; out = $r.out } | ConvertTo-Json -Compress
        Add-Content -Encoding utf8 $reports $line
        Say "round finished: $line"
        # no result line = a crash or a firefighter fault: a repair agent looks at it
        if (-not $r.res) { Repair $r.out }
        # a round that did nothing (nothing queued, a crash) is no round: five quick ones in a row end this run
        if (-not $r.res -or $r.res -match '"idle"' -or $r.minutes -lt 3) { $idle++ } else { $idle = 0 }
    }
    if ($idle -ge 5) { Say "5 empty or crashed rounds in a row: ending this run"; break }
    $useFF = FFHealthy
    $cap = if ($useFF) { $maxParallel } else { 1 }   # firefighter down: one direct round at most
    if (-not $useFF -and @($jobs | Where-Object { $_.State -eq 'Running' }).Count -gt 0) { $cap = 0 }
    if ((Running) -lt $cap) {
        $jobs += StartRound $useFF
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
