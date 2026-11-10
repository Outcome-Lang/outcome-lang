param(
    [int]$Repeats = 3,
    [string[]]$Scenes = @('settings','library'),
    [string[]]$Backends = @('webview2','native','nativegen'),
    [int]$WarmupSeconds = 8,
    [int]$Samples = 12,
    [string]$OutputName = 'results'
)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '../../..')).Path
$work = Join-Path $repo 'scratch/cadence-renderer-bench'
$bin = Join-Path $work 'src/runtime/_build_bench/default/desktop/ol_desktop.exe'
$out = Join-Path $work $OutputName
New-Item -ItemType Directory -Force -Path $out | Out-Null
$env:PATH = (Join-Path $env:LOCALAPPDATA 'opam/ol/bin') + ';' + (Join-Path $env:LOCALAPPDATA 'opam/.cygwin/root/usr/x86_64-w64-mingw32/sys-root/mingw/bin') + ';' + $env:PATH
$env:CADENCE_RENDER_BENCH = '1'
$env:OL_DESKTOP_BACKGROUND = '1'
foreach ($name in @('OL_NATIVE','OL_NATIVE_TRACE','OL_NATIVE_DUMP','OL_NATIVE_PNG','OL_NATIVE_DLIST','OL_FAST','OLR_FAST','OLR_PROFILE','OLR_GC_PROFILE','GIR_MEMO_PROFILE')) { Remove-Item -LiteralPath ('Env:'+$name) -ErrorAction SilentlyContinue }

function Process-Tree([System.Diagnostics.Process]$Root) {
    $snapshot = @(Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId,CreationDate,Name)
    $map = @{}
    foreach ($entry in $snapshot) { $map[[int]$entry.ProcessId] = $entry }
    $ids = [System.Collections.Generic.HashSet[int]]::new()
    [void]$ids.Add($Root.Id)
    do {
        $changed = $false
        foreach ($entry in $snapshot) {
            $parent = $map[[int]$entry.ParentProcessId]
            if ($parent -and $ids.Contains([int]$entry.ParentProcessId) -and
                $entry.CreationDate -ge $parent.CreationDate -and $ids.Add([int]$entry.ProcessId)) { $changed = $true }
        }
    } while ($changed)
    @($snapshot | Where-Object { $ids.Contains([int]$_.ProcessId) })
}
function Measure-Tree($Members) {
    $items = @($Members | ForEach-Object {
        $live = Get-Process -Id $_.ProcessId -ErrorAction SilentlyContinue
        if ($live -and [math]::Abs(($live.StartTime - $_.CreationDate).TotalSeconds) -lt 1) {
            [pscustomobject]@{name=$_.Name;pid=$_.ProcessId;workingSet=$live.WorkingSet64;privateBytes=$live.PrivateMemorySize64;cpuMs=$live.TotalProcessorTime.TotalMilliseconds}
        }
    })
    [pscustomobject]@{time=[System.Diagnostics.Stopwatch]::GetTimestamp();workingSet=($items | Measure-Object workingSet -Sum).Sum;privateBytes=($items | Measure-Object privateBytes -Sum).Sum;cpuMs=($items | Measure-Object cpuMs -Sum).Sum;processes=$items}
}
function Median($Values) {
    $sorted = @($Values | Sort-Object)
    if ($sorted.Count % 2) { $sorted[[int][math]::Floor($sorted.Count/2)] }
    else { ($sorted[$sorted.Count/2-1]+$sorted[$sorted.Count/2])/2 }
}
$results = @()
foreach ($scene in $Scenes) {
    for ($round = 0; $round -lt $Repeats; $round++) {
        # Rotate execution order to reduce time/order bias.
        for ($b = 0; $b -lt $Backends.Count; $b++) {
            $backend = $Backends[($round+$b)%$Backends.Count]
            $label = $scene + '-' + $backend + '-' + $round
            $stdout = Join-Path $out ($label+'.stdout.log')
            $stderr = Join-Path $out ($label+'.stderr.log')
            $data = Join-Path $out ($label+'-data')
            if (Test-Path -LiteralPath $data) { throw ('Use a fresh -OutputName; this run already has data: '+$label) }
            # This older host otherwise shares a WebView2 profile by executable
            # name, independently of --data. Explicitly isolate the browser too.
            $env:WEBVIEW2_USER_DATA_FOLDER = Join-Path $data 'webview2'
            $arguments = @(('"'+(Join-Path $work ('fixtures/'+$scene+'.olapp'))+'"'),'--data',('"'+$data+'"'))
            if ($backend -ne 'webview2') { $arguments += '--native' }
            $env:OL_GEN = if ($backend -eq 'nativegen') { '1' } else { '0' }
            $env:OLR_GEN = if ($backend -eq 'nativegen') { '1' } else { '0' }
            $clock = [System.Diagnostics.Stopwatch]::StartNew()
            $process = Start-Process -FilePath $bin -ArgumentList $arguments -WindowStyle Hidden -RedirectStandardOutput $stdout -RedirectStandardError $stderr -PassThru
            try {
                $ready = $false
                while ($clock.Elapsed.TotalSeconds -lt 120) {
                    if ($process.HasExited) { throw ($label+' exited: '+(Get-Content $stderr -Raw)) }
                    if (Select-String -LiteralPath $stdout -SimpleMatch 'CADENCE_BENCH_READY' -Quiet) { $ready = $true; break }
                    Start-Sleep -Milliseconds 200
                }
                if (-not $ready) { throw ($label+' did not render within 120 seconds.') }
                if ($backend -eq 'webview2' -and -not (Test-Path -LiteralPath $env:WEBVIEW2_USER_DATA_FOLDER)) {
                    throw 'WebView2 did not create its isolated profile.'
                }
                $readyMs = $clock.Elapsed.TotalMilliseconds
                Start-Sleep -Seconds $WarmupSeconds
                $members = Process-Tree $process
                $observations = @()
                for ($s = 0; $s -lt $Samples; $s++) {
                    if ($process.HasExited) { throw ($label+' exited during sampling.') }
                    $observations += Measure-Tree $members
                    Start-Sleep -Milliseconds 500
                }
                $last = $observations[-1]
                $sampleSeconds = ($last.time-$observations[0].time)/[System.Diagnostics.Stopwatch]::Frequency
                $result = [pscustomobject]@{
                    scene=$scene;backend=$backend;round=$round
                    readyProxyMs=[math]::Round($readyMs,2)
                    workingSetMiB=[math]::Round((Median ($observations | ForEach-Object workingSet))/1MB,2)
                    privateBytesMiB=[math]::Round((Median ($observations | ForEach-Object privateBytes))/1MB,2)
                    idleCpuPercentOfOneCore=[math]::Round(($last.cpuMs-$observations[0].cpuMs)/($sampleSeconds*10),2)
                    processCount=$last.processes.Count
                    samples=$observations
                }
                $results += $result
                $results | ConvertTo-Json -Depth 7 | Set-Content -LiteralPath (Join-Path $out 'results.json') -Encoding UTF8
                Write-Output ($label+': '+$result.workingSetMiB+' MiB WS, '+$result.privateBytesMiB+' MiB private, '+$result.idleCpuPercentOfOneCore+'% CPU of one core')
            } finally {
                # Only this launched instance; no input or operations on other apps.
                $process.Refresh()
                if (-not $process.HasExited) {
                    [void]$process.CloseMainWindow()
                    if (-not $process.WaitForExit(5000)) { $process.Kill(); $process.WaitForExit() }
                }
            }
        }
    }
}
$results | Select-Object scene,backend,round,workingSetMiB,privateBytesMiB,idleCpuPercentOfOneCore,processCount,readyProxyMs | Export-Csv -NoTypeInformation -LiteralPath (Join-Path $out 'summary.csv')
