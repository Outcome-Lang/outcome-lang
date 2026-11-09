param([string]$Data, [string]$OutputFile)
$ErrorActionPreference = 'Stop'
if (-not $Data) {
    $current = Join-Path $env:LOCALAPPDATA 'Spoltify'
    $legacy = Join-Path $env:LOCALAPPDATA 'Cadence'
    $Data = if ($env:SPOLTIFY_DATA) { $env:SPOLTIFY_DATA } elseif ($env:CADENCE_DATA) { $env:CADENCE_DATA } elseif (-not (Test-Path -LiteralPath $current) -and (Test-Path -LiteralPath $legacy -PathType Container)) { $legacy } else { $current }
}
$manifest = Get-Content -LiteralPath (Join-Path $Data 'processes.json') | ConvertFrom-Json
$processes = @(Get-CimInstance Win32_Process | Select-Object ProcessId,ParentProcessId,Name,CreationDate)
$byId = @{}
foreach ($process in $processes) { $byId[[int]$process.ProcessId] = $process }
$root = $byId[[int]$manifest.launcher]
if (-not $root -or $root.Name -notin @('python.exe','pythonw.exe')) {
    throw 'Spoltify is not running. Start it using Start-Spoltify.cmd before measuring.'
}
$ids = [System.Collections.Generic.HashSet[int]]::new()
[void]$ids.Add([int]$manifest.launcher)
do {
    $changed = $false
    foreach ($process in $processes) {
        # Windows reuses PIDs. A child created before this incarnation of its
        # apparent parent belongs to a previous process, not to Spoltify.
        $parent = $byId[[int]$process.ParentProcessId]
        if ($ids.Contains([int]$process.ParentProcessId) -and $parent -and
            $process.CreationDate -ge $parent.CreationDate -and
            $ids.Add([int]$process.ProcessId)) { $changed = $true }
    }
} while ($changed)
function Measure-Group($Label, $Processes) {
    $rows = @($Processes | ForEach-Object {
        $live = Get-Process -Id $_.ProcessId -ErrorAction SilentlyContinue
        if ($live) { [pscustomobject]@{name=$_.Name;pid=$_.ProcessId;workingSetMiB=[math]::Round($live.WorkingSet64/1MB,2);privateBytesMiB=[math]::Round($live.PrivateMemorySize64/1MB,2)} }
    })
    [pscustomobject]@{label=$Label;processCount=$rows.Count;workingSetMiB=[math]::Round(($rows | Measure-Object workingSetMiB -Sum).Sum,2);privateBytesMiB=[math]::Round(($rows | Measure-Object privateBytesMiB -Sum).Sum,2);processes=$rows}
}
$result = [pscustomobject]@{
    measuredAt=(Get-Date).ToString('o')
    note='Working sets may double-count shared pages. Private bytes measure committed private memory. Compare equivalent playback states.'
    spoltify=(Measure-Group 'Spoltify including launcher, WebView2 and owned Soloist' @($processes | Where-Object { $ids.Contains([int]$_.ProcessId) }))
    spotify=(Measure-Group 'Spotify desktop processes' @($processes | Where-Object Name -EQ 'Spotify.exe'))
}
$json = $result | ConvertTo-Json -Depth 5
if ($OutputFile) { [System.IO.File]::WriteAllText($OutputFile, $json) }
$json
