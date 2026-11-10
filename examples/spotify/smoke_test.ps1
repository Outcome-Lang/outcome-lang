param([switch]$MeasureMemory, [string]$DistPath)
$ErrorActionPreference = 'Stop'
$dist = if ($DistPath) { (Resolve-Path -LiteralPath $DistPath).Path } else { Join-Path $PSScriptRoot 'dist' }
$data = Join-Path $PSScriptRoot ('preview/smoke-' + [Guid]::NewGuid().ToString('N'))
$pythonw = Join-Path (Split-Path (Get-Command python).Source) 'pythonw.exe'
$launch = Join-Path $dist 'launch.py'
$launcher = Start-Process -FilePath $pythonw -ArgumentList @(('"'+$launch+'"'),'--data',('"'+$data+'"'),'--no-player') -WindowStyle Hidden -PassThru
$manifestPath = Join-Path $data 'processes.json'
try {
    $ready = $false
    for ($attempt = 0; $attempt -lt 20; $attempt++) {
        Start-Sleep -Milliseconds 500
        $statePath = Join-Path $data 'ui/state.olstate'
        if (Test-Path -LiteralPath $statePath) {
            $state = Get-Content -LiteralPath $statePath -Raw
            if ($state.Contains('Uncaught ')) { throw 'JavaScript initialization failed; inspect the isolated state file.' }
            if ($state.Contains('Connect your library in Settings to get started.') -and -not $state.Contains('(#3:raw (z ')) {
                $ready = $true
                break
            }
        }
        if ($launcher.HasExited) { throw 'The test launcher exited before initialization.' }
    }
    if (-not $ready) { throw 'The native renderer did not consume its initial adapter response.' }
    Write-Output 'Native smoke test passed: browser bridge initialized, adapter reply consumed, no JavaScript initialization error.'
    if ($MeasureMemory) {
        Start-Sleep -Seconds 3
        & (Join-Path $PSScriptRoot 'measure_memory.ps1') -Data $data -OutputFile (Join-Path $PSScriptRoot 'preview/memory-idle.json')
    }
} finally {
    if (Test-Path -LiteralPath $manifestPath) {
        $manifest = Get-Content -LiteralPath $manifestPath | ConvertFrom-Json
        if ($manifest.launcher -eq $launcher.Id) {
            $app = Get-Process -Id $manifest.app -ErrorAction SilentlyContinue
            if ($app -and $app.Path -eq (Join-Path $dist 'Spoltify.exe')) { Stop-Process -Id $app.Id }
        }
    }
    if (-not $launcher.WaitForExit(5000)) { Stop-Process -Id $launcher.Id }
}
