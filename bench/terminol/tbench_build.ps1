param(
    [string]$Root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path,
    [string]$Log = '',
    [string[]]$Targets = @('bench/tbench.exe'),
    [string]$BuildDir = '_build_tbench'
)
$ErrorActionPreference = 'Stop'
if (-not $Log) { $Log = Join-Path $Root 'scratch/terminol/build.log' }
$Log = [System.IO.Path]::GetFullPath($Log)
New-Item -ItemType Directory -Force -Path (Split-Path -Parent $Log) | Out-Null
Get-Command dune -ErrorAction Stop | Out-Null
$previousDesktop = $env:OL_DESKTOP
Push-Location (Join-Path $Root 'runtime')
try {
    $env:OL_DESKTOP = '1'
    & dune build --profile release --build-dir $BuildDir -j2 @Targets *> $Log
    $buildExit = $LASTEXITCODE
} finally {
    $env:OL_DESKTOP = $previousDesktop
    Pop-Location
}
exit $buildExit
