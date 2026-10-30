param([Parameter(Mandatory=$true)][string]$Root,[Parameter(Mandatory=$true)][string]$Log,[string[]]$Targets=@('bin/ol.exe'),[string]$BuildDir='_build_tbench')
Set-Location (Join-Path $Root 'runtime')
$env:PATH='C:\Users\dagga\AppData\Local\opam\olfl5\bin;C:\Users\dagga\AppData\Local\opam\.cygwin\root\usr\x86_64-w64-mingw32\sys-root\mingw\bin;C:\Users\dagga\AppData\Local\opam\.cygwin\root\bin;'+$env:PATH
$env:OPAM_SWITCH_PREFIX='C:\Users\dagga\AppData\Local\opam\olfl5'
$env:OL_DESKTOP='1'
dune build --profile release --build-dir $BuildDir -j2 @Targets *> $Log
exit $LASTEXITCODE
