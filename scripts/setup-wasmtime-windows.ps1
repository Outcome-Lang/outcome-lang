param([string]$Destination = (Join-Path $PSScriptRoot '../.ol-cache/wasmtime-windows'))
$ErrorActionPreference = 'Stop'
$version = '48.0.12'
$name = "wasmtime-v$version-x86_64-windows-c-api"
$checksum = '80895ddec6efef0d59efb3ea0cb5faac0d726d3c48f7e7fe800d0820bfbbfbdd'
New-Item -ItemType Directory -Force -Path $Destination | Out-Null
$Destination = (Resolve-Path -LiteralPath $Destination).Path
$archive = Join-Path $Destination "$name.zip"
if (-not (Test-Path -LiteralPath $archive)) {
    Invoke-WebRequest -UseBasicParsing "https://github.com/bytecodealliance/wasmtime/releases/download/v$version/$name.zip" -OutFile $archive
}
if ((Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash -ne $checksum) {
    throw "Wasmtime archive checksum mismatch: $archive"
}
$directory = Join-Path $Destination $name
if (-not (Test-Path -LiteralPath (Join-Path $directory 'include/wasmtime.h'))) {
    Expand-Archive -LiteralPath $archive -DestinationPath $Destination -Force
}
$dll = Join-Path $directory 'lib/wasmtime.dll'
$library = Join-Path $directory 'lib/libwasmtime.dll.a'
if (-not (Test-Path -LiteralPath $library)) {
    # Wasmtime ships an MSVC import library. Generate the equivalent MinGW
    # import archive from the verified DLL's exports for OCaml/flexlink.
    $exports = & x86_64-w64-mingw32-objdump -p $dll
    if ($LASTEXITCODE -ne 0) { throw 'Reading Wasmtime DLL exports failed' }
    $names = @()
    $table = $false
    foreach ($line in $exports) {
        if ($line -match '^\[Ordinal/Name Pointer\] Table') { $table = $true; continue }
        if ($table -and $line -match '^\s*\[\s*\d+\].*\s((?:wasm|wasmtime|wasi)_\w+)\s*$') {
            $names += $Matches[1]
        }
    }
    if ($names -notcontains 'wasmtime_module_new') { throw 'Wasmtime export table was not recognized' }
    $definition = Join-Path $directory 'lib/wasmtime.def'
    [IO.File]::WriteAllText($definition, "LIBRARY wasmtime.dll`nEXPORTS`n" + ($names -join "`n") + "`n", [Text.Encoding]::ASCII)
    & x86_64-w64-mingw32-dlltool -d $definition -D wasmtime.dll -l $library
    if ($LASTEXITCODE -ne 0) { throw 'Creating the Wasmtime import library failed' }
}
Write-Output $directory
