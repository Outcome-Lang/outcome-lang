param([string]$SwitchPrefix = $env:OPAM_SWITCH_PREFIX, [switch]$SkipRuntime, [string]$DistPath)
$ErrorActionPreference = 'Stop'
$repo = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
if (-not $SwitchPrefix) { $SwitchPrefix = Join-Path $env:LOCALAPPDATA 'opam/ol' }
$opamBase = Split-Path $SwitchPrefix
$mingw = Join-Path $opamBase '.cygwin/root/usr/x86_64-w64-mingw32/sys-root/mingw/bin'
$cygwin = Join-Path $opamBase '.cygwin/root/bin'
$env:PATH = (Join-Path $SwitchPrefix 'bin') + ';' + $mingw + ';' + $cygwin + ';' + $env:PATH
$env:OPAM_SWITCH_PREFIX = $SwitchPrefix
$env:OL_DESKTOP = '1'
$python = (Get-Command python -ErrorAction Stop).Source
$dist = if ($DistPath) { [System.IO.Path]::GetFullPath($DistPath) } else { Join-Path $PSScriptRoot 'dist' }
New-Item -ItemType Directory -Force -Path $dist | Out-Null
if (-not $SkipRuntime) {
    Push-Location (Join-Path $repo 'runtime')
    try {
        # Windows PowerShell treats redirected native stderr as ErrorRecords;
        # compiler warnings must not abort a successful native build.
        $nativePreference = $ErrorActionPreference
        $ErrorActionPreference = 'Continue'
        try {
            & dune build --profile release --build-dir _build_cadence -j2 bin/ol.exe desktop/ol_desktop.exe
            $nativeExit = $LASTEXITCODE
        } finally { $ErrorActionPreference = $nativePreference }
        if ($nativeExit -ne 0) { throw 'Native runtime build failed.' }
    } finally { Pop-Location }
}
foreach ($file in @('bridge.py','launch.py','soloist_install.py')) { Copy-Item -LiteralPath (Join-Path $PSScriptRoot $file) -Destination $dist -Force }
$adapter = '"' + $python.Replace('\','/') + '" "' + (Join-Path $dist 'bridge.py').Replace('\','/') + '"'
$literal = ConvertTo-Json $adapter -Compress
[System.IO.File]::WriteAllText((Join-Path $PSScriptRoot 'runtime_config.ol'), ('fn adapter_command() = ' + $literal + '.'))
$compiler = Join-Path $repo 'runtime/_build_cadence/default/bin/ol.exe'
$hostExe = Join-Path $repo 'runtime/_build_cadence/default/desktop/ol_desktop.exe'
# Windows' resource updater drops the appended GNU symbol/string tables.
# Strip the packaging copy first and use short PE section names, so stamping
# an icon cannot leave dangling COFF pointers that break dependency inspection.
$packageDir = Join-Path $dist '.packaging'
New-Item -ItemType Directory -Force -Path $packageDir | Out-Null
$packageHost = Join-Path $packageDir 'ol_desktop.exe'
$objcopy = Join-Path $cygwin 'x86_64-w64-mingw32-objcopy.exe'
& $objcopy --strip-all --long-section-names=disable $hostExe $packageHost
if ($LASTEXITCODE -ne 0) { throw 'Preparing the Windows icon host failed.' }
Push-Location $repo
try {
    & $compiler build examples/spotify/spoltify.ol (Join-Path $dist 'Spoltify.olapp')
    if ($LASTEXITCODE -ne 0) { throw 'OL verification failed.' }
    & $hostExe (Join-Path $dist 'Spoltify.olapp') --package (Join-Path $dist 'Spoltify.exe') --host $packageHost
    if ($LASTEXITCODE -ne 0) { throw 'Desktop packaging failed.' }
} finally { Pop-Location }
# Copy only DLLs actually imported by the native host and their dependencies.
$queue = [System.Collections.Generic.Queue[string]]::new()
$queue.Enqueue((Join-Path $dist 'Spoltify.exe'))
$seen = [System.Collections.Generic.HashSet[string]]::new([System.StringComparer]::OrdinalIgnoreCase)
$objdump = Join-Path $cygwin 'x86_64-w64-mingw32-objdump.exe'
while ($queue.Count -gt 0) {
    $binary = $queue.Dequeue()
    $imports = & $objdump -p $binary
    if ($LASTEXITCODE -ne 0) { throw ('Could not inspect DLL dependencies: ' + $binary) }
    foreach ($line in $imports) {
        if ($line -match 'DLL Name:\s+(\S+)') {
            $dll = $Matches[1]
            if (-not $seen.Add($dll)) { continue }
            foreach ($folder in @((Join-Path $SwitchPrefix 'bin'), $mingw, $cygwin)) {
                $source = Join-Path $folder $dll
                if (Test-Path -LiteralPath $source) {
                    $target = Join-Path $dist $dll
                    Copy-Item -LiteralPath $source -Destination $target -Force
                    $queue.Enqueue($target)
                    break
                }
            }
        }
    }
}
$pythonw = Join-Path (Split-Path $python) 'pythonw.exe'
$launcher = '@echo off' + "`r`n" + 'start "" "' + $pythonw + '" "%~dp0launch.py"' + "`r`n"
[System.IO.File]::WriteAllText((Join-Path $dist 'Start-Spoltify.cmd'), $launcher)
Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'assets/spoltify.ico') -Destination $dist -Force
$shortcutShell = New-Object -ComObject WScript.Shell
$shortcut = $shortcutShell.CreateShortcut((Join-Path $dist 'Spoltify.lnk'))
$shortcut.TargetPath = $pythonw
$shortcut.Arguments = '"' + (Join-Path $dist 'launch.py') + '"'
$shortcut.WorkingDirectory = $dist
$shortcut.IconLocation = (Join-Path $dist 'spoltify.ico') + ',0'
$shortcut.Description = 'Spoltify music player'
$shortcut.Save()
Write-Output ('Ready: ' + (Join-Path $dist 'Start-Spoltify.cmd'))
