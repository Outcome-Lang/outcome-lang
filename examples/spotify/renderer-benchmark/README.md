# Cadence renderer benchmark

This compares WebView2 with the custom OL renderer on branch
`codex/renderer-nativegen`, commit `6ade355` (2026-10-28). The renderer is absent
from the current `main` checkout at `15d6fbe`. The branch was exported into an
ignored scratch directory; no branch switch or merge was performed.

See [RESULTS.md](RESULTS.md) for measurements and compatibility observations.

These are historical measurements of the pre-rename Cadence UI. Spoltify has
since gained caching, new controls, a new logo and dark mode. Running the harness
against current snapshots measures the current UI; its hashes and counts will
differ from the archived results. The recorded figures are not dark-theme or
current-build memory measurements.

The follow-up [experimental Wasm probe](wasm/README.md) tests Cadence's actual
app logic and documents the compilation blocker for the full native renderer.

## What is compared

All backends use the **same release-build desktop host, compiled app artifacts,
CSS and page facts**. The three modes are WebView2, the default native OL renderer
(`--native`), and its experimental generated-code backend
(`--native`, `OL_GEN=1`, `OLR_GEN=1`). `OL_FAST` is unset.

The fixtures are actual Cadence integration-test page outputs, frozen into apps
without network or account operations:

| Scene | Elements | Text facts | Attributes |
| --- | ---: | ---: | ---: |
| Settings | 79 | 45 | 94 |
| Library with 50 synthetic songs | 764 | 435 | 668 |

There is no Python launcher, Soloist, playback, cover-art network traffic or live
Spotify data. Custom range elements are preserved but inert in **both** fixtures;
the Spotify transport JavaScript is absent. These results measure the renderer
workload, not a functioning replacement player, and should not be directly
subtracted from the earlier 356 MiB full Cadence startup result.

Both client areas are 1280 x 800 DIPs. The host's existing
`OL_DESKTOP_BACKGROUND=1` mode places the windows offscreen without activating
them. This is background idle usage, not visible playback or interaction speed.
Every instance has an isolated, fresh data folder; `WEBVIEW2_USER_DATA_FOLDER`
explicitly isolates the browser profile (this older host's `--data` alone does
not do that). The harness verifies that the profile was created. OS/file caches are
warmed by earlier pilots; these are not cold machine-start tests.

Three rounds rotate backend order for each scene. After confirmed initial page
output, each run warms for eight seconds, then takes 12 process-tree samples at
500 ms intervals. Each reported memory result is the median of the per-run
medians. The raw samples include process names, IDs, working set, private bytes
and cumulative CPU. Process creation times prevent PID reuse from accidentally
including unrelated processes. CPU is expressed as a percentage of one core.
Each run includes its diagnostic `conhost.exe` process (about 10 MiB working
set) because this benchmark uses the console host binary in every mode.

Summed working sets can double-count shared pages. Private bytes are private
committed address space, not necessarily physical RAM. The readiness timestamps
in raw output are diagnostic proxies with different native/browser boundaries;
they are **not** comparable presented-frame latency. The harness does not claim
startup peak memory, input latency, scrolling speed or playback performance.

## Reproduce

Prerequisites: this repo's native Windows OCaml/MinGW/Python toolchain, WebView2,
and current Cadence snapshots produced by `cadence_checks.exe` (see the
[app verification guide](../README.md#verification-without-desktop-control)).
Run from the repo root. The generated fixtures and binaries stay in ignored
`scratch/cadence-renderer-bench`.

```powershell
New-Item -ItemType Directory -Force scratch/cadence-renderer-bench/src
git archive 6ade355 --format=zip --output=scratch/cadence-renderer-bench/source.zip
python -c "import zipfile; zipfile.ZipFile('scratch/cadence-renderer-bench/source.zip').extractall('scratch/cadence-renderer-bench/src')"
python examples/spotify/renderer-benchmark/prepare.py

$switch = Join-Path $env:LOCALAPPDATA 'opam/ol'
$env:PATH = "$switch/bin;" + (Join-Path $env:LOCALAPPDATA 'opam/.cygwin/root/usr/x86_64-w64-mingw32/sys-root/mingw/bin') + ';' + (Join-Path $env:LOCALAPPDATA 'opam/.cygwin/root/bin') + ';' + $env:PATH
$env:OPAM_SWITCH_PREFIX = $switch
$env:OL_DESKTOP = '1'
$env:OLR_GEN_BUILD = '1'
dune build --root scratch/cadence-renderer-bench/src/runtime --profile release --build-dir _build_bench -j2 bin/ol.exe desktop/ol_desktop.exe olr/olr_generated.exe

$compiler = './scratch/cadence-renderer-bench/src/runtime/_build_bench/default/bin/ol.exe'
& $compiler build scratch/cadence-renderer-bench/fixtures/settings.ol scratch/cadence-renderer-bench/fixtures/settings.olapp
& $compiler build scratch/cadence-renderer-bench/fixtures/library.ol scratch/cadence-renderer-bench/fixtures/library.olapp
./examples/spotify/renderer-benchmark/run.ps1 -Repeats 3 -OutputName isolated
```

Use a new `-OutputName` when repeating so previous WebView2 profiles do not become
part of a supposedly fresh run. Raw results, per-process samples and logs are
saved beneath that directory. The script closes only its own test instances.
No desktop input/control or Spotify account is required.

`prepare.py` makes three benchmark-only host changes in the scratch copy: it adds
readiness markers, gives the native window the same client area as WebView2, and
passes the isolated profile path explicitly to the old vendored WebView2 loader
(its internal entry point ignores the standard SDK environment override).
It does not change layout, painting, evaluator selection or GC policy. It can
backport the known `about:blank` fix when needed; `6ade355` predates that bug and
does not need the fix. The script also records fixture/CSS SHA-256 hashes.

For native output inspection without a window:

```powershell
$env:OL_GEN = '0'
$env:OLR_GEN = '0'
./scratch/cadence-renderer-bench/src/runtime/_build_bench/default/desktop/ol_desktop.exe scratch/cadence-renderer-bench/fixtures/library.olapp --data scratch/cadence-renderer-bench/capture --screenshot scratch/cadence-renderer-bench/library-native.png --size 1280x800
```

The screenshots come from the actual renderer's Direct2D/DirectWrite path.
