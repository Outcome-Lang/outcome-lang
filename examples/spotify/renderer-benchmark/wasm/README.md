# Experimental Wasm target: Cadence probe

Tested on Windows on 2026-11-08, without desktop control, Spotify credentials,
network requests or audio playback. Compiler revision: `wasm-backend` at
`bfacac0`. The branch advanced to `903c7c2` during testing; those additional
commits did not change `runtime/core/oc_core.ml`, `runtime/wasmrt/`, or
`theories/GirWasm.v`. All compiler experiments used an exported scratch tree.

## Results

| Workload | Correctness | Module size | Peak linear-memory capacity |
| --- | --- | ---: | ---: |
| Stateful string insertion/deletion control | 100/100 ticks | 10,145 bytes | 128 KiB |
| Actual Cadence app logic | 22/22 ticks | 1,792,504 bytes | 4.9375 MiB |
| Full native HTML renderer | Compilation did not complete within the attempted runs | — | — |

Both successful workloads also passed with arena reclamation forced after
**every tick**, with the same peak capacity. Outputs, minimal state additions
and deletions, and dumped state matched the reference as sets. Cadence's
reference used full OL evaluation (`ist_full`, which calls `tick`), not the
Wasm or generated-code evaluator. The probe has no interpreter fallback.

The 22 Cadence ticks cover boot, navigation, stale API responses, a 70-row
synthetic library response (the app caps it to 50), selection/play intent,
paging/error handling, duplicate rows, queue replacement, invalid player and
volume data, device enumeration, and logout. They execute the checked program
extracted from the existing `dist/Cadence.olapp`; they do not execute its
external commands or widget scripts, paint a window, or play music.

The modules have **zero imports** and pass `wasm-tools validate --features=-gc`.
They use linear-memory allocation and explicit arena reclamation. The probe
host is Node 24.13.1, which itself uses GC; the existing native desktop host
also uses OCaml GC. These numbers are **guest linear-memory capacity**, not
whole-process working set or private bytes. They exclude the engine, JIT code,
host, painting, Python adapter and audio. They cannot be compared directly
with the earlier 138–358 MiB native/WebView2 process-tree measurements.

Per-frame results are in `cadence-result.json`, `cadence-reclaim-result.json`,
`control-result.json` and `control-reclaim-result.json`. `evidence.json` records
hashes and compiler-attempt outcomes. The unmodified branch compiler produced
byte-identical Cadence and control modules to the temporary cached compiler
used in the initial runs. No compiler/runtime change was applied to main.

## Full-renderer limitation

The renderer is from `codex/renderer-nativegen` at `6ade355`, using the same
Cadence Settings and 50-track library fixtures as the parent benchmark.

1. Compiling renderer source with the newer checker hit its 3,072 MB proof
   budget on the `hbroot` uniqueness obligation. That run was stopped.
2. Loading the existing checked renderer artifact bypassed re-proving its
   source. The carried generator accepted it: 1,154 declarations, 2,287 GIR
   definitions, 21 state relations and 36 output relations. The unmodified
   Wasm compiler was stopped after 552 seconds without a module.
3. Progress logging showed the first 1,177 definitions compiling in about
   11 CPU seconds. Later CSS/parser expressions with nested folds became
   much slower; the last logged entry in a detailed attempt was definition
   1,183, with 23,632 accumulated locals. These are diagnostic observations,
   not a claim that compilation can never finish.
4. A scratch-only memoization experiment cached repeated fold-body
   compilations during accumulator-type inference. It preserved the tested
   Cadence/control bytes, but the full renderer still had no module when
   stopped after 558 seconds. It is **not a proved compiler change** and
   is not proposed as a completed fix. See `cache-folds.py`.

The likely compiler work to investigate is repeated compilation inside nested
fold type inference, plus the growing local-variable lists. This is an
inference from the generated expressions and compiler implementation, not a
completed profile or verified fix. The stock Cadence module took 152 seconds
to emit while the renderer experiment was also running. This is not an app
startup/runtime benchmark. Both were scheduled through `benchq` on two logical
cores each. Every experiment process was stopped or exited before delivery.

Renderer traces were captured headlessly for 20 Settings and 15 library frames,
including pointer, text and scroll events. Their inputs/reference data remain
in `scratch/cadence-wasm-bench`. Since no renderer Wasm module was produced,
no renderer agreement or Wasm-renderer RAM result is claimed.

## Reproduce successful checks

The archived results used the earlier Cadence artifact recorded in `evidence.json`.
The command below uses its renamed successor, Spoltify. Rebuilding current app
sources will produce different hashes, module sizes and memory results; keep
those separate from the historical measurements above.

Requires the existing Cadence build, Windows OCaml/MinGW tools, Node and
`wasm-tools`. From the repository root, in a fresh scratch directory:

```powershell
python examples/spotify/renderer-benchmark/wasm/prepare.py
node examples/spotify/renderer-benchmark/wasm/make-traces.mjs scratch/cadence-wasm-bench

$switch = Join-Path $env:LOCALAPPDATA 'opam/ol'
$env:PATH = "$switch/bin;" + (Join-Path $env:LOCALAPPDATA 'opam/.cygwin/root/usr/x86_64-w64-mingw32/sys-root/mingw/bin') + ';' + (Join-Path $env:LOCALAPPDATA 'opam/.cygwin/root/bin') + ';' + $env:PATH
$env:OPAM_SWITCH_PREFIX = $switch
dune build --root scratch/cadence-wasm-bench/src/runtime --profile release --build-dir _build_stock -j2 cadence_wasm/compile_control.exe cadence_wasm/export_renderer.exe cadence_wasm/export_trace.exe

$bin = './scratch/cadence-wasm-bench/src/runtime/_build_stock/default/cadence_wasm'
& "$bin/compile_control.exe" examples/spotify/dist/Spoltify.olapp scratch/cadence-wasm-bench/cadence.olc
& "$bin/compile_control.exe" examples/spotify/renderer-benchmark/wasm/control.ol scratch/cadence-wasm-bench/control.olc
$env:OL_TRACE_REFERENCE = 'full'
foreach ($name in @('control', 'cadence')) {
    $base = "scratch/cadence-wasm-bench/$name"
    & "$env:USERPROFILE/bin/benchq.cmd" -Kind headless -Cores 2 -Name "Wasm-$name" -- "$bin/export_renderer.exe" "$base.olc" "$base.wasm"
    if ($LASTEXITCODE -ne 0) { throw 'Wasm compilation failed' }
    & "$bin/export_trace.exe" "$base.olc" "$base.trace" "$base.json"
    if ($LASTEXITCODE -ne 0) { throw 'Reference evaluation failed' }
    wasm-tools validate --features=-gc "$base.wasm"
    if ($LASTEXITCODE -ne 0) { throw 'Invalid Wasm' }
    node examples/spotify/renderer-benchmark/wasm/check.mjs "$base.wasm" "$base.json" "$base-result.json"
    if ($LASTEXITCODE -ne 0) { throw 'Wasm/reference mismatch' }
    node examples/spotify/renderer-benchmark/wasm/check.mjs "$base.wasm" "$base.json" "$base-reclaim-result.json" 0
    if ($LASTEXITCODE -ne 0) { throw 'Reclaim mismatch' }
}
```

`prepare.py` only adjusts optional Windows Wasmtime linking through the existing
`runtime/wasmrt/dune` configuration and adds export drivers. Module compilation
and encoding do not need Wasmtime linked; Node executes the emitted bytes.
No browser or computer-control access is needed.
