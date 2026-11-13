# Cost estimator validation, 2026-11-13

These historical measurements record the compiler and chess application tested
before integration with newer main-branch changes. `results.json` identifies the
source snapshot, compiler/image digests, unchanged admission limits and checks.
The full app and platform live in separate projects; they are not bundled here.

The final proved tick bound is 410,532,013,282 reference-evaluator work units.
It is not a prediction of Wasm instructions, CPU milliseconds or memory bytes.
The admission timings and peak RSS measure compilation, not gameplay.

The patch includes shape-aware cost analysis and checked functional dependencies,
extraction sharing/memoization, admission GC tuning, sequential Wasmtime
compilation and bounded proof prefetch. Host allocation-budget changes present
in the historical validation environment are separate work and are not included
in this patch. See the runtime regression tests for reproducible estimator and
prefetch checks; the logs here describe the recorded original validation.

Integration with main at `fef1d8d` passed the full 265-source Rocq build and an
assumption audit of all eight cost theorems. The extracted core was regenerated
from the combined sources. One supporting Wasm proof hit its 60-second timeout
during the parallel build and passed unchanged on a serial retry.

`scripts/test.sh --native` passed with Wasmtime enabled, including the estimator
and prefetch regressions, runtime suite and all 34 example sources. The unchanged
chess source passed 1,172 fresh strict sandbox checks; its displayed tick bound
remained `4.1e+11`, below the unchanged `1e12` limit. This integration check did
not redeploy the running app or repeat the historical admission measurements.
