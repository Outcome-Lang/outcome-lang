"""Export the tested Wasm branch and install the headless experiment drivers."""
from pathlib import Path
import shutil
import subprocess
import zipfile

here = Path(__file__).resolve().parent
root = here.parents[2]
work = root / "scratch/cadence-wasm-bench"
source = work / "src"
revision = "bfacac0"
work.mkdir(parents=True, exist_ok=True)
if source.exists():
    raise SystemExit(f"{source} already exists; keep the existing experiment or choose a separate workspace")
archive = work / "source.zip"
subprocess.run(["git", "archive", revision, "--format=zip", f"--output={archive}"], cwd=root, check=True)
with zipfile.ZipFile(archive) as z:
    z.extractall(source)
# Same Windows-only optional Wasmtime build gating used by Cadence. The Wasm
# compiler/encoder is usable without linking the OCaml Wasmtime bindings.
shutil.copyfile(root / "runtime/wasmrt/dune", source / "runtime/wasmrt/dune")
drivers = source / "runtime/cadence_wasm"
drivers.mkdir()
for name in ["dune", "export_renderer.ml", "export_trace.ml", "compile_control.ml", "inspect_def.ml"]:
    shutil.copyfile(here / name, drivers / name)
shutil.copyfile(here / "control.ol", work / "control.ol")
print(f"Prepared {revision} in {source}")
