"""Summarize the completed three-round benchmark, preserving all run medians."""
from pathlib import Path
import hashlib
import gzip
import json
import statistics
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = ROOT / "scratch/cadence-renderer-bench"
raw = WORK / "isolated/results.json"
runs = json.loads(raw.read_text(encoding="utf-8-sig"))
summary = {
    "commit": zipfile.ZipFile(WORK / "source.zip").comment.decode(),
    "rawSha256": hashlib.sha256(raw.read_bytes()).hexdigest(),
    "fixtures": json.loads((WORK / "fixtures/manifest.json").read_text(encoding="utf8")),
    "machine": json.loads((WORK / "machine.json").read_text(encoding="utf-8-sig")),
    "warmupSeconds": 8,
    "samplesPerRun": 12,
    "sampleIntervalMs": 500,
    "viewport": [1280, 800],
    "groups": [],
}
summary["nativeScreenshotSha256"] = {}
for scene in ("settings", "library"):
    native = (WORK / f"{scene}-native.png").read_bytes()
    generated = (WORK / f"{scene}-nativegen.png").read_bytes()
    if native != generated:
        raise RuntimeError(f"Native backend screenshot mismatch: {scene}")
    summary["nativeScreenshotSha256"][scene] = hashlib.sha256(native).hexdigest()
for scene in ("settings", "library"):
    for backend in ("webview2", "native", "nativegen"):
        group = [r for r in runs if r["scene"] == scene and r["backend"] == backend]
        if len(group) != 3 or {r["round"] for r in group} != {0, 1, 2}:
            raise RuntimeError(f"Incomplete benchmark: {scene}/{backend}")
        if any(len(r["samples"]) != 12 for r in group):
            raise RuntimeError("Incomplete samples")
        record = {"scene": scene, "backend": backend, "runs": []}
        for metric in ("workingSetMiB", "privateBytesMiB", "idleCpuPercentOfOneCore"):
            values = [r[metric] for r in group]
            record[metric] = {"median": statistics.median(values), "min": min(values), "max": max(values)}
        record["runs"] = [{k: r[k] for k in ("round", "workingSetMiB", "privateBytesMiB", "idleCpuPercentOfOneCore", "processCount")} for r in group]
        summary["groups"].append(record)
(HERE / "measurements.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")
(HERE / "samples.json.gz").write_bytes(gzip.compress(raw.read_bytes(), mtime=0))
print("| Scene | Backend | Working set MiB (median; range) | Private MiB | Idle CPU, % of one core |")
print("| --- | --- | ---: | ---: | ---: |")
for g in summary["groups"]:
    m = g["workingSetMiB"]
    print(f'| {g["scene"]} | {g["backend"]} | {m["median"]:.2f} ({m["min"]:.2f}–{m["max"]:.2f}) | {g["privateBytesMiB"]["median"]:.2f} | {g["idleCpuPercentOfOneCore"]["median"]:.2f} |')
for scene in ("settings", "library"):
    by_backend = {g["backend"]: g for g in summary["groups"] if g["scene"] == scene}
    web = by_backend["webview2"]
    for backend in ("native", "nativegen"):
        g = by_backend[backend]
        print(scene, backend, {metric: round(100 * (1-g[metric]["median"]/web[metric]["median"]), 1)
                               for metric in ("workingSetMiB", "privateBytesMiB")})

labels = {"webview2": "WebView2", "native": "Native OL (default)", "nativegen": "Native generated (experimental)"}
machine = summary["machine"]
cpu, os = machine["cpu"], machine["os"]
lines = ["# Cadence renderer measurements — " + machine["date"][:10], "",
         "The custom renderer used less summed working-set memory on both tested",
         "screens. Its private committed memory was higher on the 50-song library.",
         "These are background, account-free rendering fixtures, not playback tests.", "",
         "Branch: `codex/renderer-nativegen`, commit `" + summary["commit"][:7] + "`.",
         "The renderer is not present in the current `main` checkout (`15d6fbe`).", "",
         "Three runs per cell; medians after eight seconds of warm-up. Each run takes",
         "12 samples at 500 ms intervals. Working-set ranges are the three run medians.", "",
         "| Screen | Backend | Working set, MiB | Range, MiB | Private bytes, MiB | Idle CPU (% of one core) |",
         "| --- | --- | ---: | ---: | ---: | ---: |"]
for g in summary["groups"]:
    m = g["workingSetMiB"]
    lines.append(f'| {g["scene"].title()} | {labels[g["backend"]]} | {m["median"]:.2f} | {m["min"]:.2f}–{m["max"]:.2f} | {g["privateBytesMiB"]["median"]:.2f} | {g["idleCpuPercentOfOneCore"]["median"]:.2f} |')
lines += ["", "Working sets can double-count shared pages. Private bytes measure committed",
          "private memory, not physical RAM. The benchmark includes every descendant",
          "process, including WebView2 and the diagnostic console host in every mode.", "",
          "## What this means for Cadence", "",
          "The renderer can reduce resident memory for these pages, but it is not yet",
          "a drop-in replacement. The native screenshots show overlapping search/header",
          "text and missing custom range controls. Cadence's JavaScript API/player",
          "transport and widgets would need native equivalents for a usable player.", "",
          "Both fixtures preserve the original custom tags but omit JavaScript widget",
          "implementations. There are no Spotify requests, artwork downloads, Python",
          "launcher or Soloist process in any measurement. Full application behavior,",
          "playback RAM, GPU memory, startup peaks and interaction latency are unmeasured.", "",
          "The default and generated native backends produced byte-identical PNGs for",
          "both scenes. This checks agreement between the native backends, not browser",
          "layout parity: [Settings output](settings-native.png), [Library output](library-native.png).", "",
          "## Environment and reproduction", "",
          f'{cpu["Name"]}, {cpu["NumberOfCores"]} cores / {cpu["NumberOfLogicalProcessors"]} logical processors, {machine["ramGiB"]} GiB RAM;',
          f'{os["Caption"]} build {os["BuildNumber"]}. OCaml {machine["ocaml"]}, release profile, {machine["flambda"]}.',
          "The same desktop executable serves all modes. Client area: 1280 × 800 DIPs.",
          "Fresh per-run WebView2 profiles were verified on disk. Execution order was",
          "rotated. This task ran no builds or other benchmarks during final sampling;",
          "other user processes remained running.", "",
          "[Method and reproduction](README.md) · [Per-run summaries and hashes](measurements.json)",
          "· [All raw samples, gzip JSON](samples.json.gz). The local logs remain under",
          "`scratch/cadence-renderer-bench/isolated`. Earlier pilots were excluded.", ""]
(HERE / "RESULTS.md").write_text("\n".join(lines), encoding="utf8")
