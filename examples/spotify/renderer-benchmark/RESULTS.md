# Cadence renderer measurements — 2026-11-08

The custom renderer used less summed working-set memory on both tested
screens. Its private committed memory was higher on the 50-song library.
These are background, account-free rendering fixtures, not playback tests.

Branch: `codex/renderer-nativegen`, commit `6ade355`.
The renderer is not present in the current `main` checkout (`15d6fbe`).

Three runs per cell; medians after eight seconds of warm-up. Each run takes
12 samples at 500 ms intervals. Working-set ranges are the three run medians.

| Screen | Backend | Working set, MiB | Range, MiB | Private bytes, MiB | Idle CPU (% of one core) |
| --- | --- | ---: | ---: | ---: | ---: |
| Settings | WebView2 | 348.97 | 346.24–349.03 | 183.00 | 0.24 |
| Settings | Native OL (default) | 138.04 | 137.94–138.34 | 163.16 | 0.27 |
| Settings | Native generated (experimental) | 205.35 | 205.16–205.39 | 224.03 | 0.00 |
| Library | WebView2 | 358.09 | 354.98–358.21 | 192.89 | 0.49 |
| Library | Native OL (default) | 252.84 | 252.80–253.05 | 277.30 | 0.81 |
| Library | Native generated (experimental) | 236.34 | 236.23–236.40 | 255.96 | 0.54 |

Working sets can double-count shared pages. Private bytes measure committed
private memory, not physical RAM. The benchmark includes every descendant
process, including WebView2 and the diagnostic console host in every mode.

## What this means for Cadence

The renderer can reduce resident memory for these pages, but it is not yet
a drop-in replacement. The native screenshots show overlapping search/header
text and missing custom range controls. Cadence's JavaScript API/player
transport and widgets would need native equivalents for a usable player.

Both fixtures preserve the original custom tags but omit JavaScript widget
implementations. There are no Spotify requests, artwork downloads, Python
launcher or Soloist process in any measurement. Full application behavior,
playback RAM, GPU memory, startup peaks and interaction latency are unmeasured.

The default and generated native backends produced byte-identical PNGs for
both scenes. This checks agreement between the native backends, not browser
layout parity: [Settings output](settings-native.png), [Library output](library-native.png).

## Environment and reproduction

13th Gen Intel(R) Core(TM) i5-13600KF, 14 cores / 20 logical processors, 31.9 GiB RAM;
Microsoft Windows 11 Home build 26200. OCaml 5.3.0, release profile, flambda: false.
The same desktop executable serves all modes. Client area: 1280 × 800 DIPs.
Fresh per-run WebView2 profiles were verified on disk. Execution order was
rotated. This task ran no builds or other benchmarks during final sampling;
other user processes remained running.

[Method and reproduction](README.md) · [Per-run summaries and hashes](measurements.json)
· [All raw samples, gzip JSON](samples.json.gz). The local logs remain under
`scratch/cadence-renderer-bench/isolated`. Earlier pilots were excluded.
