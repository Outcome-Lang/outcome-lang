"""Freeze actual Cadence page output for a matched, account-free renderer test.

Run after cadence_checks.exe has written snapshots to preview/spoltify-snapshots.
The benchmark branch is exported under scratch; the current checkout is untouched.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[2]
WORK = ROOT / "scratch/cadence-renderer-bench"
SOURCE = WORK / "src"
FIXTURES = WORK / "fixtures"
FIXTURES.mkdir(parents=True, exist_ok=True)


def replace_once(path, before, after):
    text = path.read_text(encoding="utf8")
    if after in text:
        return
    if text.count(before) != 1:
        raise RuntimeError(f"Unexpected source at {path}: {before[:70]}")
    path.write_text(text.replace(before, after), encoding="utf8")


# Backport the about:blank fix only if the branch contains the affected code.
# The selected 6ade355 branch predates the base-URL code and needs no change.
dom = SOURCE / "runtime/web/ol-dom.js"
if 'let BASE = new URL(META || "/", location.href);' in dom.read_text(encoding="utf8"):
    replace_once(dom, 'let BASE = new URL(META || "/", location.href);',
                 'let BASE = HOST ? null : new URL(META || "/", location.href);')

# Readiness markers run only when this benchmark's environment switch is set.
# They confirm rendered content, not presentation latency. Warm-up starts here.
host = SOURCE / "runtime/desktop/ol_desktop.ml"
replace_once(host, 'let app_window wid = wid < 1_000_000_000_000_000', '''let bench_marked = ref false
let bench_ready () =
  if Sys.getenv_opt "CADENCE_RENDER_BENCH" = Some "1" && not !bench_marked then begin
    bench_marked := true;
    Printf.printf "CADENCE_BENCH_READY\\n%!"
  end

let app_window wid = wid < 1_000_000_000_000_000''')
replace_once(host, '[ "__ol_tick"; "__ol_pty_input";',
             '[ "__ol_bench_ready"; "__ol_tick"; "__ol_pty_input";')
replace_once(host, 'match (name, parse_json req) with',
             'match (name, parse_json req) with\n     | "__ol_bench_ready", _ -> bench_ready ()')
replace_once(host, 'nw_paint wid l;', 'nw_paint wid l;\n      bench_ready ();')

# This vendored lightweight loader calls WebView2's internal entry point, which
# does not honor the usual SDK profile environment override. Pass it explicitly.
replace_once(SOURCE / "runtime/desktop/vendor/webview.h",
             'PathCombineW(userDataFolder, dataPath, currentExeName);',
             '''PathCombineW(userDataFolder, dataPath, currentExeName);
    if (std::getenv("CADENCE_RENDER_BENCH")) {
      GetEnvironmentVariableW(L"WEBVIEW2_USER_DATA_FOLDER", userDataFolder, MAX_PATH);
    }''')

# Identical client area, independent of each window's frame geometry. No desktop
# automation or global display setting is used. No graphics features disabled.
replace_once(SOURCE / "runtime/desktop/olr_win.cpp",
             '  if (frameless) SetWindowPos(w->hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED);',
             '''  if (getenv("CADENCE_RENDER_BENCH")) {
    RECT size = {0, 0, MulDiv(1280, dpi, 96), MulDiv(800, dpi, 96)};
    AdjustWindowRectExForDpi(&size, WS_OVERLAPPEDWINDOW, FALSE, 0, dpi);
    SetWindowPos(w->hwnd, nullptr, 0, 0, size.right-size.left, size.bottom-size.top,
                 SWP_NOMOVE | SWP_NOZORDER | SWP_NOACTIVATE);
  }
  if (frameless) SetWindowPos(w->hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_FRAMECHANGED);''')

css = re.search(r"<style>(.*?)</style>", (ROOT / "examples/spotify/shell.html").read_text(encoding="utf8"), re.S)[1]
script = """
new MutationObserver(function(_, observer) {
  if (!document.getElementById('app').children.length) return;
  observer.disconnect();
  requestAnimationFrame(() => requestAnimationFrame(() => window.__ol_bench_ready()));
}).observe(document.getElementById('app'), {childList:true,subtree:true});
"""
# Range widgets remain inert in both fixtures. They are intentionally preserved
# as the original custom tags so unsupported native widgets remain visible.
shell = '<!doctype html><html><head><meta charset="utf-8"><title>Cadence renderer benchmark</title><style>' + css + '</style></head><body><div id="app"></div><script>' + script + '</script></body></html>'
(FIXTURES / "shell.html").write_text(shell, encoding="utf8")
manifest = {"cssSha256": hashlib.sha256(css.encode()).hexdigest(), "scenes": {}}
schemas = {
    "node": "kind: str, key: int, parent: str, parent_key: int, order: int, tag: str",
    "text": "kind: str, key: int, value: str",
    "attr": "kind: str, key: int, name: str, value: str",
}
for scene in ("settings", "library"):
    snapshot = ROOT / f"examples/spotify/preview/spoltify-snapshots/{scene}.json"
    page = json.loads(snapshot.read_text(encoding="utf8"))["out"]
    lines = [f'desktop "Cadence bench {scene}" page "shell.html".']
    for name, schema in schemas.items():
        lines.append(f"output {name}({schema})")
        for row in page[name]:
            lines.append(name + "(" + ", ".join(json.dumps(v, ensure_ascii=False) for v in row) + ").")
    (FIXTURES / f"{scene}.ol").write_text("\n".join(lines) + "\n", encoding="utf8")
    (FIXTURES / f"{scene}.json").write_text(json.dumps({"out": page}, ensure_ascii=False), encoding="utf8")
    manifest["scenes"][scene] = {"sourceSha256": hashlib.sha256(snapshot.read_bytes()).hexdigest(),
                                 "rows": {k: len(v) for k, v in page.items()}}
(FIXTURES / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf8")
print(json.dumps(manifest, indent=2))
