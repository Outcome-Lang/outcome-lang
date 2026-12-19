#!/usr/bin/env python3
"""Build a self-contained static documentation + playground site into _site/."""

from pathlib import Path
import html
import re
import shutil
import sys

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
OUT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT / "_site"

TEMPLATE = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} — Outcome Lang</title>
<style>
:root {{ --bg: #fafaf7; --fg: #1c2430; --muted: #5a6577; --rule: #d6dde6; --accent: #0e7a6b; --code-bg: #eef2f6; }}
@media (prefers-color-scheme: dark) {{
  :root {{ --bg: #151a21; --fg: #e2e8f0; --muted: #9aa7b8; --rule: #2d3744; --accent: #4cc2ab; --code-bg: #202833; }}
}}
body {{ margin: 0; background: var(--bg); color: var(--fg); font: 17px/1.65 system-ui, -apple-system, Segoe UI, Roboto, sans-serif; }}
nav {{ border-bottom: 1px solid var(--rule); padding: 12px 24px; display: flex; flex-wrap: wrap; gap: 16px; font-size: 14px; }}
nav a {{ color: var(--accent); text-decoration: none; font-weight: 500; }}
main {{ max-width: 860px; margin: 0 auto; padding: 28px 24px 72px; }}
a {{ color: var(--accent); }}
code {{ font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: .88em; background: var(--code-bg); padding: 2px 5px; border-radius: 4px; }}
pre {{ background: var(--code-bg); padding: 14px 16px; border-radius: 8px; overflow-x: auto; }}
pre code {{ background: none; padding: 0; }}
table {{ border-collapse: collapse; width: 100%; margin: 16px 0; }}
th, td {{ border: 1px solid var(--rule); padding: 8px 10px; text-align: left; vertical-align: top; }}
th {{ background: var(--code-bg); }}
blockquote {{ border-left: 3px solid var(--accent); margin: 16px 0; padding: 4px 16px; color: var(--muted); }}
</style>
</head>
<body>
<nav>
  <a href="{prefix}index.html">Outcome Lang Tour</a>
  <a href="{prefix}install.html">Install</a>
  <a href="{prefix}guide.html">Guide</a>
  <a href="{prefix}language.html">Language</a>
  <a href="{prefix}cli.html">CLI</a>
  <a href="{prefix}delegation-coordinator.html">Coordinator</a>
  <a href="{prefix}artifact-certificates.html">Certificates</a>
  <a href="{prefix}desktop.html">Desktop</a>
  <a href="{prefix}proof-stack.html">Proof Stack</a>
  <a href="{prefix}runtime-paths.html">Runtime Paths</a>
</nav>
<main>{body}</main>
</body>
</html>
"""


def render_markdown(text: str) -> str:
    try:
        import markdown  # type: ignore
        return markdown.markdown(text, extensions=["fenced_code", "tables", "toc"])
    except ImportError:
        return "<pre>" + html.escape(text) + "</pre>"


def rewrite_links(content: str, known_html: set[str]) -> str:
    def repl(match: re.Match[str]) -> str:
        attr, target = match.group(1), match.group(2)
        if target.startswith(("http://", "https://", "#", "mailto:")):
            return match.group(0)
        base, sep, frag = target.partition("#")
        if base.endswith(".md"):
            cand = base[:-3] + ".html"
            if cand.lstrip("./") in known_html:
                return f'{attr}="{cand.lstrip("./")}{sep}{frag}"'
            if Path(cand).name in known_html:
                return f'{attr}="{Path(cand).name}{sep}{frag}"'
        return match.group(0)
    return re.sub(r'(href|src)="([^"]+)"', repl, content)


def main() -> int:
    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir(parents=True)

    # Copy static docs assets, HTML pages, and built playground bundle (skip archive/test files).
    for item in DOCS.iterdir():
        if item.name in {"archive", "build.sh", "test.mjs"} or item.name.endswith(".test.mjs"):
            continue
        dst = OUT / item.name
        if item.is_dir():
            shutil.copytree(item, dst)
        elif item.suffix != ".md":
            shutil.copy2(item, dst)

    md_sources = sorted(DOCS.glob("*.md"))
    root_mds = [ROOT / n for n in ("README.md", "ROADMAP.md", "CHANGELOG.md", "SECURITY.md", "CONTRIBUTING.md") if (ROOT / n).is_file()]
    known_html = {p.stem + ".html" for p in md_sources + root_mds}

    for src in md_sources + root_mds:
        raw = src.read_text(encoding="utf-8")
        first_h1 = re.search(r"^#\s+(.+)$", raw, flags=re.M)
        title = html.escape(first_h1.group(1).strip()) if first_h1 else src.stem
        body = rewrite_links(render_markdown(raw), known_html)
        page = TEMPLATE.format(title=title, prefix="", body=body)
        (OUT / (src.stem + ".html")).write_text(page, encoding="utf-8")

    # Rewrite relative .md links inside HTML pages to their rendered .html counterparts.
    for html_file in OUT.glob("*.html"):
        text = html_file.read_text(encoding="utf-8")
        html_file.write_text(rewrite_links(text, known_html), encoding="utf-8")

    print(f"Built docs site in {OUT} ({len(known_html)} rendered Markdown pages).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
