# olr: a renderer for pages drawn from facts, written in ol

ol-desktop draws an app's page in the OS's web view: the app derives
`node`/`text`/`attr` facts, and `ol-dom.js` turns them into a DOM that the
browser engine styles, lays out and paints. olr does that work in ol instead:
the step from facts to pixels is a program `ol build` proves things about,
and what is left trusted is a small rasterizer and the window.

```
app (proved by ol)          olr.ol (proved by ol)                  host (trusted, small)
 node/text/attr   ───────►  tree, CSS cascade, layout, paint  ───►  fill / stroke / text
 click/field/...  ◄───────  hit tests, hover, focus, scroll   ◄───  pointer, wheel, keys, glyph widths
```

```sh
OL_DESKTOP=1 dune build desktop/ol_desktop.exe          # builds and proves olr.ol, and builds it in
ol-desktop APP.olapp --native                           # the app's windows drawn by olr
ol-desktop APP.olapp --screenshot out.png --events "click 26 65;type hello;key enter"
```

`--screenshot` draws the first window headlessly into a PNG after the events
(the app's state changes in memory only: nothing is saved, started or sent),
which is how the renderer is tested without opening a window.

## The pieces

| file | what |
|---|---|
| `olr.ol` | the renderer: relations and rules (tree, selectors, cascade, boxes, values, layout lists, geometry, paint, pointer and keyboard), and what is proved |
| `css.ol` | parsing: the stylesheet, selectors, declarations, shorthands |
| `values.ol` | lengths (`px`, `%`, `em`, `rem`, `fr`, `vw`, `vh`, `calc()`, `min()`, `max()`, `clamp()`), numbers, colors (hex, `rgb()`, `hsl()`, names, a gradient's first color) |
| `style.ol` | a box's layout record from its declarations |
| `layout.ol` | the layout passes |
| `olr_tool.ml` | runs a compiled program on ticks from a file; `page APP.olapp STATE` dumps an app's page as the renderer's input; `OLR_SIZES`, `OLR_PROFILE`, `OLR_INCR` |
| `../desktop/olr_win.cpp` | the Windows rasterizer: a window, Direct2D fills and strokes, DirectWrite text and glyph widths, a PNG for `--screenshot` |
| `../desktop/vt.ml` | a terminal's screen from what its process prints (terminals are drawn by the host, as a browser draws a canvas) |
| `../desktop/ol_desktop.ml` | `--native`: a renderer per window, run with incremental ticks |

## How a page is drawn

Each tick of olr gets one window's page facts, the page shell's stylesheet (on
its first tick), the window's size, the glyph widths measured so far and at
most one event. Everything is integers: lengths in 1/100 px.

1. **The stylesheet** (with a user agent stylesheet before it) is parsed once
   and kept as state until it changes: rules, selectors (compounds of type,
   `.class`, `#id`, `[attr]`, `[attr=v]` and its `~= ^= *= $= |=` forms,
   `:hover`, `:active`, `:focus`, `:focus-within`, `:first-child`,
   `:last-child`, `:only-child`, `:empty`, `:checked`, `:disabled`, `:root`,
   `:not(simple)`; combinators descendant, `>`, `+`, `~`; `::before` and
   `::after`), and declarations as longhands (`!important` kept). Folds are
   ol's only loops, and they read right to left, so the scanners do too.
2. **The tree.** Elements whose parents lead to the root, under the shell's
   `html`, `body` and `div#app`. Ancestors by doubling (1, 2, 4, ... 32
   steps), not recursion: a recursive stratum costs the core a pass over every
   fact it holds per step, the parsed stylesheet included.
3. **Selectors** match right to left as joins: each compound is tried only on
   the elements its most selective condition picks, and a chain of compounds
   is one relation per compound (selectors of up to six).
4. **The cascade**: per element and property, the declaration of highest
   (importance, specificity, order); inline `style` above selectors.
5. **Boxes**: elements not `display: none`, `::before`/`::after` with content
   (their text in a box of its own), and the run of text an element starts
   with (a field's value or placeholder, a select's option).
6. **Values**: three rounds of `var()` substitution (the nearest declaration
   above), then shorthands that held a `var()`. Properties only painting reads
   (colors, opacity, transform, cursor, ...) go one way and those layout reads
   another, so a `:hover` that recolors leaves layout as it was.
7. **Layout**, as folds over the boxes in document order, each with a stack of
   open boxes; each pass hands the next its results as facts:
   - top down, inherited text properties (font size, `em`s, line height);
   - text: glyphs of each run, widths from the host (it measures the glyphs olr
     asks for, then olr runs again), words;
   - bottom up, intrinsic sizes and each box's children's sums (flex bases,
     grow and shrink);
   - top down, the boxes: flow (block boxes and lines of inline boxes, text
     wrapped, aligned), flex (row and column; grow, shrink, gaps, align,
     justify), grid (px, `fr`, `auto` tracks, `repeat()`, `minmax()`, spans,
     placement), absolutely positioned boxes against their parent.
8. **Geometry** by aggregates over each box's ancestors (sums of offsets,
   scroll offsets and `translate()`s; intersections of clips), **paint**
   (backgrounds, borders, radii, inset box shadows, text runs with ellipsis,
   scroll thumbs, a field's caret), and **the pointer and keyboard**: hit
   tests, hover, press, click (a link is followed instead), form submission
   with its fields, focus (Tab and Shift+Tab move it), typing into fields
   (`edited`, `set_text`), `data-keys`, the wheel, the cursor's shape, a
   frameless window's `data-window` buttons, and drag and drop
   (`data-drag-out`, `data-drop`, `dragged_out`, `dropped`, a label that
   follows the pointer).
9. **Widgets** (custom elements, like `<ol-term>`) are boxes the host draws
   into, as a browser draws a canvas: olr reports each one's box, paint order
   and clip, and what is typed, scrolled or pointed at while it has the focus
   or the pointer. ol-desktop draws terminals there (vt.ml keeps each
   process's screen and 5000 rows of history; the wheel scrolls back; the
   pointer selects, Ctrl+C copies, Ctrl+V pastes); other widgets need their
   scripts, and say so.

Hover, press and focus are state: the tick after one changes draws the new
styles (the host runs it at once).

## What is proved (by `ol build`; `ol check runtime/olr/olr.ol` lists them)

- Only what is on the page is drawn: every box belongs to an element whose
  parents lead to the root.
- The box the pointer is on contains the pointer and lies, there, inside every
  clip above it (proved from the hit test's arithmetic).
- The app hears of a click only on a clickable element (a button, a link, a
  checkbox, a `[data-click]` element) that the button went down on or inside,
  when it comes up over it or over something inside it.
- A submission is of a form, from its submit button or Enter in its input.
- A drop is of the element being dragged, onto a drop target (not it, nor in
  it), at a place the target lists.
- Typed text goes only into the text field with the focus (or one the app
  sets), keys only to the element with the focus, and a widget gets typed
  text and keys only while it has the focus (and the wheel and pointer only
  over it).
- The focus moves only to an element that can take it (by the pointer, Tab,
  or `autofocus`).
- A scroll offset is never negative.
- Everything drawn has a clip that is not empty and starts inside the window.

Plus the checker's own: the program is well formed and stratified, and the
keys it infers (one best rank per element and property, one depth per box,
...).

## How fast

Performance depends strongly on the page and measurement boundary. The
2026-10-27 optimizations improve verified engine replays by 5-14% against
the card-layout-fix baseline. On a fresh current-app capture, History's
large updates fall from 376-386 ms to 274-276 ms. This excludes native
painting and is still far from Chromium's large-update performance.
The host also avoids repeat layout for missing glyph widths by preloading
the actual font IDs. See `research_notes/olr_performance.md` for current
measurements, earlier experiments, and the remaining gap; older small-page
input timings do not establish whole-renderer parity.
`dune build @olr/runtest` checks the renderer on small pages.

`bench_replay.py` compares builds on recorded renderer ticks. It first
checks every output of every tick, then alternates timed runs after a
warmup. It uses the verified incremental evaluator by default; `--fast`
explicitly selects the unverified evaluator. Keep private page traces
outside the repository: the JSON report records hashes and timings, not
page text.

```sh
python olr/bench_replay.py --tool before/olr_tool.exe \
  --runner after=after/olr_tool.exe \
  --program before=before/olr.olc --program after=after/olr.olc \
  --trace history=history.ticks --rounds 5 --output comparison.json
```

Use the same compiler and optimization settings for both executables, and
serialize benchmarks through the machine's benchmark queue when available.
Replay timings cover the renderer engine; they exclude native drawing and
browser frame scheduling, so they cannot establish Chromium parity alone.

For a diagnostic breakdown, run `olr_tool` with `OL_IVM=1 OLR_INCR=1
OLR_IVM_PROFILE=13` to profile incremental tick 13. The extra pass reports
each stratum's evaluation and delta time, allocated words, and GC counts.
It warms caches before the ordinary tick: do not use that tick's timing
as a benchmark sample. It does not profile the initial cold tick.

## Not done (yet)

Text selection outside terminals, `title` tooltips, transitions, images
other than SVG masks (`mask: url("data:image/svg+xml,...")`, drawn as icons
in the background's color), `transform` other than `translate`, `z-index`
(absolutely positioned boxes are painted over the rest), `direction: rtl`,
floats, `@media`, table border spacing and borders between cells, dithered
gradients, wide (CJK, emoji) characters in terminals, and widgets other than
terminals, text fields and selects. Only Windows has a native window so far.

Drawn as a browser draws them (checked box by box against Chromium on
terminol's screens: `vis_geo.sh` in the session notes): linear and radial
gradients, blurred box shadows, inset rings, backdrop blur, dashed and dotted
borders, font weights (a variable font's exact weight) and italic, letter
spacing, margins that collapse (between siblings, through a box's bottom,
through empty blocks), a font's own normal line height, a space between a run
of text and the element after it, `repeat(auto-fill, ...)` grid columns, a
grid's implicit rows stretching as auto tracks do, flex columns that a
min-height makes taller, `align-items: baseline` (first baselines), a scroll
bar's room, percentage insets, `autofocus` on an element as it appears,
`:nth-child(An+B)`, tables (automatic layout: rows as grid rows on the
table's columns, `colspan`), `white-space: pre` and `pre-wrap` (newlines
break the line in the flow around the text, runs of spaces kept), a line
break after a hyphen, `<textarea rows>`, `<select>` (its chosen option, and a
native menu to pick one), and CSS animations of opacity, an outer box-shadow
and `translate()` from `@keyframes` (repeating ones from the clock, one-off
ones from when their box appears; the host draws a frame when olr asks:
`anim_wake`, and the window draws again only where its display list changed).

Known approximations: an absolutely positioned box is placed against its
parent, not its nearest positioned ancestor (`position: fixed` and
`relative` offsets are not applied); a first child's top margin does not
collapse through its parent's top; an inline element is one box in its line
(its text wraps inside it), except one holding only text with a forced
break; intrinsic flex bases ignore percentage widths; flex items grow by
their unwrapped heights in a column (a header whose text wraps leaves the
growing item below it a line too tall); a table without a width fills its
container; dashes are evened out round the whole box, not side by side.
