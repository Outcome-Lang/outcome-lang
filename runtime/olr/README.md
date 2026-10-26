# olr: a renderer for pages drawn from facts, written in ol

ol-desktop draws an app's page in the OS's web view: the app derives
`node`/`text`/`attr` facts, and `ol-dom.js` turns them into a DOM that the
browser engine styles, lays out and paints. olr does that work in ol instead,
so the step from facts to pixels is a program the ol checker proves things
about, and the only trusted code left is a small rasterizer.

```
app (proved by ol)          olr.ol (proved by ol)                  host (trusted, small)
 node/text/attr   ───────►  tree, CSS cascade, layout, paint  ───►  fill / stroke / text
 click/field/...  ◄───────  hit tests, hover, focus, scroll   ◄───  mouse, wheel, keys, glyph widths
```

## The pieces

| file | what |
|---|---|
| `olr.ol` | the renderer: an ol program, compiled and proved with `ol build olr.ol olr.olc` |
| `olr_tool.ml` | runs a compiled program on ticks from a file (tests, benchmarks) |
| `../desktop/olr_win.cpp` | the Windows rasterizer: a window, Direct2D fills and strokes, DirectWrite text and glyph widths |
| `../desktop/ol_desktop.ml` | `--native`: windows drawn by olr instead of the web view |

## How a page is drawn (olr.ol)

Each tick of olr gets the app's page facts for one window, the page shell's
stylesheet, the window's size, the glyph widths it asked for, and at most one
input event. Everything is integers: lengths in 1/100 px.

1. **Tree.** Elements whose parents lead to the root (`reach`), ancestors
   (`anc`, plain recursion), depth (a count of ancestors), and document order:
   each element's path of sibling positions, sorted (`collect` of lists sorts
   them in pre-order). No recursion goes through a computed value.
2. **CSS.** The stylesheet is parsed once (state, kept until the sheet
   changes) by folds over its characters: rules, selectors (compounds of
   type, `.class`, `#id`, `[attr]`, `[attr=v]`, `:hover`, `:active`,
   `:focus`, `:first-child`, `:last-child`, `:not(simple)`; combinators
   descendant and `>`), and declarations (with `!important`). Matching runs
   right to left as Datalog: candidates from each compound's key condition, a
   compound matches when none of its conditions fails, and a chain matches
   through parents and ancestors. The cascade takes, for each element and
   property, the declaration of highest (importance, specificity, order).
   `::before`/`::after` with `content` become child elements.
3. **Values.** Custom properties inherit; `var(--x, fallback)` is
   substituted; inherited properties (color, font, line-height, ...) come
   down from the parent. Shorthands (`margin`, `padding`, `border`, `font`,
   `flex`, `inset`, `place-items`, `background`, `gap`, `grid-*`) expand.
4. **Layout**, as folds over the elements in document order, each with a
   stack (folds are the only loops ol has; each pass hands the next its
   results as facts):
   - pass 1, top down: font sizes, `em` lengths;
   - pass 2, bottom up: intrinsic widths and heights (text from glyph widths);
   - pass 3, top down: widths, positions and heights: block flow, inline
     runs, flex (row/column, grow, shrink, gap, align, justify), grid (px,
     fr, auto tracks, spans), absolute positioning, text wrapping and
     ellipsis, overflow clips and scroll offsets.
5. **Paint**: backgrounds, borders, radii, text runs and clips, in paint
   order, each clipped to its ancestors' overflow.
6. **Events**: a press and release over the same element is a `click` of the
   nearest clickable ancestor (button, link, label, `[data-click]`, ...);
   hover follows the mouse; the wheel scrolls the nearest scrollable box;
   fields get the focus and typed text (`edited`, form `submitted`/`field`).

## What is proved (by `ol build`, with the rest of the program's checks)

- a click is only ever reported for an element on the page, that is
  clickable, under the mouse, inside every clip above it;
- every box, fill and text run belongs to an element whose parents lead to
  the root, and lies inside its clip, which lies inside the window;
- one box per element, one click per tick, one hovered element;
- typed text and focus only go to fields on the page.

Text measurement is the host's (it measures each glyph olr asks about, as a
browser's font stack would), and so is drawing: filling a rectangle, drawing
a run of text at a point.

## Not done (yet)

JavaScript widgets (terminals, editors) are drawn as empty boxes; no
animations or transitions; no gradients (their first color), shadows,
transforms (translate only), floats, tables or `@media`.
