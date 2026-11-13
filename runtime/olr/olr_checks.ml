(* olr_checks OLR.olc: the renderer on small pages, against what a browser
   draws for them (positions and sizes in 1/100 px, colors as ARGB). Each
   page is a stylesheet and elements; its ticks are those ol-desktop --native
   gives (the sheet first, then the page, then events, each followed by a
   tick that settles hover and focus), with every glyph 0.55 em wide. *)

module C = Oc_core

let read_file f = In_channel.with_open_bin f In_channel.input_all
let prog = lazy (Olart.decode (read_file Sys.argv.(1)))
let s x = C.VStr x
let i n = C.VInt (Z.of_int n)

type el = { kind : string; key : int; parent : string; pkey : int; tag : string; text : string; attrs : (string * string) list }

let el ?(parent = "root") ?(pkey = 0) ?(key = 0) ?(text = "") ?(attrs = []) tag kind =
  { kind; key; parent; pkey; tag; text; attrs }

let page_facts els =
  List.concat
    (List.mapi
       (fun pos e ->
         (("pnode", [ s e.kind; i e.key; s e.parent; i e.pkey; i pos; s e.tag ])
         :: (if e.text = "" then [] else [ ("ptext", [ s e.kind; i e.key; s e.text ]) ]))
         @ List.map (fun (n, v) -> ("pattr", [ s e.kind; i e.key; s n; s v ])) e.attrs)
       els)

(* the outputs of the last tick, and every app_* output of all of them *)
let render ?(w = 400) ?(h = 300) ?(events = []) css els =
  let p = Lazy.force prog in
  let st = ref (C.add_facts p.Olart.init []) in
  let rid = ref 0 in
  let base = page_facts els @ [ ("viewport", [ i w; i h ]) ] in
  let apps = ref [] in
  let tick facts =
    incr rid;
    let inputs = List.map (fun (n, vs) -> (Olart.intern n, i !rid :: vs)) facts in
    match C.tick 100_000 p.Olart.prog !st inputs with
    | None -> failwith "out of fuel"
    | Some (st', out) ->
        st := st';
        apps := !apps @ List.filter (fun ((r, _) : C.fact) -> String.length r > 4 && String.sub r 0 4 = "app_") out;
        out
  in
  ignore (tick (("sheet", [ s css ]) :: base));
  let out = ref (tick base) in
  List.iter (fun ev -> ignore (tick (ev :: base)); out := tick base) events;
  (!out, !apps)

(* Changes to a stylesheet and page on the same carried renderer, including
   removing the last use of a selector combinator. *)
let render_changes steps =
  let p = Lazy.force prog in
  let state = ref (C.ist_new 100_000 p.Olart.prog (C.add_facts p.Olart.init [])) in
  let rid = ref 0 in
  let tick facts =
    incr rid;
    let inputs = List.map (fun (n, vs) -> (Olart.intern n, i !rid :: vs))
      (("viewport", [i 400; i 300]) :: facts) in
    match C.ist_tick !state inputs with
    | None -> failwith "incremental renderer out of fuel"
    | Some (((next, _), _), out) -> state := next; out
  in
  List.map (fun (css, els, events) ->
    ignore (tick (("sheet", [s css]) :: ("page_sent", []) :: page_facts els @ events));
    ignore (tick []);
    tick []) steps

let ints vs = List.map (function C.VInt z -> Z.to_int z | _ -> 0) vs

(* fills of a color: (x, y, w, h) *)
let fills out color =
  List.filter_map
    (fun ((r, vs) : C.fact) ->
      match (r, ints vs) with
      | "fill", [ _; x; y; w; h; c; _; _; _; _; _ ] when c = color -> Some (x, y, w, h)
      | _ -> None)
    out

let runs out =
  List.filter_map
    (fun ((r, vs) : C.fact) ->
      match (r, vs) with
      | "text_run", [ _; C.VInt x; C.VInt y; _; C.VStr t; _; _; _; _; _; _; _; _; _ ] -> Some (Z.to_int x, Z.to_int y, t)
      | _ -> None)
    out

let failures = ref 0

let check name cond msg =
  if cond then Printf.printf "ok   %s\n%!" name
  else begin
    incr failures;
    Printf.printf "FAIL %s: %s\n%!" name msg
  end

let show_rects l = String.concat " " (List.map (fun (x, y, w, h) -> Printf.sprintf "(%d,%d %dx%d)" x y w h) l)
let red = 0xFFFF0000
let green = 0xFF00FF00
let blue = 0xFF0000FF

let expect name out color want =
  let got = fills out color in
  check name (List.mem want got) (Printf.sprintf "want %s, got %s" (show_rects [ want ]) (show_rects got))

let () =
  let reset = "body { margin: 0 } div { box-sizing: border-box } " in
  (* Text presence must refresh on insertion/removal, while a different
     nonempty value leaves static and hovered :empty selectors unchanged. *)
  let empty_css = reset ^ ".target { width: 80px; height: 20px; background: #00f } " ^
    ".target:empty { background: #f00 } .target:empty:hover { background: #0f0 } " in
  let empty_steps = ["", false, false, red; "a", false, false, blue;
    "b", false, false, blue; "", false, false, red;
    "", true, false, green; "a", true, false, blue;
    "", true, false, green; "", true, true, blue] in
  let empty_out = render_changes (List.map (fun (text, hover, child, _) ->
    empty_css, [el "div" "target" ~text ~attrs:["class", "target"]] @
      (if child then [el "span" "child" ~parent:"target"] else []),
    ["mouse", [i (if hover then 5 else 399); i 5]]) empty_steps) in
  List.iter2 (fun out (_, _, _, color) ->
    expect "text presence and :empty" out color (0, 0, 8000, 2000)) empty_out empty_steps;
  (* Repeated cells share glyph resolution, including missing widths,
     arrival/replacement/removal of metrics and different fonts. *)
  let glyph_css = reset ^ "div { display: inline-block; font-size: 10px; line-height: 10px } " ^
    ".a { background: #00f } .b { background: #f00 } .c { background: #0f0; font-weight: 700 } " in
  let glyph_els = [el "div" "a" ~text:"aa" ~attrs:["class", "a"];
    el "div" "b" ~text:"aaa" ~attrs:["class", "b"];
    el "div" "c" ~text:"a" ~attrs:["class", "c"]] in
  let metrics font width = "glyph", [i font; s "a"; i width] in
  let glyph_steps = [[], 1100, 550, [2600;3800];
    [metrics 2600 1000], 2000, 550, [3800];
    [metrics 2600 800; metrics 3800 1200], 1600, 1200, [];
    ["glyphs_sent", []], 1100, 550, [2600;3800]] in
  let glyph_out = render_changes (List.map (fun (events, _, _, _) -> glyph_css, glyph_els, events) glyph_steps) in
  List.iter2 (fun out (_, regular, bold, missing) ->
    List.iter (fun (color, width) -> check "shared glyph width"
      (List.exists (fun (_,_,w,_) -> w = width) (fills out color)) (show_rects (fills out color)))
      [blue, regular; green, bold];
    let needs = List.filter_map (function "need_glyph", [C.VInt f; C.VStr "a"] -> Some (Z.to_int f) | _ -> None) out in
    check "shared missing glyph requests" (List.sort compare needs = missing) "wrong font requests") glyph_out glyph_steps;
  let breaks_css = reset ^ "div { width: 200px; font-size: 10px; line-height: 10px } span { white-space: pre-wrap } " in
  let breaks_out = render_changes (List.map (fun text -> breaks_css,
    [el "div" "parent"; el "span" "child" ~parent:"parent" ~text], []) ["aa\nbb"; "aa bb"; "aa\nbb"]) in
  List.iter2 (fun out count ->
    let ys = runs out |> List.map (fun (_,y,_) -> y) |> List.sort_uniq compare in
    check "inline forced breaks after text edits" (List.length ys = count) "wrong line count") breaks_out [2;1;2];
  (* Equal-width edits reuse intrinsic metrics but must still change paint;
     longer text and a later shorter edit must resize the parent again. *)
  let intrinsic_css = reset ^ ".parent { display: inline-block; background: #00f; font-size: 10px; line-height: 10px } " in
  let intrinsic_steps = ["aa", 1100; "bb", 1100; "bbbb", 2200; "aa", 1100] in
  let intrinsic_out = render_changes (List.map (fun (text, _) -> intrinsic_css,
    [el "div" "parent" ~attrs:["class", "parent"]; el "span" "child" ~parent:"parent" ~text], []) intrinsic_steps) in
  List.iter2 (fun out (text, width) ->
    check "intrinsic metrics after text edits" (List.exists (fun (_,_,w,_) -> w = width) (fills out blue)) "wrong parent width";
    check "paint refreshes with equal intrinsic metrics" (List.exists (fun (_,_,t) -> t = text) (runs out)) "stale text") intrinsic_out intrinsic_steps;
  (* Static requirements must refresh with attributes and the stylesheet;
     positive and negated hover tests must still change with the pointer. *)
  let selector_base = reset ^ ".target { height: 10px; width: 40px; background: #f00 } " in
  let selector_rules = ".target.on:hover:not(.blocked) { background: #0f0 } " ^
    ".target.on:not(:hover):not([disabled]) { background: #00f } " in
  let selector_els cls disabled = [el "div" "target" ~attrs:
    (("class", cls) :: if disabled then ["disabled", ""] else [])] in
  let over = ["mouse", [i 5; i 5]] and away = ["mouse", [i 399; i 299]] in
  let selector_steps = [
    selector_rules, "target on", false, away, blue, "negated hover";
    selector_rules, "target on", false, over, green, "positive hover";
    selector_rules, "target on blocked", false, over, red, "class blocks hover";
    selector_rules, "target on", false, over, green, "class restored";
    selector_rules, "target on", true, away, red, "attribute blocks negated hover";
    selector_rules, "target on", false, away, blue, "attribute removed";
    ".target.on:hover { background: #00f }", "target on", false, over, blue, "stylesheet replaced";
    "", "target on", false, over, red, "dynamic stylesheet removed";
    selector_rules, "target on", false, over, green, "dynamic stylesheet restored"] in
  let selector_out = render_changes (List.map (fun (rules, cls, disabled, events, _, _) ->
    selector_base ^ rules, selector_els cls disabled, events) selector_steps) in
  List.iter2 (fun out (_, _, _, _, color, name) ->
    expect ("selector requirements: " ^ name) out color (0, 0, 4000, 1000)) selector_out selector_steps;
  (* Scope caching must distinguish identical styles under different
     ancestors, search past an unrelated declaration, and refresh on page
     and stylesheet changes. Hover uses the same inherited scope. *)
  let scope_els parent = [
    el "div" "left" ~attrs:["class", "left"];
    el "div" "nested" ~parent:"left" ~attrs:["class", "nested"];
    el "div" "a" ~parent ~attrs:["class", "target"];
    el "div" "right" ~attrs:["class", "right"];
    el "div" "b" ~parent:"right" ~attrs:["class", "target"]] in
  let scope_base = reset ^ ".target { height: 10px; width: var(--size, 50px); " ^
    "background: var(--tone, #00f) } .target:hover { background: var(--hot, #0f0) } " ^
    ".nested { --unrelated: 1 } .right { --tone: #0f0; --size: 90px; --hot: #f00 } " in
  let scope_css = scope_base ^ ".left { --tone: #f00; --size: 70px; --hot: #00f } " in
  let outside = ["mouse", [i 399; i 299]] in
  let scoped = render_changes [
    scope_css, scope_els "nested", outside;
    scope_css, scope_els "nested", ["mouse", [i 5; i 5]];
    scope_css, scope_els "nested", outside;
    scope_base ^ ".left { --tone: #00f; --size: 60px }", scope_els "nested", [];
    scope_base, scope_els "nested", [];
    scope_base, scope_els "nested", ["mouse", [i 5; i 5]];
    scope_css, scope_els "nested", outside;
    scope_css, scope_els "right", [];
    scope_css, scope_els "nested", []] in
  List.iter2 (fun out (name, color, width) ->
    expect ("variable scope: " ^ name) out color (0, 0, width, 1000);
    expect ("variable scope peer: " ^ name) out green (0, 1000, 9000, 1000)) scoped
    ["distinct parents", red, 7000; "hover inherits", blue, 7000;
     "hover ends", red, 7000; "declaration changes", blue, 6000;
     "declaration removed", blue, 5000; "hover fallback", green, 5000;
     "declaration restored", red, 7000; "reparented", green, 9000;
     "parent restored", red, 7000];
  (* Reusing geometry must still gate paint/layers and hit testing by the
     current visibility and opacity, and retain scrolling-layer clips. *)
  let clipped_els = [el "div" "scroll" ~attrs:["class", "scroll"];
    el "div" "space" ~parent:"scroll" ~attrs:["class", "space"];
    el "button" "target" ~parent:"scroll" ~attrs:["class", "target"]] in
  let clipped_css = reset ^ ".scroll { width: 100px; height: 40px; overflow: auto } " ^
    ".space { height: 30px } .target { display: block; box-sizing: border-box; " ^
    "width: 80px; height: 20px; padding: 0; border: 0; background: #f00 } " in
  let visibility_steps = ["", red; ".target { opacity: 0 }", 0;
    ".target { opacity: 0.5 }", 0x7FFF0000;
    ".target { visibility: hidden }", 0; "", red] in
  let painted = render_changes (List.map (fun (extra, _) -> clipped_css ^ extra, clipped_els, []) visibility_steps) in
  let initial_z = List.find_map (function
    | "fill", z :: _ :: _ :: _ :: _ :: c :: _ when c = i red -> Some z
    | _ -> None) (List.hd painted) |> Option.get in
  List.iteri (fun index out ->
    let expected = snd (List.nth visibility_steps index) in
    check (Printf.sprintf "visibility paint %d" index)
      (if expected = 0 then not (List.exists (function "fill", z :: _ -> z = initial_z | _ -> false) out)
       else List.length (fills out expected) = 1) "opacity/visibility did not update paint";
    check (Printf.sprintf "visibility layer %d" index)
      (List.exists (function "zlayer", z :: _ -> z = initial_z | _ -> false) out = (expected <> 0))
      "a hidden box retained or lost its layer mapping") painted;
  List.iter (fun (name, extra, x, y, want) ->
    let _, apps = render (clipped_css ^ extra) clipped_els
      ~events:["press", [i x; i y]; "release", [i x; i y]] in
    check ("clipped hit: " ^ name) (List.mem ("app_click", [s "target"; i 0]) apps = want)
      "hit testing disagreed with the visible/pointer-enabled clipped box")
    ["inside", "", 10, 35, true; "outside", "", 10, 45, false;
     "transparent", ".target { opacity: 0 }", 10, 35, false;
     "hidden", ".target { visibility: hidden }", 10, 35, false;
     "disabled pointer", ".target { pointer-events: none }", 10, 35, false;
     "partial opacity", ".target { opacity: 0.5 }", 10, 35, true];
  (* Shared paint values must survive changing one consumer, removing the
     last consumer, and later reintroducing that value. *)
  let paint_els = [el "div" "a" ~attrs:[("class", "a")];
                   el "div" "b" ~attrs:[("class", "b")]] in
  let paint_css = reset ^ ".a, .b { width: 40px; height: 20px; background: #f00; " ^
    "border: 1px solid #00f; box-shadow: 2px 3px 4px #010203, inset 0 0 0 2px #0f0 } " ^
    ".a:hover { background: #00f } " in
  let paint_steps = [paint_css, paint_els, []; paint_css, paint_els, ["mouse", [i 5; i 5]];
    paint_css, [], ["mouse", [i 399; i 299]]; paint_css, paint_els, []] in
  let painted = render_changes paint_steps in
  List.iter2 (fun (name, expected) out ->
    check ("shared background: " ^ name) (List.length (fills out red) = expected)
      "a shared color was lost or retained after its last use";
    let shadows = List.filter (fun (r, vs) -> r = "bshadow" && List.nth_opt vs 7 = Some (i 0xFF010203)) out in
    check ("shared shadows: " ^ name) (List.length shadows = (if name = "removed" then 0 else 2))
      "shadow layers changed when background consumers changed")
    ["initial", 2; "hover one", 1; "removed", 0; "restored", 2] painted;
  (* currentColor belongs to the gradient's parse key, even when the CSS
     text is shared. Replacing a foreground must invalidate that key. *)
  let gradient_css = reset ^ ".a, .b { width: 40px; height: 20px; " ^
    "background: linear-gradient(currentColor 0%, #000 100%) } .a { color: #f00 } .b { color: #00f } " in
  let gradients = render_changes [gradient_css, paint_els, [];
    gradient_css ^ ".a { color: #0f0 }", paint_els, []] in
  let stops out = List.filter_map (function
    | "gfill", _ :: _ :: C.VInt y :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: C.VStr stops :: _ ->
        Some (Z.to_int y, stops)
    | _ -> None) out in
  List.iter2 (fun (name, color) out ->
    let gs = stops out in
    let starts color = "0:" ^ string_of_int color ^ ";" in
    let has y color = List.exists (fun (yy, value) -> yy = y && String.starts_with ~prefix:(starts color) value) gs in
    check ("gradient currentColor: " ^ name) (has 0 color && has 2000 blue)
      "shared gradient used another element's foreground color")
    ["distinct consumers", red; "foreground changed", green] gradients;
  let sibling_base = reset ^ "div { height: 10px; background: #f00 } " in
  let lead = el "div" "lead" ~attrs:[("class", "lead")] in
  let b = el "div" "b" ~attrs:[("class", "target")] in
  let c = el "div" "c" ~attrs:[("class", "target")] in
  let general = sibling_base ^ ".lead ~ .target { background: #0f0 }" in
  let adjacent = sibling_base ^ ".lead + .target { background: #0f0 }" in
  let dynamic = sibling_base ^ ".lead:hover ~ .target { background: #0f0 }" in
  let changes = render_changes [
    sibling_base, [lead; b; c], [];
    general, [lead; b; c], [];
    adjacent, [lead; b; c], [];
    adjacent, [b; c], [];
    general, [b; c; lead], [];
    dynamic, [lead; b; c], [("mouse", [i 5; i 5])];
    dynamic, [lead; b; c], [("mouse", [i 5; i 50])];
    sibling_base, [lead; b; c], [];
    adjacent, [lead; b; c], []
  ] in
  List.iter2 (fun out (name, rows) ->
    let want = List.map (fun row -> (0, row * 1000, 40000, 1000)) rows in
    let got = fills out green in
    check ("sibling selector: " ^ name) (List.sort compare got = List.sort compare want)
      (Printf.sprintf "want %s, got %s" (show_rects want) (show_rects got))) changes
    ["initially unused", []; "general added", [1; 2]; "replaced by adjacent", [1];
     "leading sibling removed", []; "leading sibling moved after targets", [];
     "hover on leading sibling", [1; 2]; "hover ends", [];
     "last combinator removed", []; "adjacent restored", [1]];
  (* blocks stack *)
  let out, _ =
    render (reset ^ ".a { height: 20px; background: #f00 } .b { height: 30px; background: #0f0 }")
      [ el "div" "a" ~attrs:[ ("class", "a") ]; el "div" "b" ~attrs:[ ("class", "b") ] ]
  in
  expect "block: first" out red (0, 0, 40000, 2000);
  expect "block: second below it" out green (0, 2000, 40000, 3000);
  (* flex row: a fixed width, and one that grows into the rest *)
  let out, _ =
    render (reset ^ ".r { display: flex; height: 10px } .x { width: 100px; background: #f00 } .y { flex: 1; background: #0f0 }")
      [ el "div" "r" ~attrs:[ ("class", "r") ];
        el "div" "x" ~parent:"r" ~attrs:[ ("class", "x") ];
        el "div" "y" ~parent:"r" ~attrs:[ ("class", "y") ] ]
  in
  expect "flex: fixed" out red (0, 0, 10000, 1000);
  expect "flex: grows" out green (10000, 0, 30000, 1000);
  (* grid columns *)
  let out, _ =
    render
      (reset ^ ".g { display: grid; grid-template-columns: 100px 1fr; height: 50px } .c1 { background: #f00 } .c2 { background: #0f0 }")
      [ el "div" "g" ~attrs:[ ("class", "g") ];
        el "div" "c1" ~parent:"g" ~attrs:[ ("class", "c1") ];
        el "div" "c2" ~parent:"g" ~attrs:[ ("class", "c2") ] ]
  in
  expect "grid: px column" out red (0, 0, 10000, 5000);
  expect "grid: fr column" out green (10000, 0, 30000, 5000);
  (* centered in both directions *)
  let out, _ =
    render
      (reset ^ ".o { display: flex; justify-content: center; align-items: center; height: 100px } .i { width: 20px; height: 10px; background: #f00 }")
      [ el "div" "o" ~attrs:[ ("class", "o") ]; el "div" "i" ~parent:"o" ~attrs:[ ("class", "i") ] ]
  in
  expect "flex: centered" out red (19000, 4500, 2000, 1000);
  (* absolutely positioned against its parent *)
  let out, _ =
    render
      (reset ^ ".o { position: relative; height: 100px } .i { position: absolute; right: 10px; top: 5px; width: 20px; height: 10px; background: #f00 }")
      [ el "div" "o" ~attrs:[ ("class", "o") ]; el "div" "i" ~parent:"o" ~attrs:[ ("class", "i") ] ]
  in
  expect "absolute: right and top" out red (37000, 500, 2000, 1000);
  (* margins and padding *)
  let out, _ =
    render
      (reset ^ ".o { padding: 10px 20px; background: #00f } .i { margin: 5px; height: 10px; background: #f00 }")
      [ el "div" "o" ~attrs:[ ("class", "o") ]; el "div" "i" ~parent:"o" ~attrs:[ ("class", "i") ] ]
  in
  expect "padding: the box" out blue (0, 0, 40000, 4000);
  expect "margin: inside the padding" out red (2500, 1500, 35000, 1000);
  (* var() and calc() *)
  let out, _ =
    render (reset ^ ":root { --c: #123456 } .a { height: 10px; width: calc(100% - 50px); background: var(--c) }")
      [ el "div" "a" ~attrs:[ ("class", "a") ] ]
  in
  expect "var() and calc()" out 0xFF123456 (0, 0, 35000, 1000);
  (* min() against the window *)
  let out, _ =
    render (reset ^ ".a { height: 10px; width: min(500px, calc(100vw - 32px)); background: #f00 }")
      [ el "div" "a" ~attrs:[ ("class", "a") ] ]
  in
  expect "min() with vw" out red (0, 0, 36800, 1000);
  (* display: none takes the subtree *)
  let out, _ =
    render (reset ^ ".a { display: none } .b { height: 10px; background: #f00 }")
      [ el "div" "a" ~attrs:[ ("class", "a") ]; el "div" "b" ~parent:"a" ~attrs:[ ("class", "b") ] ]
  in
  check "display: none" (fills out red = []) "drawn";
  (* text wraps at its box's width *)
  let out, _ =
    render (reset ^ ".t { width: 60px; font-size: 10px; line-height: 10px }")
      [ el "div" "t" ~text:"aa bb cc dd" ~attrs:[ ("class", "t") ] ]
  in
  let rs = runs out in
  check "text: wrapped" (List.mem (0, 0, "aa bb cc") rs && List.mem (0, 1000, "dd") rs)
    (String.concat "; " (List.map (fun (x, y, t) -> Printf.sprintf "%d,%d %S" x y t) rs));
  (* ::before content *)
  let out, _ =
    render (reset ^ ".a::before { content: \"> \" } .a { font-size: 10px }")
      [ el "div" "a" ~text:"x" ~attrs:[ ("class", "a") ] ]
  in
  check "::before" (List.exists (fun (_, _, t) -> t = ">") (runs out)) "no > drawn";
  (* hover restyles *)
  let css = reset ^ ".a { height: 10px; background: #f00 } .a:hover { background: #0f0 }" in
  let els = [ el "div" "a" ~attrs:[ ("class", "a") ] ] in
  let out, _ = render css els ~events:[ ("mouse", [ i 5; i 5 ]) ] in
  expect "hover" out green (0, 0, 40000, 1000);
  let out, _ = render css els ~events:[ ("mouse", [ i 5; i 5 ]); ("mouse", [ i 5; i 50 ]) ] in
  expect "hover ends" out red (0, 0, 40000, 1000);
  (* a click on a button (26 px tall: 20 px of content, then its padding and
     border); none on what is not clickable *)
  let els = [ el "button" "b" ~text:"Go"; el "div" "d" ~text:"plain" ] in
  let _, apps = render (reset ^ "button { display: block; height: 20px }") els
      ~events:[ ("press", [ i 5; i 5 ]); ("release", [ i 5; i 5 ]) ] in
  check "click" (List.mem ("app_click", [ s "b"; i 0 ]) apps) "no click";
  let _, apps = render (reset ^ "button { display: block; height: 20px }") els
      ~events:[ ("press", [ i 5; i 35 ]); ("release", [ i 5; i 35 ]) ] in
  check "no click on text" (not (List.exists (fun ((r, _) : C.fact) -> r = "app_click") apps))
    (String.concat ", " (List.map (fun ((r, vs) : C.fact) -> r ^ "(" ^ String.concat "," (List.map (function C.VStr x -> x | C.VInt z -> Z.to_string z | _ -> "?") vs) ^ ")") apps));
  let _, apps = render (reset ^ "button { display: block; height: 20px }") els
      ~events:[ ("press", [ i 5; i 5 ]); ("release", [ i 5; i 35 ]) ] in
  check "no click when let go elsewhere" (not (List.exists (fun ((r, _) : C.fact) -> r = "app_click") apps)) "a click";
  (* typing into a field, and a form's submission with it *)
  let els =
    [ el "form" "f"; el "input" "q" ~parent:"f" ~attrs:[ ("name", "q"); ("data-edit", "") ] ]
  in
  let out, apps =
    render (reset ^ "input { display: block; height: 20px; width: 100px }") els
      ~events:[ ("press", [ i 5; i 5 ]); ("release", [ i 5; i 5 ]); ("typed", [ s "hi" ]); ("keypress", [ s "enter" ]) ]
  in
  check "typing: edited" (List.mem ("app_edited", [ s "q"; i 0; s "hi"; i 2; i 2 ]) apps) "no edited";
  check "typing: submitted" (List.mem ("app_submitted", [ s "f"; i 0 ]) apps) "not submitted";
  check "typing: field" (List.mem ("app_field", [ s "q"; s "hi" ]) apps) "no field";
  ignore out;
  (* Tab moves the focus to the next field *)
  let els =
    [ el "input" "a" ~attrs:[ ("data-edit", "") ]; el "input" "b" ~attrs:[ ("data-edit", "") ] ]
  in
  let _, apps =
    render (reset ^ "input { display: block; height: 20px; width: 100px }") els
      ~events:[ ("press", [ i 5; i 5 ]); ("release", [ i 5; i 5 ]); ("keypress", [ s "tab" ]); ("typed", [ s "x" ]) ]
  in
  check "tab" (List.mem ("app_edited", [ s "b"; i 0; s "x"; i 1; i 1 ]) apps) "the second field did not get the text";
  (* a flex row of no set height grows to an item whose text wraps *)
  let out, _ =
    render (reset ^ ".r { display: flex; background: #00f } .p { width: 60px; font-size: 10px; line-height: 10px } .after { height: 10px; background: #f00 }")
      [ el "div" "r" ~attrs:[ ("class", "r") ]; el "div" "p" ~parent:"r" ~text:"aa bb cc dd" ~attrs:[ ("class", "p") ];
        el "div" "after" ~attrs:[ ("class", "after") ] ]
  in
  expect "flex row: as tall as wrapped text" out blue (0, 0, 40000, 2000);
  expect "flex row: what follows it" out red (0, 2000, 40000, 1000);
  (* A project card: a flexing list must keep room for its rows before the
     footer. Its zero flex basis does not make its automatic minimum zero.
     Checked against Chromium, including short cards and explicit opt-outs. *)
  let card_css = reset ^
    ".grid { display: grid; grid-template-columns: 200px 200px } " ^
    ".card { display: flex; flex-direction: column; min-height: 100px; gap: 5px; padding: 10px; background: #00f } " ^
    ".head { height: 20px; flex-shrink: 0 } " ^
    ".list { display: flex; flex-direction: column; flex: 1; gap: 5px; background: #0f0 } " ^
    ".row { height: 20px; flex-shrink: 0 } " ^
    ".foot { height: 10px; flex-shrink: 0; background: #f00 } " in
  let card_els n =
    [ el "div" "grid" ~attrs:[ ("class", "grid") ];
      el "div" "card" ~parent:"grid" ~attrs:[ ("class", "card") ];
      el "div" "head" ~parent:"card" ~attrs:[ ("class", "head") ];
      el "div" "list" ~parent:"card" ~attrs:[ ("class", "list") ] ]
    @ List.init n (fun k -> el "div" "row" ~parent:"list" ~key:k ~attrs:[ ("class", "row") ])
    @ [ el "div" "foot" ~parent:"card" ~attrs:[ ("class", "foot") ];
        el "div" "peer" ~parent:"grid" ~attrs:[ ("class", "card") ] ] in
  List.iter (fun n ->
    let out, _ = render card_css (card_els n) in
    let content = max 0 (n * 25 - 5) in
    let list_h = max 40 content in
    let card_h = 60 + list_h in
    let name s = Printf.sprintf "flex column: %d rows, %s" n s in
    expect (name "list holds its content") out green (1000, 3500, 18000, list_h * 100);
    expect (name "footer below the list") out red (1000, (40 + list_h) * 100, 18000, 1000);
    expect (name "card grows past its minimum") out blue (0, 0, 20000, card_h * 100);
    expect (name "grid peer stretches") out blue (20000, 0, 20000, card_h * 100)) [ 0; 1; 3; 6 ];
  List.iter (fun (name, extra, list_h) ->
    let out, _ = render (card_css ^ ".card { height: 100px } " ^ extra) (card_els 3) in
    expect ("flex column: " ^ name) out green (1000, 3500, 18000, list_h * 100);
    expect ("flex column: footer after " ^ name) out red (1000, (40 + list_h) * 100, 18000, 1000))
    [ ("automatic minimum in a fixed height", "", 70);
      ("explicit zero minimum", ".list { min-height: 0 }", 40);
      ("scrollable list may shrink", ".list { overflow: auto; scrollbar-width: none }", 40);
      ("specified height caps the minimum", ".list { height: 30px }", 40);
      ("maximum height caps the minimum", ".list { max-height: 40px }", 40) ];
  (* Windowing: the rows of a long list far from what is seen are skipped
     (no children, no paint), keep the list's extent, come back when
     scrolled to (after the draw that asks for them), and are hit where
     they are drawn. *)
  let win_css = reset ^
    ".list { width: 300px; height: 100px; overflow: auto; scrollbar-width: none } " ^
    ".row { height: 20px; background: #00f } .dot { width: 10px; height: 10px; background: #0f0 } " in
  let win_els n =
    el "div" "list" ~attrs:[ ("class", "list") ]
    :: List.concat (List.init n (fun k ->
         [ el "div" "row" ~parent:"list" ~key:k ~attrs:[ ("class", "row"); ("data-click", "") ];
           el "div" "dot" ~parent:"row" ~pkey:k ~key:k ~attrs:[ ("class", "dot") ] ])) in
  let win_run n evs =
    let p = Lazy.force prog in
    let st = ref (C.add_facts p.Olart.init []) in
    let rid = ref 0 and apps = ref [] and out = ref [] in
    let base = page_facts (win_els n) @ [ ("viewport", [ i 400; i 300 ]) ] in
    let tick facts =
      incr rid;
      let inputs = List.map (fun (nm, vs) -> (Olart.intern nm, i !rid :: vs)) facts in
      match C.tick 100_000 p.Olart.prog !st inputs with
      | None -> failwith "out of fuel"
      | Some (st', o) ->
          st := st'; out := o;
          apps := !apps @ List.filter (fun ((r, _) : C.fact) -> r = "app_click") o;
          List.exists (fun ((r, _) : C.fact) -> r = "again") o in
    (* as the host: a draw is ticks until none asks for another (at most five) *)
    let draw facts =
      let rec go k fs = if tick fs && k < 4 then go (k + 1) base in
      go 0 facts in
    draw (("sheet", [ s win_css ]) :: base);
    List.iter (fun ev -> draw (ev :: base)) evs;
    (!out, !apps) in
  let has out color r = List.mem r (fills out color) in
  let out, _ = win_run 60 [] in
  check "windowing: a row in view is drawn" (has out blue (0, 0, 30000, 2000)) (show_rects (fills out blue));
  check "windowing: and its child" (has out green (0, 0, 1000, 1000)) (show_rects (fills out green));
  check "windowing: a far row is not painted" (not (has out blue (0, 59 * 2000, 30000, 2000))) "row 59 painted";
  check "windowing: nor its child" (not (has out green (0, 59 * 2000, 1000, 1000))) "row 59's child painted";
  check "windowing: fewer rows than the list has" (List.length (fills out green) < 60 && List.length (fills out green) >= 5)
    (string_of_int (List.length (fills out green)));
  (* the wheel, far past the end: the offset stops at content - room = 200 * 20 - 100 *)
  let out, _ = win_run 200 [ ("wheel", [ i 50; i 50; i 5000 ]) ] in
  let off = List.find_map (fun ((r, vs) : C.fact) -> match (r, vs) with
    | "layer_off", [ C.VStr "list"; _; C.VInt o ] -> Some (Z.to_int o) | _ -> None) out in
  check "windowing: the list's extent is that of all its rows" (off = Some 390000)
    (match off with Some o -> string_of_int o | None -> "no offset");
  check "windowing: the last row is drawn when scrolled to" (has out blue (0, 199 * 2000, 30000, 2000)) (show_rects (fills out blue));
  check "windowing: with its child" (has out green (0, 199 * 2000, 1000, 1000)) (show_rects (fills out green));
  check "windowing: still fewer rows than the list has" (List.length (fills out green) < 200) "all rows drawn";
  (* a click where the last row is on the screen (its top at 3980 - 3900 = 80) *)
  let _, apps = win_run 200 [ ("wheel", [ i 50; i 50; i 5000 ]); ("mouse", [ i 50; i 90 ]); ("press", [ i 50; i 90 ]); ("release", [ i 50; i 90 ]) ] in
  check "windowing: a click lands on the row drawn there"
    (List.exists (fun ((_, vs) : C.fact) -> match vs with [ C.VStr "row"; C.VInt k ] -> Z.to_int k = 199 | _ -> false) apps)
    (String.concat " " (List.map (fun ((_, vs) : C.fact) -> match vs with [ C.VStr k; C.VInt y ] -> k ^ Z.to_string y | _ -> "?") apps));
  (* a short list is not windowed: every row is drawn at once *)
  let out, _ = win_run 10 [] in
  check "windowing: a short list is drawn whole" (List.length (fills out green) = 10) (string_of_int (List.length (fills out green)));
  if !failures > 0 then (Printf.printf "%d failed\n" !failures; exit 1) else print_endline "all passed"
