(* The typed tags of a page: <Row gap=8>, <Label color=muted>, <List row-height=44>.

   A tag that starts with a capital letter is one of a closed set, each with
   its own attributes, and each attribute with a type: a number of pixels, one
   of a few words, a colour, a flag, or a text. An unknown tag, an unknown
   attribute or a value of the wrong type is a compile error. A tag in lower
   case is still the HTML element of that name, with any attributes.

   [lower] writes a typed element as the HTML element that draws it: a plain
   tag, its HTML attributes, and one style attribute made here from a fixed
   table. Nothing a program writes reaches the style as text: a number goes
   through show, and a computed word picks one of the table's texts. Colours
   are names (--ol-NAME on the page, with a default here) or #hex. *)
open Ast

(* For a host that draws the typed tags itself (runtime/nativeui), they are
   not written as HTML: an element keeps its tag (the node fact's tag is Row,
   Label, ...) and each attribute is an attr fact of its own name, with its
   value as text: a number's digits, a word, a colour's name or #hex, "true"
   or "false", and "" for a flag. The checks are the same. OL_UI=native, or
   the host sets this. *)
let native = ref (Sys.getenv_opt "OL_UI" = Some "native")

let is_typed (tag : string) = tag <> "" && match tag.[0] with 'A' .. 'Z' -> true | _ -> false

(* how a tag's name is kept: a typed tag as written, an HTML one in lower case *)
let tag_name (s : string) = if is_typed s then s else String.lowercase_ascii s

(* ---------- the types of attributes ---------- *)

type kind =
  | Int of (string * string) list (* a whole number n: each (before, after) is the style before ^ n ^ after *)
  | Size of string (* a number of pixels, or fill *)
  | Enum of (string * string) list (* one of these words: its style *)
  | Color of string * string (* a colour c: the style before ^ c ^ after *)
  | Flag of string (* written or not: its style *)
  | Html of string (* a text: the HTML attribute of this name *)
  | HtmlInt of string (* a whole number: the HTML attribute *)
  | HtmlEnum of string * string list (* one of these words: the HTML attribute *)
  | HtmlBool of string (* written, or {a bool}: the HTML attribute, there or not *)
  | HtmlFlag of string (* written or not: the HTML attribute, with no value *)
  | Click (* written or not: a click on it is click(kind, key) *)
  | RowHeight (* <List>: every row this tall, drawn only while in view *)
  | Pct of string (* a whole number of hundredths of what holds it: the style prop:N% *)
  | Weight (* how heavy the letters are: normal, medium, semibold, bold, or 100 to 900 *)
  | HtmlConst of string * string (* written or not: the HTML attribute, with this value *)
  | Only of kind (* for a host that draws the tags itself: a page in a browser has no style for it *)

let px prop = Int [ (prop ^ ":", "px") ]

let colors =
  [ ("text", "#1f2328"); ("muted", "#6b7280"); ("accent", "#2563eb"); ("danger", "#dc2626"); ("ok", "#16a34a");
    ("warn", "#d97706"); ("surface", "#ffffff"); ("raised", "#f3f4f6"); ("line", "#d1d5db"); ("on-accent", "#ffffff") ]

(* the colours a program names itself, with <Theme NAME=#hex .../> (Elab.expand_pages finds them) *)
let extra_colors : string list ref = ref []

let color_css name =
  if name = "none" then "transparent"
  else match List.assoc_opt name colors with Some d -> Printf.sprintf "var(--ol-%s,%s)" name d | None -> Printf.sprintf "var(--ol-%s)" name

let color_names () = List.map fst colors @ [ "none" ] @ List.filter (fun c -> not (List.mem_assoc c colors)) !extra_colors

let is_hex s =
  let n = String.length s in
  (n = 4 || n = 7 || n = 9)
  && s.[0] = '#'
  && String.for_all (function '0' .. '9' | 'a' .. 'f' | 'A' .. 'F' -> true | _ -> false) (String.sub s 1 (n - 1))

(* every typed tag takes these *)
let common =
  [ ("grow", Int [ ("flex-grow:", "") ]);
    ("shrink", Int [ ("flex-shrink:", "") ]);
    ("width", Size "width");
    ("height", Size "height");
    ("min-width", px "min-width");
    ("max-width", px "max-width");
    ("min-height", px "min-height");
    ("max-height", px "max-height");
    ("pad", px "padding");
    ("pad-x", Int [ ("padding-left:", "px"); ("padding-right:", "px") ]);
    ("pad-y", Int [ ("padding-top:", "px"); ("padding-bottom:", "px") ]);
    ("pad-left", px "padding-left");
    ("pad-right", px "padding-right");
    ("pad-top", px "padding-top");
    ("pad-bottom", px "padding-bottom");
    ("bg", Color ("background:", ""));
    ("color", Color ("color:", ""));
    ("border", Color ("border:1px solid ", ""));
    ("radius", px "border-radius");
    ("self", Enum [ ("start", "align-self:flex-start"); ("center", "align-self:center"); ("end", "align-self:flex-end"); ("stretch", "align-self:stretch") ]);
    ("title", Html "title");
    ("label", Html "aria-label");
    ("class", Html "class");
    ("hidden", HtmlBool "hidden");
    ("click", Click);
    ("width-percent", Pct "width");
    ("height-percent", Pct "height");
    ("max-width-percent", Pct "max-width");
    ("max-height-percent", Pct "max-height");
    ("opacity", Int [ ("opacity:calc(", " / 100)") ]);
    ("border-top", Color ("border-top:1px solid ", ""));
    ("border-bottom", Color ("border-bottom:1px solid ", ""));
    ("border-left", Color ("border-left:1px solid ", ""));
    ("border-right", Color ("border-right:1px solid ", ""));
    ("border-width", px "border-width");
    ("dashed", Flag "border-style:dashed");
    ("radius-top", Int [ ("border-radius:", "px "); ("", "px 0 0") ]);
    ("shadow", Enum [ ("small", "box-shadow:0 2px 8px #0004"); ("medium", "box-shadow:0 8px 24px #0005"); ("large", "box-shadow:0 14px 40px #0006") ]);
    ("cursor", Enum [ ("default", "cursor:default"); ("pointer", "cursor:pointer"); ("text", "cursor:text"); ("grab", "cursor:grab") ]);
    ("keys", Html "data-keys");
    ("focusable", HtmlConst ("tabindex", "0"));
    ("autofocus", HtmlFlag "autofocus");
    ("window", HtmlEnum ("data-window", [ "drag"; "min"; "max"; "close" ]));
    ("drag", HtmlFlag "data-drag-out");
    ("drag-label", Html "data-drag-label");
    ("drag-hint", Html "data-drag-hint");
    ("drop", Html "data-drop");
    (* what follows is for a host that draws the tags: a style attribute cannot say it *)
    ("hover-bg", Only (Color ("", "")));
    ("hover-color", Only (Color ("", "")));
    ("hover-border", Only (Color ("", "")));
    ("hover-group", Only (Flag ""));
    ("reveal", Only (Flag ""));
    (* its background shades from bg to bg-to, along bg-angle (degrees: 180 is downwards, 90 to the right) *)
    ("bg-to", Only (Color ("", "")));
    ("bg-angle", Only (Int [ ("", "") ]));
    (* a soft light of that colour, from the point (glow-x, glow-y), in hundredths of its box, out to glow-size hundredths *)
    ("glow", Only (Color ("", "")));
    ("glow-x", Only (Int [ ("", "") ]));
    ("glow-y", Only (Int [ ("", "") ]));
    ("glow-size", Only (Int [ ("", "") ]));
    (* a halo of that colour around it, ring-width wide (3 unless given) *)
    ("ring", Only (Color ("", "")));
    ("ring-width", Only (Int [ ("", "") ]));
    (* pulse: a ring that spreads from it and fades, again and again (slow: every 1.6 s; fast: every 1.1 s); blink: there half of the time *)
    ("pulse", Only (Enum [ ("none", ""); ("slow", ""); ("fast", "") ]));
    ("blink", Only (Flag ""));
    ("selectable", Only (Flag ""));
    (* when it becomes true: the list or scroll it is in shows this element *)
    ("scroll-to", Only (HtmlBool "")) ]

let flow =
  [ ("gap", px "gap");
    ("align", Enum [ ("start", "align-items:flex-start"); ("center", "align-items:center"); ("end", "align-items:flex-end"); ("stretch", "align-items:stretch"); ("baseline", "align-items:baseline") ]);
    ("justify", Enum [ ("start", "justify-content:flex-start"); ("center", "justify-content:center"); ("end", "justify-content:flex-end"); ("between", "justify-content:space-between"); ("around", "justify-content:space-around") ]);
    ("wrap", Flag "flex-wrap:wrap") ]

let words =
  [ ("size", px "font-size");
    ("weight", Weight);
    (* between its text and the elements it holds *)
    ("gap", px "gap");
    ("upper", Flag "text-transform:uppercase");
    ("spacing", Int [ ("letter-spacing:calc(", "em / 100)") ]);
    ("line-height", px "line-height");
    ("lines", Int [ ("display:-webkit-box;-webkit-box-orient:vertical;overflow:hidden;-webkit-line-clamp:", "") ]);
    ("truncate-start", Flag "overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0;direction:rtl;text-align:left");
    ("underline", Flag "text-decoration:underline");
    ("strike", Flag "text-decoration:line-through");
    ("tone", Color ("color:", ""));
    ("align", Enum [ ("start", "text-align:start"); ("center", "text-align:center"); ("end", "text-align:end") ]);
    ("mono", Flag "font-family:ui-monospace,SFMono-Regular,Consolas,monospace");
    ("italic", Flag "font-style:italic");
    ("nowrap", Flag "white-space:nowrap");
    ("pre", Flag "white-space:pre-wrap");
    ("truncate", Flag "overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0") ]

type shape = Holds | Words | Empty (* what goes inside: elements; text and elements; nothing *)

type spec = { html : string; base : string; attrs : (string * kind) list; shape : shape; needs : string list }

let filled before = Printf.sprintf "%sbackground:var(--ol-%s);color:var(--ol-on-accent,#ffffff);border:1px solid transparent;border-radius:6px;padding:4px 10px;cursor:pointer" before

let tags : (string * spec) list =
  [ ("Row", { html = "div"; base = "display:flex;flex-direction:row;min-width:0"; attrs = flow; shape = Holds; needs = [] });
    ("Column", { html = "div"; base = "display:flex;flex-direction:column;min-width:0"; attrs = flow; shape = Holds; needs = [] });
    ( "Grid",
      { html = "div";
        base = "display:grid";
        attrs =
          [ ("columns", Int [ ("grid-template-columns:repeat(", ",minmax(0,1fr))") ]);
            ("min-column", Int [ ("grid-template-columns:repeat(auto-fill,minmax(", "px,1fr))") ]);
            ("gap", px "gap");
            ("align", Enum [ ("start", "align-items:start"); ("center", "align-items:center"); ("end", "align-items:end"); ("stretch", "align-items:stretch") ]) ];
        shape = Holds;
        needs = [] } );
    ( "Scroll",
      { html = "div";
        base = "overflow:auto;min-width:0;min-height:0";
        attrs =
          [ ("axis", Enum [ ("both", "overflow:auto"); ("y", "overflow-x:hidden;overflow-y:auto"); ("x", "overflow-x:auto;overflow-y:hidden") ]);
            ("wheel-x", HtmlFlag "data-wheel-x") ]
          @ flow
          @ [ ("down", Flag "display:flex;flex-direction:column"); ("across", Flag "display:flex;flex-direction:row") ];
        shape = Holds;
        needs = [] } );
    ( "List",
      { html = "div";
        base = "display:flex;flex-direction:column;overflow-x:hidden;overflow-y:auto;min-height:0;min-width:0";
        attrs = [ ("row-height", RowHeight); ("gap", px "gap") ];
        shape = Holds;
        needs = [] } );
    ("Box", { html = "div"; base = "min-width:0"; attrs = []; shape = Holds; needs = [] });
    ( "Form",
      { html = "form";
        base = "display:flex;flex-direction:column;margin:0;min-width:0";
        attrs = ("row", Flag "flex-direction:row") :: flow;
        shape = Holds;
        needs = [] } );
    ("Label", { html = "span"; base = ""; attrs = words; shape = Words; needs = [] });
    ("Link", { html = "a"; base = ""; attrs = ("href", Html "href") :: words; shape = Words; needs = [ "href" ] });
    ( "Button",
      { html = "button";
        base = "font:inherit";
        attrs =
          [ ( "kind",
              Enum
                [ ("normal", "");
                  ("primary", filled "" "accent,#2563eb");
                  ("danger", filled "" "danger,#dc2626");
                  ("plain", "background:none;border:none;padding:0;color:inherit;text-align:inherit;cursor:pointer") ] );
            ("disabled", HtmlBool "disabled");
            ("name", Html "name");
            ("value", Html "value");
            (* in a form: this button sends it *)
            ("submit", HtmlConst ("type", "submit")) ]
          @ words;
        shape = Words;
        needs = [] } );
    ( "Field",
      { html = "input";
        base = "font:inherit;min-width:0";
        attrs =
          [ ("name", Html "name");
            ("value", Html "value");
            ("placeholder", Html "placeholder");
            ("type", HtmlEnum ("type", [ "text"; "password"; "number"; "search"; "email"; "url"; "tel" ]));
            ("max-length", HtmlInt "maxlength");
            ("autocomplete", HtmlEnum ("autocomplete", [ "off"; "on" ]));
            ("disabled", HtmlBool "disabled");
            ("readonly", HtmlBool "readonly");
            ("required", HtmlBool "required");
            ("edit", HtmlFlag "data-edit");
            ("size", px "font-size");
            ("mono", Flag "font-family:ui-monospace,SFMono-Regular,Consolas,monospace") ];
        shape = Empty;
        needs = [] } );
    ( "Image",
      { html = "img";
        base = "display:block;max-width:100%";
        attrs = [ ("src", Html "src"); ("alt", Html "alt"); ("fit", Enum [ ("cover", "object-fit:cover"); ("contain", "object-fit:contain"); ("fill", "object-fit:fill") ]) ];
        shape = Empty;
        needs = [ "src"; "alt" ] } );
    ( "Spacer",
      { html = "div"; base = "flex:1 1 0;min-width:0;min-height:0"; attrs = [ ("size", Int [ ("flex:0 0 ", "px") ]) ]; shape = Empty; needs = [] } );
    ( "Divider",
      { html = "div";
        base = "flex:none;align-self:stretch;height:1px;background:var(--ol-line,#d1d5db)";
        attrs = [ ("vertical", Flag "height:auto;width:1px") ];
        shape = Empty;
        needs = [] } );
    ( "Overlay",
      (* out of the flow of what holds it: at the sides given, over its other elements; above: over the whole window *)
      { html = "div";
        base = "position:absolute";
        attrs =
          [ ("top", px "top"); ("right", px "right"); ("bottom", px "bottom"); ("left", px "left"); ("inset", px "inset");
            ("above", Flag "z-index:50") ]
          @ flow
          @ [ ("down", Flag "display:flex;flex-direction:column"); ("across", Flag "display:flex;flex-direction:row") ];
        shape = Holds;
        needs = [] } );
    ( "Modal",
      (* over the whole window, with what it holds laid out as in a column *)
      { html = "div";
        base = "position:fixed;inset:0;z-index:100;display:flex;flex-direction:column";
        attrs = ("scrim", Color ("background:", "")) :: flow;
        shape = Holds;
        needs = [] } );
    ( "Icon",
      { html = "img"; base = "display:block;flex:none"; attrs = [ ("src", Html "src"); ("size", Int [ ("width:", "px"); ("height:", "px") ]) ]; shape = Empty; needs = [ "src" ] } );
    ( "Area",
      { html = "textarea";
        base = "font:inherit;min-width:0;resize:none";
        attrs =
          [ ("name", Html "name");
            ("value", Html "value");
            ("placeholder", Html "placeholder");
            ("rows", HtmlInt "rows");
            ("disabled", HtmlBool "disabled");
            ("readonly", HtmlBool "readonly");
            ("edit", HtmlFlag "data-edit");
            ("size", px "font-size");
            ("no-wrap", HtmlConst ("wrap", "off"));
            ("mono", Flag "font-family:ui-monospace,SFMono-Regular,Consolas,monospace") ];
        shape = Empty;
        needs = [] } );
    ( "Select",
      { html = "select"; base = "font:inherit"; attrs = [ ("name", Html "name"); ("disabled", HtmlBool "disabled") ]; shape = Holds; needs = [] } );
    ("Option", { html = "option"; base = ""; attrs = [ ("value", Html "value"); ("selected", HtmlBool "selected") ]; shape = Words; needs = [] });
    ( "Terminal",
      (* a session's terminal: the host draws its screen there and sends it what is typed *)
      { html = "div"; base = "min-width:0;min-height:0"; attrs = [ ("pty", HtmlInt "data-term") ]; shape = Empty; needs = [ "pty" ] } );
    ( "Web",
      { html = "iframe"; base = "border:0;min-width:0;min-height:0"; attrs = [ ("src", Html "src"); ("load", HtmlFlag "data-load") ]; shape = Empty; needs = [ "src" ] } );
    ( "Dot",
      { html = "span";
        base = "display:inline-block;flex:none;width:8px;height:8px;border-radius:50%;background:currentColor";
        attrs = [ ("size", Int [ ("width:", "px"); ("height:", "px") ]) ];
        shape = Empty;
        needs = [] } ) ]

(* a typed tag that never has contents: <Field name="q"> needs no </Field> *)
let void (tag : string) = tag = "Theme" || match List.assoc_opt tag tags with Some s -> s.shape = Empty | None -> false

(* ---------- messages ---------- *)

let distance a b =
  let la = String.length a and lb = String.length b in
  let d = Array.make_matrix (la + 1) (lb + 1) 0 in
  for i = 0 to la do d.(i).(0) <- i done;
  for j = 0 to lb do d.(0).(j) <- j done;
  for i = 1 to la do
    for j = 1 to lb do
      d.(i).(j) <- min (min (d.(i - 1).(j) + 1) (d.(i).(j - 1) + 1)) (d.(i - 1).(j - 1) + if a.[i - 1] = b.[j - 1] then 0 else 1)
    done
  done;
  d.(la).(lb)

let meant (x : string) (among : string list) =
  let lx = String.lowercase_ascii x in
  match List.filter (fun c -> distance (String.lowercase_ascii c) lx <= max 1 (String.length x / 3)) among with
  | c :: _ -> Printf.sprintf "; did you mean %s?" c
  | [] -> ""

let one_of ws = String.concat ", " ws

(* ---------- values ---------- *)

let str s p = { e = EStr s; pos = p }
let cat a b = { e = EBin ("++", a, b); pos = a.pos }

(* the texts a computed value can be, where they can be read off: the ends of
   its ifs and matches, and of the functions it calls *)
let rec ends fn_body depth (e : expr) : (string * pos) list =
  let go = ends fn_body depth in
  match e.e with
  | EStr s -> [ (s, e.pos) ]
  | EIf (_, a, b) -> go a @ go b
  | ELet (_, _, b) -> go b
  | EMatch (_, a, _, b) -> go a @ go b
  | EMatchCases (_, cs) -> List.concat_map (fun (_, _, b, _) -> go b) cs
  | ECall (f, _) when depth < 8 -> ( match fn_body f with Some b -> ends fn_body (depth + 1) b | None -> [])
  | _ -> []

let whole (s : string) =
  let d = if s <> "" && s.[0] = '-' then String.sub s 1 (String.length s - 1) else s in
  d <> "" && String.length d <= 6 && String.for_all (function '0' .. '9' -> true | _ -> false) d

(* [lower ~fn_body ~fresh ~row el]: the HTML element that draws the typed
   element [el], and the style its rows take (a <List row-height=N>'s; "" when
   it has none). [row]: the style this element takes from the list it is a row
   of. [fresh ()]: a variable name nothing else uses. *)
let lower ~(fn_body : string -> expr option) ~(fresh : unit -> string) ~(row : string) (el : telem) : telem * string =
  let p = el.tpos and tag = el.tag in
  if tag = "Theme" then begin
    (* <Theme accent=#f5c06f line=#1f2633 .../>: the colours of the names, while it is on the page *)
    List.iter
      (fun (a, v) ->
        match v with
        | TStr t when is_hex t -> ()
        | TExpr _ -> ()
        | _ -> error p "%s of <Theme> is a colour written out: %s=#rrggbb (or #rrggbbaa)" a a)
      el.tattrs;
    if !native then (el, "") else ({ el with tag = "span"; tattrs = [ ("hidden", TFlag) ] }, "")
  end
  else
  let spec =
    match List.assoc_opt tag tags with
    | Some s -> s
    | None ->
        let names = List.map fst tags in
        error p "no typed tag <%s>%s (the typed tags: %s; a tag in lower case is an HTML element)" tag (meant tag names) (one_of names)
  in
  let known = spec.attrs @ common in
  (* what goes inside *)
  let rec loose = function
    | TText s -> String.trim s <> ""
    | TTextExpr _ -> true
    | TFor (_, b) | TWith (_, b) | TIf (_, b) -> List.exists loose b
    | TElem _ -> false
  in
  (match spec.shape with
   | Empty -> if el.kids <> [] then error p "<%s> has nothing inside it: write <%s .../>" tag tag
   | Holds -> if List.exists loose el.kids then error p "<%s> holds elements, not text: put the text in a <Label>" tag
   | Words -> ());
  List.iter
    (fun need -> if not (List.mem_assoc need el.tattrs) then error p "<%s> needs %s" tag need)
    spec.needs;
  let style = ref [] (* newest first: `S of a text, `D of a computed one *) in
  let html = ref [] in
  let rows = ref "" in
  let s x = if x <> "" then style := `S x :: !style in
  let seen = Hashtbl.create 8 in
  (* a computed word: the text [table] has for it, and "" for any other *)
  let pick ?(also = fun (_ : string) -> false) (e : expr) (table : (string * string) list) (what : string) =
    List.iter
      (fun (v, vp) ->
        if not (List.mem_assoc v table || also v) then
          error vp "%s of <%s> is one of %s, not \"%s\"%s" what tag (one_of (List.map fst table)) v (meant v (List.map fst table)))
      (ends fn_body 0 e);
    let x = fresh () in
    let v = { e = EVar x; pos = e.pos } in
    let chain =
      List.fold_right
        (fun (word, text) rest -> { e = EIf ({ e = EBin ("==", v, str word e.pos); pos = e.pos }, str text e.pos, rest); pos = e.pos })
        table (str "" e.pos)
    in
    { e = ELet (x, e, chain); pos = e.pos }
  in
  let number a (v : tattr) : [ `N of string | `E of expr ] =
    match v with
    | TStr t when whole t -> `N (string_of_int (int_of_string t))
    | TStr t -> error p "%s of <%s> is a whole number (%s=8, or %s={...}), not \"%s\"" a tag a a t
    | TExpr e -> `E { e = ECall ("show", [ e ]); pos = e.pos }
    | TFlag -> error p "%s of <%s> needs a number: %s=8" a tag a
  in
  let ints a v parts =
    match number a v with
    | `N n -> List.iter (fun (before, after) -> s (before ^ n ^ after)) parts
    | `E e -> List.iter (fun (before, after) -> style := `D (cat (cat (str before p) e) (str after p)) :: !style) parts
  in
  List.iter
    (fun (a, v) ->
      if a = "order" then ()
      else begin
        if Hashtbl.mem seen a then error p "<%s> is given %s twice" tag a;
        Hashtbl.replace seen a ();
        let kind =
          match List.assoc_opt a known with
          | Some k -> k
          | None ->
              let names = List.sort_uniq compare (List.map fst known) in
              error p "<%s> has no attribute %s%s (its attributes: %s)" tag a (meant a names) (one_of names)
        in
        let word what table =
          match v with
          | TStr t when List.mem_assoc t table -> `W t
          | TStr t -> error p "%s of <%s> is one of %s, not %s%s" what tag (one_of (List.map fst table)) t (meant t (List.map fst table))
          | TExpr e -> let chain = pick e table what in `E (if !native then e else chain)
          | TFlag -> error p "%s of <%s> needs a value: one of %s" what tag (one_of (List.map fst table))
        in
        let flag () =
          match v with
          | TFlag -> ()
          | _ -> error p "%s of <%s> is written or left out (it takes no value): to choose, write the element under {if ...} both ways" a tag
        in
        let kind, quiet = match kind with Only k -> (k, not !native) | k -> (k, false) in
        let style0 = !style and html0 = !html in
        let own v = html := (a, v) :: !html in
        let weights = [ ("normal", "400"); ("medium", "500"); ("semibold", "600"); ("bold", "700") ] in
        (match kind with
        | Only _ -> ()
        | Pct prop -> (
            match (number a v, !native) with
            | `N n, true -> own (TStr n)
            | `E e, true -> own (TExpr e)
            | `N n, false -> s (prop ^ ":" ^ n ^ "%")
            | `E e, false -> style := `D (cat (cat (str (prop ^ ":") p) e) (str "%" p)) :: !style)
        | Weight -> (
            match v with
            | TStr t when List.mem_assoc t weights -> if !native then own (TStr (List.assoc t weights)) else s ("font-weight:" ^ List.assoc t weights)
            | TStr t when whole t && int_of_string t >= 100 && int_of_string t <= 900 -> if !native then own (TStr t) else s ("font-weight:" ^ t)
            | TStr t -> error p "weight of <%s> is one of %s, or a number from 100 to 900; not %s" tag (one_of (List.map fst weights)) t
            | TExpr _ -> (
                match word a (List.map (fun (w, n) -> (w, "font-weight:" ^ n)) weights) with
                | `E e -> if !native then own (TExpr e) else style := `D e :: !style
                | `W _ -> ())
            | TFlag -> error p "weight of <%s> needs a value: one of %s" tag (one_of (List.map fst weights)))
        | HtmlConst (name, value) -> flag (); if !native then own TFlag else html := (name, TStr value) :: !html
        | (Int _ | HtmlInt _) when !native -> ( match number a v with `N n -> own (TStr n) | `E e -> own (TExpr e))
        | Size _ when !native -> (
            match v with
            | TStr "fill" -> own v
            | TStr t when not (whole t) -> error p "%s of <%s> is a number of pixels or fill, not \"%s\"" a tag t
            | _ -> ( match number a v with `N n -> own (TStr n) | `E e -> own (TExpr e)))
        | Enum table when !native -> ( match word a table with `W t -> own (TStr t) | `E e -> own (TExpr e))
        | HtmlEnum (_, ws) when !native -> (
            match word a (List.map (fun w -> (w, w)) ws) with `W t -> own (TStr t) | `E e -> own (TExpr e))
        | Color _ when !native -> (
            match v with
            | TStr t when is_hex t -> own (TStr (String.lowercase_ascii t))
            | TStr t when not (List.mem t (color_names ())) ->
                error p "%s of <%s> is a colour: one of %s, or #rrggbb; not %s%s" a tag (one_of (color_names ())) t (meant t (color_names ()))
            | TExpr e -> ignore (pick ~also:is_hex e (List.map (fun c -> (c, c)) (color_names ())) a); own (TExpr e)
            | _ -> ( match word a (List.map (fun c -> (c, c)) (color_names ())) with `W t -> own (TStr t) | `E e -> own (TExpr e)))
        | (Flag _ | HtmlFlag _ | Click) when !native -> flag (); own TFlag
        | Html _ when !native -> (
            match v with
            | TFlag -> error p "%s of <%s> needs a value: %s=\"...\" or %s={...}" a tag a a
            | v -> own v)
        | HtmlBool _ when !native -> (
            match v with
            | TFlag -> own (TStr "true")
            | TExpr e -> own (TExpr { e = EIf (e, str "true" e.pos, str "false" e.pos); pos = e.pos })
            | TStr t -> error p "%s of <%s> is written, left out, or computed (%s={...}); not \"%s\"" a tag a t)
        | RowHeight when !native -> (
            match v with
            | TStr t when whole t -> own (TStr (string_of_int (int_of_string t)))
            | _ -> error p "row-height of <%s> is a whole number written out (row-height=44): every row is that tall" tag)
        | Int parts -> ints a v parts
        | Size prop -> (
            match v with
            | TStr "fill" -> s (prop ^ ":100%")
            | TStr t when not (whole t) -> error p "%s of <%s> is a number of pixels or fill, not \"%s\"" a tag t
            | _ -> ints a v [ (prop ^ ":", "px") ])
        | Enum table -> (
            match word a table with `W t -> s (List.assoc t table) | `E e -> style := `D e :: !style)
        | Color (before, after) -> (
            let table = List.map (fun c -> (c, before ^ color_css c ^ after)) (color_names ()) in
            match v with
            | TStr t when is_hex t -> s (before ^ String.lowercase_ascii t ^ after)
            | TStr t when not (List.mem t (color_names ())) ->
                error p "%s of <%s> is a colour: one of %s, or #rrggbb; not %s%s" a tag (one_of (color_names ())) t (meant t (color_names ()))
            | _ -> ( match word a table with `W t -> s (List.assoc t table) | `E e -> style := `D e :: !style))
        | Flag text -> flag (); s text
        | Html name -> (
            match v with
            | TFlag -> error p "%s of <%s> needs a value: %s=\"...\" or %s={...}" a tag a a
            | v -> html := (name, v) :: !html)
        | HtmlInt name -> (
            match number a v with `N n -> html := (name, TStr n) :: !html | `E e -> html := (name, TExpr e) :: !html)
        | HtmlEnum (name, ws) -> (
            let table = List.map (fun w -> (w, w)) ws in
            match word a table with `W t -> html := (name, TStr t) :: !html | `E e -> html := (name, TExpr e) :: !html)
        | HtmlBool name -> (
            match v with
            | TFlag -> html := (name, TFlag) :: !html
            | TExpr e -> html := (name, TExpr { e = EIf (e, str "true" e.pos, str "false" e.pos); pos = e.pos }) :: !html
            | TStr t -> error p "%s of <%s> is written, left out, or computed (%s={...}); not \"%s\"" a tag a t)
        | HtmlFlag name -> flag (); html := (name, TFlag) :: !html
        | Click ->
            flag ();
            html := ("data-click", TFlag) :: !html;
            s "cursor:pointer"
        | RowHeight -> (
            match v with
            | TStr t when whole t ->
                let n = string_of_int (int_of_string t) in
                rows := Printf.sprintf "flex:none;height:%spx;overflow:hidden;content-visibility:auto;contain-intrinsic-size:auto %spx" n n
            | _ -> error p "row-height of <%s> is a whole number written out (row-height=44): every row is that tall" tag));
        if quiet then begin
          style := style0;
          html := html0
        end
      end)
    el.tattrs;
  (* one style text: the tag's own, the list's for its rows, then the attributes' in the order written *)
  let pieces = (if spec.base <> "" then [ `S spec.base ] else []) @ (if row <> "" then [ `S row ] else []) @ List.rev !style in
  let rec join = function
    | `S a :: `S b :: rest -> join (`S (a ^ ";" ^ b) :: rest)
    | x :: rest -> x :: join rest
    | [] -> []
  in
  let style_attr =
    match join pieces with
    | [] -> []
    | [ `S a ] -> [ ("style", TStr a) ]
    | first :: rest ->
        let ex = function `S a -> str a p | `D e -> e in
        [ ("style", TExpr (List.fold_left (fun acc x -> cat (cat acc (str ";" p)) (ex x)) (ex first) rest)) ]
  in
  let order = List.filter (fun (a, _) -> a = "order") el.tattrs in
  if tag = "Button" && (not !native) && not (List.mem_assoc "type" !html) then html := ("type", TStr "button") :: !html;
  if !native then ({ el with tattrs = List.rev !html @ order }, "")
  else ({ el with tag = spec.html; tattrs = List.rev !html @ style_attr @ order }, !rows)
