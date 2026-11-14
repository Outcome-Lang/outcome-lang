(* Nui: a page of typed tags, laid out and turned into a display list.

   A page written in typed tags (runtime/lang/uitags.ml), compiled with the
   tags kept (Uitags.native), is node, text and attr facts whose tags are Row,
   Label, List, ... and whose attributes are the typed ones. A window's Nui
   keeps what the page does not say: the pointer, the focus, how far each list
   is scrolled, the text in each field. Each draw takes the page, the window's
   size and what happened (a press, a key, text typed), and gives back

     - a display list (olr_win.cpp's: rectangles, runs of text, icons,
       shadows), in paint order;
     - what the app hears of the events: app_click, app_submitted with its
       app_field facts, app_edited, app_keydown; a window button pressed
       (win_action); where the window moves when dragged (drag_area, no_drag);
       the cursor; a select's menu to show;
     - for each <Terminal>: where it is (widget_geo, widget_cell) and what was
       typed into it while it had the focus (widget_typed, widget_key,
       widget_wheel, widget_focused).

   Layout is a flexbox of its own: rows and columns with gaps, growing and
   shrinking, grids, lists and scrolls, elements laid over others (Overlay,
   Modal). Text is measured through [measure] (a glyph's advance in a font).
   Nothing here knows HTML or CSS: a tag in lower case is a box with its text. *)

module C = Oc_core

type line = { t : string; lx : float; ly : float; lw : float }

type node = {
  kind : string;
  key : Big_int_Z.big_int;
  tag : string;
  pos : Big_int_Z.big_int;
  mutable attrs : (string * string) list;
  mutable text : string;
  mutable kids : node list;
  mutable up : node option;
  (* its box, once laid out (window coordinates), and what it shows of itself *)
  mutable x : float;
  mutable y : float;
  mutable w : float;
  mutable h : float;
  mutable lines : line list;
  mutable inner_w : float; (* a list's or scroll's contents *)
  mutable inner_h : float;
}

type ident = string * string

let ident n : ident = (n.kind, Big_int_Z.string_of_big_int n.key)

(* a field's text, and where the caret and the other end of the selection are (bytes) *)
type field = { mutable txt : string; mutable caret : int; mutable anchor : int; mutable given : string; mutable fx : float; mutable fy : float }

type event =
  | Move of int * int
  | Press of int * int
  | Release of int * int
  | Double of int * int
  | Wheel of int * int * int
  | Leave
  | Typed of string
  | Paste of string
  | Key of string
  | Pick of string * string * string (* a select's option: its kind, key and value *)

type t = {
  measure : int -> string -> int;
  adv : (int * string, float) Hashtbl.t;
  mutable roots : node list;
  mutable by_id : (ident, node) Hashtbl.t;
  mutable page : C.fact list;
  mutable fresh : bool; (* the page changed since the last draw *)
  palette : (string, int) Hashtbl.t;
  scrolled : (ident, float * float) Hashtbl.t;
  fields : (ident, field) Hashtbl.t;
  picks : (ident, string) Hashtbl.t;
  mutable hover : ident list; (* what is under the pointer, the innermost first *)
  mutable pressed : ident option;
  mutable focus : ident option;
  mutable known : (ident, unit) Hashtbl.t; (* what the last page had *)
  mutable pointer : (float * float) option;
  mutable win : int * int;
  mutable painted : (node * (float * float * float * float)) list; (* what the last draw painted, the last first, each with what shows of it *)
  mutable term_spans : int -> (int * int * string * string) list; (* a terminal's screen: row, column, text, style *)
  mutable set_clipboard : string -> unit;
  mutable out : C.fact list; (* what this draw reports, the last first *)
  mutable keyed : bool; (* the focus was last moved by the keyboard *)
  mutable drag : (ident * float * float * bool) option; (* what a press may be dragging (an element with drag): where it began, and whether it has moved far enough to be a drag *)
  mutable now : int; (* the time, in ms (the host's clock): what blinks and pulses goes by it *)
  mutable wake : int option; (* when to draw again, for them *)
  mutable sought : (ident, unit) Hashtbl.t; (* what asked to be scrolled to, at the last draw *)
}

let create ~measure =
  { measure; adv = Hashtbl.create 512; roots = []; by_id = Hashtbl.create 256; page = []; fresh = true; palette = Hashtbl.create 32;
    scrolled = Hashtbl.create 8; fields = Hashtbl.create 8; picks = Hashtbl.create 4; hover = []; pressed = None; focus = None;
    known = Hashtbl.create 256; pointer = None; win = (1100, 720); painted = []; term_spans = (fun _ -> []); set_clipboard = ignore;
    out = []; keyed = false; drag = None; now = 0; wake = None; sought = Hashtbl.create 4 }

let vstr s = C.VStr s
let vint n = C.VInt (Big_int_Z.big_int_of_int n)
let report u name args = u.out <- (name, args) :: u.out

(* ---------- the page's tree ---------- *)

let attr n a = List.assoc_opt a n.attrs
let has n a = List.mem_assoc a n.attrs
let num n a = match attr n a with Some v -> (try Some (float_of_string v) with _ -> None) | None -> None
let yes n a = match attr n a with Some "false" | None -> false | Some _ -> true

let opaque rgb = (255 lsl 24) lor rgb

(* the names' colours, until a <Theme> on the page gives its own *)
let defaults =
  [ ("text", 0xe8e6e1); ("muted", 0x8f8c84); ("accent", 0x7cc39b); ("danger", 0xef6b6b); ("ok", 0x6fcf97); ("warn", 0xf2c14e);
    ("surface", 0x1c1c1a); ("raised", 0x262624); ("line", 0x2e2d2a); ("on-accent", 0x10130f); ("window", 0x131312) ]

let hex_color (v : string) : int option =
  let n = String.length v in
  if n >= 4 && v.[0] = '#' then
    let hex s = int_of_string_opt ("0x" ^ s) in
    let dbl c = String.make 2 c in
    match n with
    | 4 -> Option.map opaque (hex (dbl v.[1] ^ dbl v.[2] ^ dbl v.[3]))
    | 7 -> Option.map opaque (hex (String.sub v 1 6))
    | 9 -> ( match (hex (String.sub v 1 6), hex (String.sub v 7 2)) with Some rgb, Some a -> Some ((a lsl 24) lor rgb) | _ -> None)
    | _ -> None
  else None

let set_page u (page : C.fact list) =
  if page != u.page then begin
    u.page <- page;
    u.fresh <- true;
    let nodes = Hashtbl.create 256 and under = Hashtbl.create 256 in
    let id k n = (k, Big_int_Z.string_of_big_int n) in
    List.iter
      (function
        | ("node" | "pnode"), [ C.VStr k; C.VInt n; C.VStr pk; C.VInt pn; C.VInt pos; C.VStr tag ] ->
            let nd =
              { kind = k; key = n; tag; pos; attrs = []; text = ""; kids = []; up = None; x = 0.; y = 0.; w = 0.; h = 0.; lines = [];
                inner_w = 0.; inner_h = 0. }
            in
            Hashtbl.replace nodes (id k n) nd;
            Hashtbl.replace under (id pk pn) (nd :: Option.value ~default:[] (Hashtbl.find_opt under (id pk pn)))
        | _ -> ())
      page;
    List.iter
      (function
        | ("attr" | "pattr"), [ C.VStr k; C.VInt n; C.VStr a; C.VStr v ] -> (
            match Hashtbl.find_opt nodes (id k n) with Some nd -> nd.attrs <- (a, v) :: nd.attrs | None -> ())
        | ("text" | "ptext"), [ C.VStr k; C.VInt n; C.VStr s ] -> (
            match Hashtbl.find_opt nodes (id k n) with Some nd -> nd.text <- s | None -> ())
        | _ -> ())
      page;
    let sorted l =
      List.sort
        (fun a b ->
          let c = Big_int_Z.compare_big_int a.pos b.pos in
          if c <> 0 then c else let c = compare a.kind b.kind in if c <> 0 then c else Big_int_Z.compare_big_int a.key b.key)
        l
    in
    Hashtbl.iter
      (fun i nd ->
        nd.kids <- sorted (Option.value ~default:[] (Hashtbl.find_opt under i));
        List.iter (fun k -> k.up <- Some nd) nd.kids)
      nodes;
    u.roots <- sorted (Option.value ~default:[] (Hashtbl.find_opt under ("root", "0")));
    u.by_id <- nodes;
    (* the colours: the defaults, then each <Theme>'s *)
    Hashtbl.reset u.palette;
    List.iter (fun (k, rgb) -> Hashtbl.replace u.palette k (opaque rgb)) defaults;
    Hashtbl.iter
      (fun _ nd -> if nd.tag = "Theme" then List.iter (fun (a, v) -> match hex_color v with Some c -> Hashtbl.replace u.palette a c | None -> ()) nd.attrs)
      nodes
  end

let color u (v : string) : int option = match Hashtbl.find_opt u.palette v with Some c -> Some c | None -> hex_color v
let named u name = Option.value ~default:(opaque 0x808080) (Hashtbl.find_opt u.palette name)
let color_of u n a = Option.bind (attr n a) (color u)
let with_alpha c f = (int_of_float (float_of_int ((c lsr 24) land 255) *. f) lsl 24) lor (c land 0xffffff)

(* ---------- what an element is ---------- *)

let typed n = n.tag <> "" && n.tag.[0] >= 'A' && n.tag.[0] <= 'Z'
let holds_text n = List.mem n.tag [ "Label"; "Link"; "Button"; "Option" ] || not (typed n)
let scrolls n = n.tag = "List" || n.tag = "Scroll"
let floats n = n.tag = "Overlay" || n.tag = "Modal"
let on_top n = n.tag = "Modal" || (n.tag = "Overlay" && has n "above")
let edits n = n.tag = "Field" || n.tag = "Area"
let button_kind n = if n.tag = "Button" then Some (Option.value ~default:"normal" (attr n "kind")) else None
let boxed n = n.tag = "Field" || n.tag = "Area" || n.tag = "Select"
let disabled n = yes n "disabled"
let acts n =
  (n.tag = "Button" && not (disabled n)) || has n "click"
  (* (a page not yet in typed tags: its buttons still work) *)
  || n.tag = "button" || has n "data-click" || (has n "window" && attr n "window" <> Some "drag") || (n.tag = "Select" && not (disabled n))
let takes_focus n = (edits n && not (disabled n)) || n.tag = "Terminal" || has n "focusable" || has n "keys"
let in_flow n = (not (yes n "hidden")) && n.tag <> "Theme" && not (floats n)

let rec above n f = match n.up with Some p -> if f p then Some p else above p f | None -> None

(* ---------- text ---------- *)

(* what text looks like where an element is: its own attributes, else what it is in *)
type look = { size : float; weight : int; mono : bool; italic : bool; ink : int; alpha : float; lh : float option }

let base_look u = { size = 13.; weight = 400; mono = false; italic = false; ink = named u "text"; alpha = 1.; lh = None }

let look_of u (up : look) n =
  let up =
    match button_kind n with
    | Some ("primary" | "danger") -> { up with ink = named u "on-accent" }
    | _ -> up
  in
  let ink = match (color_of u n "color", color_of u n "tone") with Some c, _ | None, Some c -> c | None, None -> up.ink in
  let own_size = if List.mem n.tag [ "Dot"; "Spacer"; "Icon" ] then None else num n "size" in
  { size = Option.value ~default:up.size own_size;
    weight =
      (match attr n "weight" with
       | Some "bold" -> 700
       | Some "semibold" -> 600
       | Some "medium" -> 500
       | Some "normal" -> 400
       | Some v -> ( match int_of_string_opt v with Some w -> w | None -> up.weight)
       | None -> up.weight);
    mono = up.mono || has n "mono";
    italic = up.italic || has n "italic";
    ink;
    alpha = (up.alpha *. (match num n "opacity" with Some o -> o /. 100. | None -> 1.)) *. if n.tag = "Button" && disabled n then 0.45 else 1.;
    lh = (match num n "line-height" with Some v -> Some v | None -> if own_size <> None then None else up.lh) }

let font l = 1000 + (l.weight * 4) + (if l.italic then 2 else 0) + if l.mono then 1 else 0
let line_height l = match l.lh with Some v -> v | None -> Float.round (l.size *. 1.45)

(* the characters of a UTF-8 text *)
let chars (s : string) : string list =
  let n = String.length s in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let c = Char.code s.[i] in
      let k = if c < 0x80 then 1 else if c < 0xe0 then 2 else if c < 0xf0 then 3 else 4 in
      let k = min k (n - i) in
      go (i + k) (String.sub s i k :: acc)
  in
  go 0 []

let advance u f ch =
  match Hashtbl.find_opt u.adv (f, ch) with
  | Some a -> a
  | None ->
      let a = float_of_int (u.measure f ch) /. 1000. in
      Hashtbl.replace u.adv (f, ch) a;
      a

(* letters this much further apart (px) *)
let spacing n l = match num n "spacing" with Some s -> s /. 100. *. l.size | None -> 0.

let text_width ?(sp = 0.) u l s =
  let f = font l in
  List.fold_left (fun acc ch -> acc +. (advance u f ch *. l.size) +. sp) 0. (chars s)

let wrap ?sp u l s width : string list =
  if s = "" then [ "" ]
  else if text_width ?sp u l s <= width then [ s ]
  else
    (* the spaces it starts with stay (code keeps its indentation) *)
    let lead = let n = String.length s in let i = ref 0 in while !i < n && s.[!i] = ' ' do incr i done; String.sub s 0 !i in
    (* a word wider than the line is cut where the line ends *)
    let rec cut w =
      if text_width ?sp u l w <= width || String.length w <= 1 then [ w ]
      else
        let rec take acc used = function
          | ch :: rest when acc = [] || used +. text_width ?sp u l ch <= width -> take (ch :: acc) (used +. text_width ?sp u l ch) rest
          | rest -> (String.concat "" (List.rev acc), String.concat "" rest)
        in
        let a, b = take [] 0. (chars w) in
        if b = "" then [ a ] else a :: cut b
    in
    let words = List.concat_map cut (List.filter (fun w -> w <> "") (String.split_on_char ' ' s)) in
    let words = match words with w :: rest when lead <> "" -> (lead ^ w) :: rest | ws -> ws in
    let lines, cur =
      List.fold_left
        (fun (lines, cur) w ->
          if cur = "" then (lines, w) else if text_width ?sp u l (cur ^ " " ^ w) <= width then (lines, cur ^ " " ^ w) else (cur :: lines, w))
        ([], "") words
    in
    List.rev (if cur = "" then lines else cur :: lines)

let dots = "\xe2\x80\xa6"

(* [s] cut to a width, with an ellipsis where it was cut: at its end, or its start *)
let truncate ?(sp = 0.) ?(start = false) u l s width =
  if text_width ~sp u l s <= width then s
  else
    let f = font l in
    let room = width -. (advance u f dots *. l.size) in
    let rec take acc used = function
      | ch :: rest when used +. (advance u f ch *. l.size) +. sp <= room -> take (ch :: acc) (used +. (advance u f ch *. l.size) +. sp) rest
      | _ -> acc
    in
    if start then dots ^ String.concat "" (take [] 0. (List.rev (chars s))) else String.concat "" (List.rev (take [] 0. (chars s))) ^ dots

let shown_text n = if has n "upper" then String.uppercase_ascii n.text else n.text
let one_line n = has n "truncate" || has n "nowrap" || has n "truncate-start"

(* an element's text as lines in a width (None: as wide as it needs) *)
let text_lines u n l (width : float option) : string list =
  let sp = spacing n l in
  let t = shown_text n in
  let paras = if has n "pre" then String.split_on_char '\n' t else [ t ] in
  let lines =
    match width with
    | None -> paras
    | Some w ->
        if one_line n then
          List.map (fun p -> if has n "truncate" || has n "truncate-start" then truncate ~sp ~start:(has n "truncate-start") u l p w else p) paras
        else List.concat_map (fun p -> wrap ~sp u l p w) paras
  in
  match num n "lines" with
  | Some k when List.length lines > int_of_float k ->
      let k = max 1 (int_of_float k) in
      let kept = List.filteri (fun i _ -> i < k) lines in
      (* the last line kept ends in an ellipsis: more followed *)
      List.mapi
        (fun i s ->
          if i = k - 1 then
            match width with
            | Some w ->
                let cut = truncate ~sp u l (s ^ "MMM") w in
                let n = String.length cut and d = String.length dots in
                if n >= d && String.sub cut (n - d) d = dots then cut else s ^ dots
            | None -> s
          else s)
        kept
  | _ -> lines

let widest u n l lines = List.fold_left (fun m s -> Float.max m (text_width ~sp:(spacing n l) u l s)) 0. lines
let longest_word u n l = List.fold_left (fun m w -> Float.max m (text_width ~sp:(spacing n l) u l w)) 0. (String.split_on_char ' ' (shown_text n))

(* ---------- boxes ---------- *)

let pads n =
  let dx, dy =
    match button_kind n with
    | Some "plain" -> (0., 0.)
    | Some _ -> (10., 4.)
    | None -> if boxed n then (8., 5.) else (0., 0.)
  in
  let all = num n "pad" in
  let px = match (num n "pad-x", all) with Some v, _ | None, Some v -> v | None, None -> dx in
  let py = match (num n "pad-y", all) with Some v, _ | None, Some v -> v | None, None -> dy in
  let side a d = Option.value ~default:d (num n a) in
  (* left, top, right, bottom *)
  (side "pad-left" px, side "pad-top" py, side "pad-right" px, side "pad-bottom" py)

let border_all u n : int option =
  match color_of u n "border" with
  | Some c -> Some c
  | None -> if button_kind n = Some "normal" || boxed n then Some (named u "line") else None

(* the widths of its borders: left, top, right, bottom *)
let edges u n =
  let bw = Option.value ~default:1. (num n "border-width") in
  let all = border_all u n <> None in
  let side a = if all || has n a then bw else 0. in
  (side "border-left", side "border-top", side "border-right", side "border-bottom")

let radius n =
  match num n "radius" with
  | Some r -> r
  | None -> ( match button_kind n with Some ("normal" | "primary" | "danger") -> 6. | _ -> if boxed n then 6. else 0.)

let fill_of u n : int option =
  match color_of u n "bg" with
  | Some c -> Some c
  | None -> (
      match (n.tag, button_kind n) with
      | _, Some "primary" -> Some (named u "accent")
      | _, Some "danger" -> Some (named u "danger")
      | _, Some "normal" -> Some (named u "raised")
      | ("Field" | "Area" | "Select"), _ -> Some (named u "surface")
      | "Divider", _ -> Some (named u "line")
      | "Modal", _ -> color_of u n "scrim"
      | _ -> None)

(* how its elements are placed *)
type flow = Across | Down | Cells of int option * float option | Stack

let flow_of n =
  match n.tag with
  | "Row" -> Across
  | "Column" | "List" | "Modal" -> Down
  | "Form" -> if has n "row" then Across else Down
  | "Grid" -> Cells (Option.map int_of_float (num n "columns"), num n "min-column")
  | "Scroll" | "Overlay" -> if has n "across" then Across else if has n "down" || n.tag = "Overlay" then Down else Stack
  | "Label" | "Link" | "Button" | "Option" -> Across
  (* (a tag in lower case: a box; one that only has text shows it) *)
  | _ -> if typed n then Stack else if n.kids = [] then Across else Down

let gap n = Option.value ~default:0. (num n "gap")

let clamp ?room n ~horiz v =
  let lo = num n (if horiz then "min-width" else "min-height") and hi = num n (if horiz then "max-width" else "max-height") in
  let v = match hi with Some m -> Float.min v m | None -> v in
  (* (at most a share of the room, when that is known) *)
  let v =
    match (num n (if horiz then "max-width-percent" else "max-height-percent"), room) with
    | Some p, Some r when r < infinity -> Float.min v (r *. p /. 100.)
    | _ -> v
  in
  match lo with Some m -> Float.max v m | None -> v

(* a size the page gives: pixels, fill, or a share of [room] (when that is known) *)
let given n a (room : float option) : float option =
  match attr n a with
  | Some "fill" -> room
  | Some _ -> num n a
  | None -> ( match (num n (a ^ "-percent"), room) with Some p, Some r -> Some (r *. p /. 100.) | _ -> None)

let fixed n a = (has n a && attr n a <> Some "fill") || false

(* the selected option's label of a select *)
let select_label u n =
  let opts = List.filter (fun k -> k.tag = "Option") n.kids in
  let value k = Option.value ~default:k.text (attr k "value") in
  let cur =
    match Hashtbl.find_opt u.picks (ident n) with
    | Some v -> List.find_opt (fun k -> value k = v) opts
    | None -> ( match List.find_opt (fun k -> yes k "selected") opts with Some k -> Some k | None -> List.nth_opt opts 0)
  in
  match cur with Some k -> (value k, k.text) | None -> ("", "")

let field_of u n : field =
  let given = Option.value ~default:"" (attr n "value") in
  match Hashtbl.find_opt u.fields (ident n) with
  | Some f ->
      (* the page gives another value: the field takes it, unless it is being typed in *)
      if f.given <> given && u.focus <> Some (ident n) then begin
        f.txt <- given;
        f.caret <- String.length given;
        f.anchor <- f.caret
      end;
      f.given <- given;
      f
  | None ->
      let f = { txt = given; caret = String.length given; anchor = String.length given; given; fx = 0.; fy = 0. } in
      Hashtbl.replace u.fields (ident n) f;
      f

type item = Kid of node | Words

(* can be narrower than what it holds asks for: it, or something in it, cuts its text short, wraps or scrolls *)
let rec gives k =
  has k "truncate" || has k "truncate-start" || scrolls k || edits k
  || ((k.tag = "Label" || k.tag = "Link") && (not (has k "nowrap")) && String.contains k.text ' ')
  || List.exists (fun c -> in_flow c && gives c) k.kids

(* [content u n l cw limit ch]: what [n] holds, placed in a content box [cw]
   wide (None: as wide as it needs, [limit] at most) and [ch] high (None: as
   high as it needs). The content's size, each element's box (relative to the
   content box) and the element's own text's lines. *)
let rec content u n (l : look) ~(cw : float option) ~(limit : float) ~(ch : float option) :
    float * float * (node * float * float * float * float) list * line list =
  let kids = List.filter in_flow n.kids in
  let lh = line_height l in
  match flow_of n with
  | Stack ->
      let width = match cw with Some w -> w | None -> Float.min limit (List.fold_left (fun m k -> Float.max m (fst (pref u k l limit))) 0. kids) in
      let y = ref 0. in
      let boxes =
        List.map
          (fun k ->
            let kw = match given k "width" (Some width) with Some w -> w | None -> width in
            let kh = match given k "height" ch with Some h -> h | None -> snd (pref ~w:kw u k l kw) in
            let b = (k, 0., !y, kw, kh) in
            y := !y +. kh;
            b)
          kids
      in
      (width, !y, boxes, [])
  | Cells (columns, min_column) ->
      let g = gap n in
      let width =
        match cw with
        | Some w -> w
        | None ->
            if limit < infinity then limit
            else
              let count = max 1 (match columns with Some c -> c | None -> List.length kids) in
              let one = match min_column with Some m -> m | None -> List.fold_left (fun m k -> Float.max m (fst (pref u k l infinity))) 0. kids in
              (float_of_int count *. one) +. (g *. float_of_int (count - 1))
      in
      let cols =
        match (columns, min_column) with
        | Some c, _ -> max 1 c
        | None, Some m -> max 1 (int_of_float ((width +. g) /. (m +. g)))
        | None, None -> 1
      in
      let colw = (width -. (g *. float_of_int (cols - 1))) /. float_of_int cols in
      let stretch = match attr n "align" with Some ("start" | "center" | "end") -> false | _ -> true in
      let rec rows acc = function
        | [] -> List.rev acc
        | l ->
            let rec take i a = function x :: r when i < cols -> take (i + 1) (x :: a) r | r -> (List.rev a, r) in
            let row, rest = take 0 [] l in
            rows (row :: acc) rest
      in
      let y = ref 0. in
      let boxes =
        List.concat_map
          (fun row ->
            let sized = List.map (fun k -> (k, match given k "height" None with Some h -> h | None -> snd (pref ~w:colw u k l colw))) row in
            let rh = List.fold_left (fun m (_, h) -> Float.max m h) 0. sized in
            let bs =
              List.mapi
                (fun i (k, h) ->
                  let h' = if stretch && not (has k "height") then rh else h in
                  let dy = match attr n "align" with Some "center" -> (rh -. h) /. 2. | Some "end" -> rh -. h | _ -> 0. in
                  (k, float_of_int i *. (colw +. g), !y +. dy, colw, h'))
                sized
            in
            y := !y +. rh +. g;
            bs)
          (rows [] kids)
      in
      (width, Float.max 0. (!y -. g), boxes, [])
  | (Across | Down) as dir ->
      let horiz = dir = Across in
      let g = gap n in
      let items = (if n.text <> "" && holds_text n then [ Words ] else []) @ List.map (fun k -> Kid k) kids in
      let count = List.length items in
      let gaps = g *. float_of_int (max 0 (count - 1)) in
      let row_h = if n.tag = "List" then num n "row-height" else None in
      let main_room = if horiz then cw else ch in
      let cross_room = if horiz then ch else cw in
      let natural = lazy (text_lines u n l None) in
      (* along the main axis: what each asks for, the least it takes, its share of room left over, and whether it gives way *)
      let ask = function
        | Words ->
            if horiz then
              let w = widest u n l (Lazy.force natural) in
              let least = if has n "truncate" || has n "truncate-start" then 0. else if one_line n then w else Float.min w (longest_word u n l) in
              (w, least, 0.)
            else
              let h = float_of_int (List.length (text_lines u n l cw)) *. lh in
              (h, h, 0.)
        | Kid k ->
            let own = given k (if horiz then "width" else "height") main_room in
            let base =
              match (own, row_h, horiz) with
              | Some v, _, _ -> v
              | None, Some rh, false -> rh
              | None, _, true -> fst (pref u k l infinity)
              | None, _, false ->
                  let kw = match (given k "width" cw, cw) with Some w, _ -> w | None, Some w -> w | None, None -> limit in
                  snd (pref ~w:kw u k l kw)
            in
            let base = clamp ?room:main_room k ~horiz base in
            let least =
              if fixed k (if horiz then "width" else "height") && not (match num k "shrink" with Some v -> v > 0. | None -> false) then base
              else if horiz then
                match num k "min-width" with
                | Some m -> m
                | None ->
                    if fixed k "width" then 0.
                    else if k.tag = "Spacer" || gives k then 0.
                    else if (k.tag = "Label" || k.tag = "Link") && not (one_line k) then Float.min base (longest_word u k (look_of u l k))
                    else base
              else match num k "min-height" with Some m -> m | None -> if scrolls k || k.tag = "Spacer" || k.tag = "Terminal" then 0. else base
            in
            let grow = match num k "grow" with Some v -> v | None -> if k.tag = "Spacer" && not (has k "size") then 1. else 0. in
            let least = Float.min least base in
            (* (when the room is known: it takes the room left over, however much it holds) *)
            ((if grow > 0. && own = None && main_room <> None then least else base), least, grow)
      in
      let asked = List.map ask items in
      let total = List.fold_left (fun s (b, _, _) -> s +. b) 0. asked +. gaps in
      let main = match main_room with Some m -> m | None -> if horiz then Float.min total limit else total in
      let free = main -. total in
      let sizes =
        if free > 0.5 && main_room <> None then
          let grows = List.fold_left (fun s (_, _, gr) -> s +. gr) 0. asked in
          List.map (fun (b, _, gr) -> if grows > 0. then b +. (free *. gr /. grows) else b) asked
        else if free < -0.5 then
          (* too much: each gives up of what it can spare *)
          let spare = List.fold_left (fun s (b, least, _) -> s +. (b -. least)) 0. asked in
          let cut = Float.min (-.free) spare in
          List.map (fun (b, least, _) -> if spare > 0. then b -. (cut *. (b -. least) /. spare) else b) asked
        else List.map (fun (b, _, _) -> b) asked
      in
      let sizes = if items = [ Words ] && horiz && main_room <> None then [ main ] else sizes in
      (* its own text, in the width it got *)
      let words_w = List.fold_left2 (fun acc it m -> match it with Words -> Some m | Kid _ -> acc) None items sizes in
      let my_lines = match words_w with Some m when horiz -> text_lines u n l (Some (m +. 0.5)) | _ -> [] in
      (* across the main axis: each one's size given its main size *)
      let crosses =
        List.map2
          (fun it m ->
            match it with
            | Words -> if horiz then float_of_int (max 1 (List.length my_lines)) *. lh else widest u n l (Lazy.force natural)
            | Kid k -> (
                match given k (if horiz then "height" else "width") cross_room with
                | Some v -> v
                | None ->
                    if horiz then snd (pref ~w:m u k l m)
                    else (
                      match (cw, attr k "self", attr n "align") with
                      | Some w, None, (None | Some "stretch") -> w
                      | _ -> fst (pref u k l (Option.value ~default:limit cw)))))
          items sizes
      in
      let cross =
        match cross_room with
        | Some c -> c
        | None ->
            let c = List.fold_left Float.max 0. crosses in
            if horiz then c else Float.min c limit
      in
      let used = List.fold_left ( +. ) 0. sizes +. gaps in
      let left = Float.max 0. (main -. used) in
      let justify = match (attr n "justify", n.tag) with Some j, _ -> j | None, "Button" -> "center" | None, _ -> "start" in
      let start, between =
        match justify with
        | "center" -> (left /. 2., 0.)
        | "end" -> (left, 0.)
        | "between" when count > 1 -> (0., left /. float_of_int (count - 1))
        | "around" when count > 0 -> (left /. float_of_int count /. 2., left /. float_of_int count)
        | _ -> (0., 0.)
      in
      let align_of k =
        match (attr k "self", (if holds_text n then None else attr n "align"), holds_text n) with
        | Some a, _, _ -> a
        | None, Some a, _ -> a
        | None, None, true -> "center"
        | None, None, false -> "stretch"
      in
      let at = ref start in
      let boxes = ref [] and lines = ref [] in
      List.iter2
        (fun (it, m) c ->
          (match it with
           | Words ->
               let off = if n.tag = "Label" || n.tag = "Link" then 0. else (cross -. c) /. 2. in
               let sp = spacing n l in
               let text_align = match (attr n "align", n.tag) with Some a, _ when holds_text n -> a | _, "Button" -> "center" | _ -> "start" in
               lines :=
                 List.mapi
                   (fun i t ->
                     let lw = text_width ~sp u l t in
                     let dx = match text_align with "center" -> Float.max 0. ((m -. lw) /. 2.) | "end" -> Float.max 0. (m -. lw) | _ -> 0. in
                     { t; lx = !at +. dx; ly = Float.max 0. off +. (float_of_int i *. lh); lw })
                   my_lines
           | Kid k ->
               let a = align_of k in
               let fixed_cross = has k (if horiz then "height" else "width") || has k (if horiz then "height-percent" else "width-percent") in
               let c' = if a = "stretch" && not fixed_cross then clamp ~room:cross k ~horiz:(not horiz) cross else Float.min c cross in
               let off = match a with "center" -> (cross -. c') /. 2. | "end" -> cross -. c' | _ -> 0. in
               boxes := (if horiz then (k, !at, off, m, c') else (k, off, !at, c', m)) :: !boxes);
          at := !at +. m +. g +. between)
        (List.combine items sizes) crosses;
      let cw', ch' = if horiz then (main, cross) else (cross, main) in
      (cw', ch', List.rev !boxes, !lines)

(* [pref u n up limit]: the size [n] takes when it may be [limit] wide at most ([w]: when it is exactly that wide) *)
and pref ?w u n (up : look) (limit : float) : float * float =
  let l = look_of u up n in
  let px, py, qx, qy = pads n in
  let el, et, er, eb = edges u n in
  let ox = px +. qx +. el +. er and oy = py +. qy +. et +. eb in
  let lh = line_height l in
  let sized dw dh =
    let width = match (w, given n "width" (if limit < infinity then Some limit else None)) with Some w, _ -> w | None, Some w -> w | None, None -> dw in
    let height = match given n "height" None with Some h -> h | None -> dh in
    (clamp n ~horiz:true width, clamp n ~horiz:false height)
  in
  match n.tag with
  | "Dot" | "Icon" ->
      let s = Option.value ~default:(if n.tag = "Dot" then 8. else 14.) (num n "size") in
      (s, s)
  | "Spacer" ->
      let s = Option.value ~default:0. (num n "size") in
      (s, s)
  | "Divider" -> if has n "vertical" then (1., 0.) else (0., 1.)
  | "Theme" -> (0., 0.)
  | "Field" -> sized (Float.min limit 200.) (lh +. oy)
  | "Area" -> sized (Float.min limit 260.) ((Option.value ~default:3. (num n "rows") *. lh) +. oy)
  | "Select" -> sized (text_width u l (snd (select_label u n)) +. ox +. 22.) (lh +. oy)
  | "Terminal" | "Web" -> sized 0. 0.
  | _ ->
      let own_w = match w with Some w -> Some w | None -> given n "width" (if limit < infinity then Some limit else None) in
      let own_h = match attr n "height" with Some "fill" -> None | _ -> num n "height" in
      let cw = Option.map (fun w -> Float.max 0. (w -. ox)) own_w in
      let cw', ch', _, _ = content u n l ~cw ~limit:(Float.max 0. (limit -. ox)) ~ch:(Option.map (fun h -> Float.max 0. (h -. oy)) own_h) in
      let width = match own_w with Some w -> w | None -> clamp n ~horiz:true (cw' +. ox) in
      let height = match own_h with Some h -> h | None -> clamp n ~horiz:false (ch' +. oy) in
      (width, height)

(* [place u n up x y w h]: [n]'s box, and those of what it holds *)
let rec place u n (up : look) x y w h =
  let l = look_of u up n in
  n.x <- x;
  n.y <- y;
  n.w <- w;
  n.h <- h;
  let px, py, qx, qy = pads n in
  let el, et, er, eb = edges u n in
  let cx = x +. px +. el and cy = y +. py +. et in
  let cw = Float.max 0. (w -. px -. qx -. el -. er) and chh = Float.max 0. (h -. py -. qy -. et -. eb) in
  let ww, wh = u.win in
  (match n.tag with
   | "Dot" | "Spacer" | "Divider" | "Field" | "Area" | "Select" | "Icon" | "Terminal" | "Web" | "Theme" -> n.lines <- []
   | _ ->
       let axis = if n.tag = "List" then "y" else Option.value ~default:"y" (attr n "axis") in
       let free_w = scrolls n && (axis = "x" || axis = "both") and free_h = scrolls n && (axis = "y" || axis = "both") in
       let iw, ih, boxes, lines =
         content u n l ~cw:(if free_w then None else Some cw) ~limit:(if free_w then infinity else cw) ~ch:(if free_h then None else Some chh)
       in
       n.inner_w <- iw;
       n.inner_h <- ih;
       let sx, sy =
         if scrolls n then begin
           let ox, oy = Option.value ~default:(0., 0.) (Hashtbl.find_opt u.scrolled (ident n)) in
           let s = (Float.max 0. (Float.min (Float.max 0. (iw -. cw)) ox), Float.max 0. (Float.min (Float.max 0. (ih -. chh)) oy)) in
           Hashtbl.replace u.scrolled (ident n) s;
           s
         end
         else (0., 0.)
       in
       n.lines <- List.map (fun ln -> { ln with lx = px +. el +. ln.lx -. sx; ly = py +. et +. ln.ly -. sy }) lines;
       (* what a list or scroll has out of view takes its room and is not laid out *)
       let rec away k = k.w <- 0.; k.h <- 0.; List.iter away k.kids in
       List.iter
         (fun (k, bx, by, bw, bh) ->
           let kx = cx +. bx -. sx and ky = cy +. by -. sy in
           if scrolls n && (ky +. bh < y || ky > y +. h || kx +. bw < x || kx > x +. w) then away k else place u k l kx ky bw bh)
         boxes);
  (* what lies over it: at the sides given *)
  List.iter
    (fun k ->
      if (not (yes k "hidden")) && floats k then
        if k.tag = "Modal" then place u k l 0. 0. (float_of_int ww) (float_of_int wh)
        else begin
          let side a = match (num k a, num k "inset") with Some v, _ | None, Some v -> Some v | None, None -> None in
          let left = side "left" and right = side "right" and top = side "top" and bottom = side "bottom" in
          let kw =
            match (given k "width" (Some w), left, right) with
            | Some v, _, _ -> v
            | None, Some a, Some b -> Float.max 0. (w -. a -. b)
            | None, _, _ -> fst (pref u k l w)
          in
          let kh =
            match (given k "height" (Some h), top, bottom) with
            | Some v, _, _ -> v
            | None, Some a, Some b -> Float.max 0. (h -. a -. b)
            | None, _, _ -> snd (pref ~w:kw u k l kw)
          in
          let kx = match (left, right) with Some a, _ -> x +. a | None, Some b -> x +. w -. b -. kw | None, None -> x in
          let ky = match (top, bottom) with Some a, _ -> y +. a | None, Some b -> y +. h -. b -. kh | None, None -> y in
          place u k l kx ky kw kh
        end)
    n.kids

(* ---------- the display list ---------- *)

let hovered u n = List.mem (ident n) u.hover

(* shown only while what it is in (the nearest hover-group) is under the pointer *)
let revealed u n = (not (has n "reveal")) || match above n (fun p -> has p "hover-group") with Some g -> hovered u g | None -> hovered u n

let term_font_size = 13.
let term_line = 15.

(* a terminal span's style, as std/term.ol writes it: its colours (an index into the theme's sixteen, or #rrggbb), bold, dim, hidden *)
let span_style u (style : string) =
  let fg = ref None and bg = ref None and bold = ref false and dim = ref false and gone = ref false and under = ref false in
  let col v =
    let v = String.trim v in
    if String.length v > 6 && String.sub v 0 6 = "var(--" then color u (String.sub v 6 (String.length v - 7)) else hex_color v
  in
  List.iter
    (fun decl ->
      match String.index_opt decl ':' with
      | None -> ()
      | Some i -> (
          let k = String.trim (String.sub decl 0 i) and v = String.sub decl (i + 1) (String.length decl - i - 1) in
          match k with
          | "color" -> fg := col v
          | "background" -> bg := col v
          | "font-weight" -> bold := true
          | "opacity" -> dim := true
          | "visibility" -> gone := true
          | "text-decoration" -> under := true
          | _ -> ()))
    (String.split_on_char ';' style);
  (!fg, !bg, !bold, !dim, !gone, !under)

(* (drop_at, below: it reads what paint painted) *)
let drop_hook : (t -> ident -> float -> float -> (node * string) option) ref = ref (fun _ _ _ _ -> None)

let paint u : string list =
  let ww, wh = u.win in
  let ww = float_of_int ww and wh = float_of_int wh in
  let b = ref [] in
  let add s = b := s :: !b in
  let c v = int_of_float (Float.round (v *. 100.)) in
  let rect kind x y w h extra col rad (c0, c1, c2, c3) =
    if (col lsr 24) land 255 > 0 && w > 0. && h > 0. then
      add (Printf.sprintf "%c %d %d %d %d%s %d %d %d %d %d %d" kind (c x) (c y) (c w) (c h) extra col (c rad) (c c0) (c c1) (c c2) (c c3))
  in
  let run ?(sp = 0.) x y lh f size col (c0, c1, c2, c3) t =
    if t <> "" && (col lsr 24) land 255 > 0 then
      if sp = 0. then add (Printf.sprintf "T %d %d %d %d %d %d 0 %d %d %d %d %d:%s" (c x) (c y) (c lh) f (c size) col (c c0) (c c1) (c c2) (c c3) (String.length t) t)
      else add (Printf.sprintf "U %d %d %d %d %d %d 0 %d %d %d %d %d 0 %d:%s" (c x) (c y) (c lh) f (c size) col (c c0) (c c1) (c c2) (c c3) (c sp) (String.length t) t)
  in
  rect 'F' 0. 0. ww wh "" (named u "window") 0. (0., 0., ww, wh);
  u.painted <- [];
  u.wake <- None;
  let later = Queue.create () in
  let rec go ?(top = false) (up : look) ((c0, c1, c2, c3) as clip) n =
    if yes n "hidden" || n.tag = "Theme" || not (revealed u n) then ()
    else if on_top n && not top then Queue.add (up, n) later
    else if n.x < c2 && n.y < c3 && n.x +. n.w > c0 && n.y +. n.h > c1 then begin
      let l = look_of u up n in
      let a col = with_alpha col l.alpha in
      let rad = Float.min (radius n) (Float.min n.w n.h /. 2.) in
      u.painted <- (n, (Float.max c0 n.x, Float.max c1 n.y, Float.min c2 (n.x +. n.w), Float.min c3 (n.y +. n.h))) :: u.painted;
      let over = hovered u n in
      (match n.tag with
       | "Dot" -> rect 'F' n.x n.y n.w n.h "" (a l.ink) (n.w /. 2.) clip
       | "Icon" -> (
           match attr n "src" with
           | Some src when (a l.ink lsr 24) land 255 > 0 ->
               add (Printf.sprintf "I %d %d %d %d %d %d %d %d %d %d:%s" (c n.x) (c n.y) (c n.w) (c n.h) (a l.ink) (c c0) (c c1) (c c2) (c c3) (String.length src) src)
           | _ -> ())
       | _ ->
           (match attr n "shadow" with
            | Some s ->
                let blur, dy = match s with "small" -> (8., 2.) | "medium" -> (24., 8.) | _ -> (40., 14.) in
                add (Printf.sprintf "B %d %d %d %d %d %d %d %d %d %d %d" (c n.x) (c (n.y +. dy)) (c n.w) (c n.h) (c rad) (c blur) (a (Option.value ~default:0x59000000 (color u "shade"))) (c c0) (c c1) (c c2) (c c3))
            | None -> ());
           (match (if over then (match color_of u n "hover-bg" with Some h -> Some h | None -> fill_of u n) else fill_of u n) with
            | Some f when has n "bg-to" && not (over && has n "hover-bg") ->
                (* shading from one colour to the other *)
                let t = Option.value ~default:f (color_of u n "bg-to") in
                let stops = Printf.sprintf "0:%d;10000:%d;" (a f) (a t) in
                add
                  (Printf.sprintf "G %d %d %d %d %d 0 %d 0 0 100 %d %d %d %d %d:%s" (c n.x) (c n.y) (c n.w) (c n.h) (c rad)
                     (c (Option.value ~default:180. (num n "bg-angle"))) (c c0) (c c1) (c c2) (c c3) (String.length stops) stops)
            | Some f -> (
                match num n "radius-top" with
                | Some r ->
                    rect 'F' n.x n.y n.w n.h "" (a f) r clip;
                    rect 'F' n.x (n.y +. (n.h /. 2.)) n.w (n.h /. 2.) "" (a f) 0. clip
                | None -> rect 'F' n.x n.y n.w n.h "" (a f) rad clip)
            | None -> ());
           (match color_of u n "glow" with
            | Some g ->
                let size = Option.value ~default:60. (num n "glow-size") in
                let stops = Printf.sprintf "0:%d;%d:%d;" (a g) (c size) (a g land 0xffffff) in
                add
                  (Printf.sprintf "G %d %d %d %d %d 1 0 %d %d 100 %d %d %d %d %d:%s" (c n.x) (c n.y) (c n.w) (c n.h) (c rad)
                     (c (Option.value ~default:50. (num n "glow-x"))) (c (Option.value ~default:0. (num n "glow-y"))) (c c0) (c c1) (c c2) (c c3)
                     (String.length stops) stops)
            | None -> ());
           (* under the pointer, what a click acts on is a little lighter (darker while pressed), unless the page says how it looks there *)
           if n.tag = "Button" && acts n && over && (not (has n "hover-bg")) && not (has n "hover-color") && List.nth_opt u.hover 0 <> None
              && (match List.find_opt (fun i -> match Hashtbl.find_opt u.by_id i with Some m -> acts m | None -> false) u.hover with Some i -> i = ident n | None -> false)
           then rect 'F' n.x n.y n.w n.h "" (if u.pressed = Some (ident n) then 0x30000000 else 0x12ffffff) rad clip;
           let bw = Option.value ~default:1. (num n "border-width") in
           (match (if over then (match color_of u n "hover-border" with Some h -> Some h | None -> border_all u n) else border_all u n) with
            | Some bc ->
                let bc = if u.focus = Some (ident n) && boxed n then named u "accent" else bc in
                if has n "dashed" then
                  add (Printf.sprintf "D %d %d %d %d %d %d %d 1 %d %d %d %d" (c n.x) (c n.y) (c n.w) (c n.h) (c bw) (a bc) (c rad) (c c0) (c c1) (c c2) (c c3))
                else rect 'S' n.x n.y n.w n.h (Printf.sprintf " %d" (c bw)) (a bc) rad clip
            | None ->
                (match color_of u n "border-top" with Some bc -> rect 'F' n.x n.y n.w bw "" (a bc) 0. clip | None -> ());
                (match color_of u n "border-bottom" with Some bc -> rect 'F' n.x (n.y +. n.h -. bw) n.w bw "" (a bc) 0. clip | None -> ());
                (match color_of u n "border-left" with Some bc -> rect 'F' n.x n.y bw n.h "" (a bc) 0. clip | None -> ());
                (match color_of u n "border-right" with Some bc -> rect 'F' (n.x +. n.w -. bw) n.y bw n.h "" (a bc) 0. clip | None -> ())));
      (* a halo around it *)
      (match color_of u n "ring" with
       | Some rc ->
           let rw = Option.value ~default:3. (num n "ring-width") in
           rect 'S' (n.x -. rw) (n.y -. rw) (n.w +. (2. *. rw)) (n.h +. (2. *. rw)) (Printf.sprintf " %d" (c rw)) (a rc) (rad +. rw) clip
       | None -> ());
      (* a pulse: a ring that spreads to 5 px and fades over seven tenths of its time, then waits *)
      if attr n "pulse" = Some "slow" || attr n "pulse" = Some "fast" then begin
        let period = if attr n "pulse" = Some "fast" then 1100 else 1600 in
        let p = float_of_int (u.now mod period) /. float_of_int period in
        if p < 0.7 then begin
          let q = p /. 0.7 in
          let rw = 5. *. q in
          let base = (match fill_of u n with Some f -> f | None -> l.ink) in
          if rw > 0.2 then
            rect 'S' (n.x -. rw) (n.y -. rw) (n.w +. (2. *. rw)) (n.h +. (2. *. rw)) (Printf.sprintf " %d" (c rw)) (with_alpha (a base) (0.55 *. (1. -. q)))
              ((Float.min n.w n.h /. 2.) +. rw) clip
        end;
        let next = if p < 0.7 then u.now + 50 else u.now + (period - (u.now mod period)) in
        u.wake <- Some (match u.wake with Some w -> min w next | None -> next)
      end;
      (* what blinks is there for the first half of each 1.1 s *)
      let blinked =
        has n "blink"
        && begin
             let ph = u.now mod 1100 in
             let next = u.now + (if ph < 550 then 550 - ph else 1100 - ph) in
             u.wake <- Some (match u.wake with Some w -> min w next | None -> next);
             ph >= 550
           end
      in
      (* a button or a focusable element with the keyboard's focus: a ring *)
      if u.focus = Some (ident n) && n.tag = "Button" && u.keyed then
        rect 'S' (n.x -. 1.) (n.y -. 1.) (n.w +. 2.) (n.h +. 2.) " 200" (with_alpha (named u "accent") 0.55) (rad +. 1.) clip;
      let inner =
        if scrolls n || edits n || n.tag = "Terminal" || n.tag = "Select" then (Float.max c0 n.x, Float.max c1 n.y, Float.min c2 (n.x +. n.w), Float.min c3 (n.y +. n.h))
        else clip
      in
      let _, i1, _, i3 = inner in
      let lh = line_height l in
      let ink = a (if over then (match color_of u n "hover-color" with Some h -> h | None -> l.ink) else l.ink) in
      let ink = if blinked then 0 else ink in
      let px, py, qx, qy = pads n in
      let el, et, _, _ = edges u n in
      (match n.tag with
       | "Field" | "Area" ->
           let f = field_of u n in
           let focused = u.focus = Some (ident n) in
           let x0 = n.x +. px +. el and y0 = n.y +. py +. et in
           let cwid = Float.max 0. (n.w -. px -. qx -. (2. *. el)) and chgt = Float.max 0. (n.h -. py -. qy -. (2. *. et)) in
           let rows = if n.tag = "Area" then String.split_on_char '\n' f.txt else [ f.txt ] in
           (* where the caret is: its row, and how far along it *)
           let before = String.sub f.txt 0 (min f.caret (String.length f.txt)) in
           let brows = if n.tag = "Area" then String.split_on_char '\n' before else [ before ] in
           let crow = List.length brows - 1 in
           let cxp = text_width u l (List.nth brows crow) in
           (* scrolled so that the caret shows *)
           if focused then begin
             if cxp -. f.fx > cwid -. 2. then f.fx <- cxp -. cwid +. 2.;
             if cxp -. f.fx < 0. then f.fx <- cxp;
             let cyp = float_of_int crow *. lh in
             if cyp +. lh -. f.fy > chgt then f.fy <- cyp +. lh -. chgt;
             if cyp -. f.fy < 0. then f.fy <- cyp
           end
           else if n.tag = "Field" then f.fx <- 0.;
           let fclip = (Float.max c0 x0, Float.max c1 y0, Float.min c2 (x0 +. cwid), Float.min c3 (y0 +. chgt)) in
           if f.txt = "" then run x0 y0 lh (font l) l.size (with_alpha (named u "muted") l.alpha) fclip (Option.value ~default:"" (attr n "placeholder"))
           else begin
             (* the selection, behind the text *)
             (if focused && f.anchor <> f.caret then
                let lo = min f.anchor f.caret and hi = max f.anchor f.caret in
                let at = ref 0 in
                List.iteri
                  (fun i row ->
                    let len = String.length row in
                    let s = max lo !at and e = min hi (!at + len) in
                    if s <= e && lo <= !at + len && hi >= !at then begin
                      let xa = text_width u l (String.sub row 0 (max 0 (s - !at))) and xb = text_width u l (String.sub row 0 (max 0 (e - !at))) in
                      rect 'F' (x0 +. xa -. f.fx) (y0 +. (float_of_int i *. lh) -. f.fy) (Float.max 2. (xb -. xa)) lh "" (with_alpha (named u "accent") 0.35) 0. fclip
                    end;
                    at := !at + len + 1)
                  rows);
             List.iteri (fun i row -> let ry = y0 +. (float_of_int i *. lh) -. f.fy in if ry < i3 && ry +. lh > i1 then run (x0 -. f.fx) ry lh (font l) l.size ink fclip row) rows
           end;
           if focused then rect 'F' (x0 +. cxp -. f.fx) (y0 +. (float_of_int crow *. lh) -. f.fy +. 2.) 1.5 (lh -. 4.) "" (named u "accent") 0. fclip
       | "Select" ->
           let _, label = select_label u n in
           run (n.x +. px +. el) (n.y +. py +. et) lh (font l) l.size ink inner label;
           run (n.x +. n.w -. qx -. 12.) (n.y +. py +. et) lh (font l) l.size (with_alpha ink 0.6) inner "\xe2\x96\xbe"
       | "Terminal" -> (
           match Option.bind (attr n "pty") int_of_string_opt with
           | None -> ()
           | Some id ->
               let tl = { l with size = term_font_size; mono = true; weight = 400; italic = false } in
               let cwid = advance u (font tl) "M" *. term_font_size in
               let x0 = n.x +. px and y0 = n.y +. py in
               let tfg = Option.value ~default:(opaque 0xd6dbe4) (color u "tfg") in
               report u "widget_geo"
                 [ vstr n.kind; C.VInt n.key; vint 0; vint (c n.x); vint (c n.y); vint (c n.w); vint (c n.h); vint (c c0); vint (c c1); vint (c c2); vint (c c3) ];
               report u "widget_cell"
                 [ vstr n.kind; C.VInt n.key; vint (font tl); vint (c term_font_size); vint (c term_line); vint (c (n.w -. px -. qx)); vint (c (n.h -. py -. qy)) ];
               if u.focus = Some (ident n) then report u "widget_focused" [ vstr n.kind; C.VInt n.key ];
               List.iter
                 (fun (row, col, text, style) ->
                   let fg, bg, bold, dim, gone, under = span_style u style in
                   let sx = x0 +. (float_of_int col *. cwid) and sy = y0 +. (float_of_int row *. term_line) in
                   if sy < i3 && sy +. term_line > i1 then begin
                     let cells = List.length (chars text) in
                     (match bg with Some bc -> rect 'F' sx sy (float_of_int cells *. cwid) term_line "" (a bc) 0. inner | None -> ());
                     if (not gone) && String.trim text <> "" then begin
                       let fc = a (Option.value ~default:tfg fg) in
                       let fc = if dim then with_alpha fc 0.6 else fc in
                       run sx sy term_line (font { tl with weight = (if bold then 700 else 400) }) term_font_size fc inner text;
                       if under then rect 'F' sx (sy +. term_line -. 2.) (float_of_int cells *. cwid) 1. "" fc 0. inner
                     end
                   end)
                 (u.term_spans id))
       | "Web" ->
           (* the host puts the system's web view there (a window of its own, over what is drawn): told where *)
           rect 'F' n.x n.y n.w n.h "" (named u "surface") 0. clip;
           report u "web_geo"
             [ vstr n.kind; C.VInt n.key; vint (int_of_float n.x); vint (int_of_float n.y); vint (int_of_float n.w); vint (int_of_float n.h);
               vstr (Option.value ~default:"" (attr n "src")) ]
       | _ ->
           let sp = spacing n l in
           List.iter
             (fun ln ->
               if n.y +. ln.ly < i3 && n.y +. ln.ly +. lh > i1 then begin
                 run ~sp (n.x +. ln.lx) (n.y +. ln.ly) lh (font l) l.size ink inner ln.t;
                 if has n "underline" then rect 'F' (n.x +. ln.lx) (n.y +. ln.ly +. lh -. 3.) ln.lw 1. "" ink 0. inner;
                 if has n "strike" then rect 'F' (n.x +. ln.lx) (n.y +. ln.ly +. (lh /. 2.)) ln.lw 1. "" ink 0. inner
               end)
             n.lines);
      List.iter (go l inner) n.kids;
      (* a list or scroll with more than it shows: where it is, at its edge *)
      if scrolls n then begin
        let sx, sy = Option.value ~default:(0., 0.) (Hashtbl.find_opt u.scrolled (ident n)) in
        let thumb = with_alpha (named u "text") 0.22 in
        if n.inner_h > n.h +. 1. then begin
          let bar = Float.max 24. (n.h *. n.h /. n.inner_h) in
          let at = (n.h -. bar) *. sy /. (n.inner_h -. n.h) in
          rect 'F' (n.x +. n.w -. 7.) (n.y +. at +. 2.) 4. (bar -. 4.) "" thumb 2. clip
        end;
        if n.inner_w > n.w +. 1. && over then begin
          let bar = Float.max 24. (n.w *. n.w /. n.inner_w) in
          let at = (n.w -. bar) *. sx /. (n.inner_w -. n.w) in
          rect 'F' (n.x +. at +. 2.) (n.y +. n.h -. 5.) (bar -. 4.) 3. "" thumb 1.5 clip
        end
      end
    end
  in
  let base = base_look u in
  List.iter (go base (0., 0., ww, wh)) u.roots;
  (* what lies over the whole window, in the order met *)
  while not (Queue.is_empty later) do
    let up, n = Queue.pop later in
    go ~top:true up (0., 0., ww, wh) n
  done;
  (match (u.drag, u.pointer) with
   | Some (i, _, _, true), Some (px, py) -> (
       let whole = (0., 0., ww, wh) in
       let accent = named u "accent" in
       (match !drop_hook u i px py with
        | Some (n, "before") -> rect 'F' (n.x -. 1.) n.y 3. n.h "" accent 1.5 whole
        | Some (n, "after") -> rect 'F' (n.x +. n.w -. 2.) n.y 3. n.h "" accent 1.5 whole
        | Some (n, at) ->
            let half = (n.w /. 2.) -. 12. in
            let zx, zw = match at with "left" -> (n.x +. 8., half) | "right" -> (n.x +. (n.w /. 2.) +. 4., half) | _ -> (n.x +. 8., n.w -. 16.) in
            rect 'F' zx (n.y +. 8.) zw (n.h -. 16.) "" (with_alpha accent 0.08) 10. whole;
            add (Printf.sprintf "D %d %d %d %d 150 %d 1000 1 0 0 %d %d" (c zx) (c (n.y +. 8.)) (c zw) (c (n.h -. 16.)) (with_alpha accent 0.7) (c ww) (c wh))
        | None -> ());
       match Hashtbl.find_opt u.by_id i with
       | Some n ->
           let l = { base with size = 12.; weight = 600 } in
           let label = match attr n "drag-label" with Some t when t <> "" -> t | _ -> if n.text <> "" then n.text else n.kind in
           let label = truncate u l label 260. in
           let hint = Option.value ~default:"" (attr n "drag-hint") in
           let hl = { base with size = 11. } in
           let hint = truncate u hl hint 420. in
           let w = Float.max (text_width u l label) (text_width u hl hint) +. 20. in
           let h = if hint = "" then 28. else 46. in
           let gx = Float.min (px +. 14.) (ww -. w -. 4.) and gy = Float.min (py +. 16.) (wh -. h -. 4.) in
           rect 'F' gx gy w h "" (named u "raised") 8. whole;
           rect 'S' gx gy w h " 100" (named u "line") 8. whole;
           run (gx +. 10.) (gy +. 6.) 17. (font l) l.size (named u "text") whole label;
           if hint <> "" then run (gx +. 10.) (gy +. 24.) 16. (font hl) hl.size (named u "muted") whole hint
       | None -> ())
   | _ -> ());
  List.rev !b

(* what is at a point, the topmost first; nothing under a <Modal> *)
let at_point u x y : node list =
  let inside (_, (c0, c1, c2, c3)) = x >= c0 && x < c2 && y >= c1 && y < c3 in
  let rec upto = function
    | [] -> []
    | ((n, _) as e) :: rest -> if inside e then if n.tag = "Modal" then [ n ] else n :: upto rest else upto rest
  in
  upto u.painted

(* Where a drag would drop: the innermost element under the point that takes
   drops (drop="before after", or "left center right": the halves, or the
   thirds, of its width), other than what is dragged, and the zone the point
   is in, if the element lists it. *)
let drop_at u (source : ident) x y : (node * string) option =
  match List.find_opt (fun n -> has n "drop" && ident n <> source) (at_point u x y) with
  | None -> None
  | Some n ->
      let zones = List.filter (fun z -> z <> "") (String.split_on_char ' ' (Option.value ~default:"" (attr n "drop"))) in
      let f = if n.w > 0. then (x -. n.x) /. n.w else 0. in
      let at =
        if List.mem "before" zones || List.mem "after" zones then if f < 0.5 then "before" else "after"
        else if f < 1. /. 3. then "left"
        else if f > 2. /. 3. then "right"
        else "center"
      in
      if List.mem at zones then Some (n, at) else None

let () = drop_hook := drop_at

(* ---------- what happens ---------- *)

let layout u =
  let ww, wh = u.win in
  let ww = float_of_int ww and wh = float_of_int wh in
  let base = base_look u in
  let y = ref 0. in
  List.iter
    (fun n ->
      if in_flow n then begin
        let nh = match attr n "height" with Some "fill" -> wh | _ -> ( match num n "height" with Some v -> v | None -> if List.length (List.filter in_flow u.roots) = 1 then wh else snd (pref ~w:ww u n base ww)) in
        place u n base 0. !y ww nh;
        y := !y +. nh
      end
      else if floats n && not (yes n "hidden") then place u n base 0. 0. ww wh)
    u.roots

let node u i = Hashtbl.find_opt u.by_id i
let focused u = Option.bind u.focus (node u)

(* the elements the keyboard's focus goes through, in page order *)
let focus_order u =
  let acc = ref [] in
  let rec go n = if not (yes n "hidden") then (if (takes_focus n || (n.tag = "Button" && not (disabled n))) && n.w > 0. then acc := n :: !acc; List.iter go n.kids) in
  List.iter go u.roots;
  List.rev !acc

(* a form's fields, by name *)
let form_fields u form =
  let acc = ref [] in
  let rec go n =
    (match (attr n "name", n.tag) with
     | Some name, ("Field" | "Area") -> acc := (name, (field_of u n).txt) :: !acc
     | Some name, "Select" -> acc := (name, fst (select_label u n)) :: !acc
     | _ -> ());
    List.iter go n.kids
  in
  go form;
  List.rev !acc

let submit u form =
  report u "app_submitted" [ vstr form.kind; C.VInt form.key ];
  List.iter (fun (name, v) -> report u "app_field" [ vstr name; vstr v ]) (form_fields u form)

let edited u n (f : field) =
  if has n "edit" then
    report u "app_edited" [ vstr n.kind; C.VInt n.key; vstr f.txt; vint (min f.caret f.anchor); vint (max f.caret f.anchor) ]

let listens n combo = match attr n "keys" with Some ks -> List.mem combo (String.split_on_char ' ' ks) | None -> false

(* the byte before or after [i] where a character of [s] starts *)
let prev_at s i = let j = ref (max 0 (i - 1)) in while !j > 0 && Char.code s.[!j] land 0xc0 = 0x80 do decr j done; !j
let next_at s i = let n = String.length s in let j = ref (min n (i + 1)) in while !j < n && Char.code s.[!j] land 0xc0 = 0x80 do incr j done; !j

let insert u n (f : field) (t : string) =
  let t = if n.tag = "Field" then String.concat " " (String.split_on_char '\n' t) else t in
  let lo = min f.caret f.anchor and hi = max f.caret f.anchor in
  f.txt <- String.sub f.txt 0 lo ^ t ^ String.sub f.txt hi (String.length f.txt - hi);
  f.caret <- lo + String.length t;
  f.anchor <- f.caret;
  edited u n f

(* the caret put where a press at (x, y) points *)
let caret_at u n (f : field) x y =
  let l =
    let rec chain n = match n.up with Some p -> look_of u (chain p) n | None -> look_of u (base_look u) n in
    chain n
  in
  let px, py, qx, qy = pads n in
  let el, et, _, _ = edges u n in
  let lh = line_height l in
  let rows = if n.tag = "Area" then String.split_on_char '\n' f.txt else [ f.txt ] in
  let r = max 0 (min (List.length rows - 1) (int_of_float ((y -. n.y -. py -. et +. f.fy) /. lh))) in
  let row = List.nth rows r in
  let target = x -. n.x -. px -. el +. f.fx in
  let fnt = font l in
  let rec along used at = function
    | ch :: rest ->
        let a = advance u fnt ch *. l.size in
        if used +. (a /. 2.) >= target then at else along (used +. a) (at + String.length ch) rest
    | [] -> at
  in
  let start = List.fold_left (fun s row -> s + String.length row + 1) 0 (List.filteri (fun i _ -> i < r) rows) in
  start + along 0. 0 (chars row)

let key_in_field u n (f : field) combo =
  let len = String.length f.txt in
  let shift = String.length combo > 6 && String.sub combo 0 6 = "shift+" in
  let k = if shift then String.sub combo 6 (String.length combo - 6) else combo in
  let move c = f.caret <- max 0 (min len c); if not shift then f.anchor <- f.caret in
  let line_start () = match String.rindex_from_opt f.txt (max 0 (f.caret - 1)) '\n' with Some i when f.caret > 0 -> i + 1 | _ -> 0 in
  let line_end () = match String.index_from_opt f.txt f.caret '\n' with Some i -> i | None -> len in
  match k with
  | "arrowleft" -> move (if f.caret <> f.anchor && not shift then min f.caret f.anchor else prev_at f.txt f.caret); true
  | "arrowright" -> move (if f.caret <> f.anchor && not shift then max f.caret f.anchor else next_at f.txt f.caret); true
  | "home" -> move (if n.tag = "Area" then line_start () else 0); true
  | "end" -> move (if n.tag = "Area" then line_end () else len); true
  | ("arrowup" | "arrowdown") when n.tag = "Area" ->
      let col = f.caret - line_start () in
      (if k = "arrowup" then begin
         let s = line_start () in
         if s > 0 then begin
           let ps = match String.rindex_from_opt f.txt (max 0 (s - 2)) '\n' with Some i when s >= 2 -> i + 1 | _ -> 0 in
           move (min (s - 1) (ps + col))
         end
       end
       else begin
         let e = line_end () in
         if e < len then begin
           let ne = match String.index_from_opt f.txt (e + 1) '\n' with Some i -> i | None -> len in
           move (min ne (e + 1 + col))
         end
       end);
      true
  | "backspace" ->
      if f.caret = f.anchor then f.anchor <- prev_at f.txt f.caret;
      insert u n f "";
      true
  | "delete" ->
      if f.caret = f.anchor then f.anchor <- next_at f.txt f.caret;
      insert u n f "";
      true
  | "mod+a" -> f.anchor <- 0; f.caret <- len; true
  | "mod+c" | "mod+x" ->
      let lo = min f.caret f.anchor and hi = max f.caret f.anchor in
      if hi > lo then begin
        u.set_clipboard (String.sub f.txt lo (hi - lo));
        if k = "mod+x" then insert u n f ""
      end;
      true
  | "enter" when n.tag = "Area" -> insert u n f "\n"; true
  | _ -> false

let set_focus u (n : node option) =
  let i = Option.map ident n in
  if i <> u.focus then begin
    u.focus <- i;
    match n with
    | Some n when edits n ->
        let f = field_of u n in
        f.anchor <- f.caret
    | _ -> ()
  end

let click u n =
  match (attr n "window", n.tag) with
  | Some act, _ when act <> "drag" -> report u "win_action" [ vstr act ]
  | _, "Select" ->
      let cur, _ = select_label u n in
      let items =
        List.filter_map
          (fun k -> if k.tag = "Option" then let v = Option.value ~default:k.text (attr k "value") in Some ((if v = cur then "* " else "  ") ^ v ^ "\t" ^ k.text) else None)
          n.kids
      in
      report u "select_menu" [ vint (int_of_float n.x); vint (int_of_float (n.y +. n.h)); vstr (String.concat "\n" ((n.kind ^ "\t" ^ Big_int_Z.string_of_big_int n.key) :: items)) ]
  | _ -> (
      match (n.tag, has n "submit", above n (fun p -> p.tag = "Form")) with
      | "Button", true, Some form -> submit u form
      | _ -> report u "app_click" [ vstr n.kind; C.VInt n.key ])

let handle u (ev : event) =
  let fl = float_of_int in
  let hits x y = at_point u (fl x) (fl y) in
  let target x y = List.find_opt acts (hits x y) in
  match ev with
  | Move (x, y) ->
      u.pointer <- Some (fl x, fl y);
      u.hover <- List.map ident (hits x y);
      (match u.drag with
       | Some (i, x0, y0, false) when Float.abs (fl x -. x0) +. Float.abs (fl y -. y0) > 5. -> u.drag <- Some (i, x0, y0, true)
       | _ -> ());
      (* dragged out of the window: the app hears of it at once (a project gets a window of its own) *)
      (match u.drag with
       | Some (i, _, _, true) ->
           let ww, wh = u.win in
           if x < 0 || y < 0 || x >= ww || y >= wh then begin
             (match node u i with Some n -> report u "app_dragged_out" [ vstr n.kind; C.VInt n.key ] | None -> ());
             u.drag <- None;
             u.pressed <- None
           end
       | _ -> ())
  | Leave ->
      u.pointer <- None;
      u.hover <- []
  | Press (x, y) | Double (x, y) ->
      let hs = hits x y in
      u.keyed <- false;
      u.hover <- List.map ident hs;
      u.pressed <- Option.map ident (List.find_opt acts hs);
      u.drag <- (match List.find_opt (fun n -> has n "drag") hs with Some n -> Some (ident n, fl x, fl y, false) | None -> None);
      (* the focus goes to what was pressed, if it takes it *)
      (match List.find_opt (fun n -> takes_focus n || n.tag = "Button") hs with
       | Some n when takes_focus n ->
           set_focus u (Some n);
           if edits n then begin
             let f = field_of u n in
             f.caret <- caret_at u n f (fl x) (fl y);
             f.anchor <- f.caret;
             if (match ev with Double _ -> true | _ -> false) then (f.anchor <- 0; f.caret <- String.length f.txt)
           end
       | Some _ -> ()
       | None -> set_focus u None)
  | Release (x, y) ->
      let was = u.pressed in
      u.pressed <- None;
      let dragged = u.drag in
      u.drag <- None;
      (match dragged with
       | Some (i, _, _, true) -> (
           (* a drag ends: dropped on what takes it, where the pointer is; no click *)
           match (node u i, drop_at u i (fl x) (fl y)) with
           | Some n, Some (onto, at) -> report u "app_dropped" [ vstr n.kind; C.VInt n.key; vstr onto.kind; C.VInt onto.key; vstr at ]
           | _ -> ())
       | _ -> ( match target x y with Some n when was = Some (ident n) -> click u n | _ -> ()));
      u.hover <- List.map ident (hits x y)
  | Wheel (x, y, dy) -> (
      let hs = hits x y in
      match List.find_opt (fun n -> n.tag = "Terminal" || (scrolls n && (n.inner_h > n.h +. 1. || n.inner_w > n.w +. 1.))) hs with
      | Some n when n.tag = "Terminal" -> report u "widget_wheel" [ vstr n.kind; C.VInt n.key; vint dy ]
      | Some n ->
          let sx, sy = Option.value ~default:(0., 0.) (Hashtbl.find_opt u.scrolled (ident n)) in
          let sideways = has n "wheel-x" || (n.inner_h <= n.h +. 1. && n.inner_w > n.w +. 1.) in
          Hashtbl.replace u.scrolled (ident n) (if sideways then (sx +. fl dy, sy) else (sx, sy +. fl dy))
      | None -> ())
  | Typed s | Paste s -> (
      match focused u with
      | Some n when edits n -> insert u n (field_of u n) s
      | Some n when n.tag = "Terminal" -> report u "widget_typed" [ vstr n.kind; C.VInt n.key; vstr s ]
      | Some n when n.tag = "Button" && s = " " -> click u n
      | Some n when listens n s -> report u "app_keydown" [ vstr n.kind; C.VInt n.key; vstr s ]
      | _ -> ())
  | Pick (kind, key, value) -> (
      match node u (kind, key) with
      | Some n ->
          Hashtbl.replace u.picks (ident n) value;
          report u "app_picked" [ vstr n.kind; C.VInt n.key; vstr value ]
      | None -> ())
  | Key combo -> (
      let next back =
        u.keyed <- true;
        let order = focus_order u in
        let order = if back then List.rev order else order in
        let rec after = function a :: (b :: _ as rest) -> if Some (ident a) = u.focus then Some b else after rest | _ -> None in
        set_focus u (match after order with Some n -> Some n | None -> List.nth_opt order 0)
      in
      match focused u with
      | Some n when listens n combo ->
          report u "app_keydown" [ vstr n.kind; C.VInt n.key; vstr combo ];
          if edits n then edited u n (field_of u n)
      | Some n when n.tag = "Terminal" -> report u "widget_key" [ vstr n.kind; C.VInt n.key; vstr combo ]
      | Some n when edits n ->
          if not (key_in_field u n (field_of u n) combo) then (
            match combo with
            | "enter" -> ( match above n (fun p -> p.tag = "Form") with Some form -> submit u form | None -> ())
            | "tab" -> next false
            | "shift+tab" -> next true
            | "escape" -> set_focus u None
            | _ -> ())
      | Some n -> (
          match combo with
          | "enter" | "space" when n.tag = "Button" -> click u n
          | "tab" -> next false
          | "shift+tab" -> next true
          | "escape" -> set_focus u None
          | _ -> ())
      | None -> ( match combo with "tab" -> next false | "shift+tab" -> next true | _ -> ()))

(* the app sets a field's text and selection *)
let set_text u kind key value start stop =
  match node u (kind, key) with
  | Some n when edits n ->
      let f = field_of u n in
      f.txt <- value;
      f.caret <- max 0 (min (String.length value) stop);
      f.anchor <- max 0 (min (String.length value) start);
      set_focus u (Some n)
  | _ ->
      Hashtbl.replace u.fields (kind, key) { txt = value; caret = stop; anchor = start; given = ""; fx = 0.; fy = 0. }

(* One draw: the page as it is now, in a window of [size], after [events].
   The display list (in paint order), and what is reported (see above). *)
let draw u ~(size : int * int) ~(page : C.fact list) ~(events : event list) : string list * C.fact list =
  u.out <- [];
  u.win <- size;
  set_page u page;
  let changed = u.fresh in
  if u.fresh then begin
    (* what the page no longer has is forgotten; what is new and asks for the focus takes it *)
    let now = Hashtbl.create 256 in
    Hashtbl.iter (fun i _ -> Hashtbl.replace now i ()) u.by_id;
    let first = Hashtbl.length u.known = 0 in
    let wanted = ref None in
    let rec go n = (if has n "autofocus" && (first || not (Hashtbl.mem u.known (ident n))) && !wanted = None then wanted := Some n); List.iter go n.kids in
    List.iter go u.roots;
    (match !wanted with Some n -> set_focus u (Some n) | None -> ());
    (match u.focus with Some i when not (Hashtbl.mem now i) -> u.focus <- None | _ -> ());
    Hashtbl.iter (fun i _ -> if not (Hashtbl.mem now i) then Hashtbl.remove u.fields i) (Hashtbl.copy u.fields);
    u.known <- now;
    u.hover <- List.filter (Hashtbl.mem now) u.hover;
    u.fresh <- false
  end;
  (* (events are read against what the last draw painted) *)
  if (changed || u.painted = []) && events <> [] then (layout u; ignore (paint u));
  List.iter (handle u) events;
  layout u;
  (* what newly asks to be scrolled to (scroll-to): the list or scroll it is in shows it *)
  let asking = Hashtbl.create 4 and moved = ref false in
  Hashtbl.iter
    (fun i n ->
      if yes n "scroll-to" then begin
        Hashtbl.replace asking i ();
        if not (Hashtbl.mem u.sought i) then
          match above n scrolls with
          | Some sc ->
              let sx, sy = Option.value ~default:(0., 0.) (Hashtbl.find_opt u.scrolled (ident sc)) in
              (* (where it is in the contents: its place now, and how far that is scrolled) *)
              if n.w > 0. || n.h > 0. then begin
                Hashtbl.replace u.scrolled (ident sc) (sx, Float.max 0. (n.y -. sc.y +. sy -. 10.));
                moved := true
              end
              else Hashtbl.remove asking i
          | None -> ()
      end)
    u.by_id;
  u.sought <- asking;
  if !moved then layout u;
  let ops = paint u in
  (* the pointer, where things are now *)
  (match u.pointer with Some (x, y) -> u.hover <- List.map ident (at_point u x y) | None -> ());
  (* where a press moves the window, and where in there it does not *)
  let c v = int_of_float (Float.round (v *. 100.)) in
  List.iter
    (fun (n, (c0, c1, c2, c3)) ->
      if attr n "window" = Some "drag" then report u "drag_area" [ vint (c c0); vint (c c1); vint (c (c2 -. c0)); vint (c (c3 -. c1)) ]
      else if (acts n || takes_focus n) && above n (fun p -> attr p "window" = Some "drag") <> None then
        report u "no_drag" [ vint (c c0); vint (c c1); vint (c (c2 -. c0)); vint (c (c3 -. c1)) ])
    u.painted;
  let cursor =
    match List.filter_map (fun i -> node u i) u.hover with
    | _ when (match u.drag with Some (_, _, _, true) -> true | _ -> false) -> "grabbing"
    | [] -> "default"
    | hs -> (
        match List.find_map (fun n -> attr n "cursor") hs with
        | Some cur -> cur
        | None -> if edits (List.hd hs) then "text" else if List.exists acts hs && (List.hd hs).tag <> "Modal" then "pointer" else "default")
  in
  report u "cursor" [ vstr cursor ];
  (* something blinks or pulses: when to draw again *)
  (match u.wake with Some w -> report u "anim_wake" [ vint w ] | None -> ());
  (ops, List.rev u.out)
