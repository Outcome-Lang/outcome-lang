(* std/term.ol against a reference terminal (xterm.js): each case in
   term_conf/cases (a size, then chunks of what a program printed) is fed to
   term.ol on the verified core, a tick a chunk, as the desktop host feeds it
   (cut where a character ends, invalid UTF-8 made U+FFFD); the screen it
   ends with, dumped as term_conf/xterm_dump.js dumps xterm.js's, is compared
   with the case's golden (made once by xterm_dump.js, committed, so this
   test needs no node). A difference listed in term_conf/known.txt (a case,
   the lines it covers, and why) is reported but does not fail the test.

   usage: term_conform [-v] [-dump] [-upto N] [CASE...]  (-v: every
   difference, not the first few; -dump: print term.ol's dump of each case;
   -upto N: feed only the first N chunks) *)

module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let dir = if Sys.file_exists "term_conf" then "term_conf" else Filename.concat "test" "term_conf"
(* TC_FILE: another version of the program, to compare *)
let file = match Sys.getenv_opt "TC_FILE" with Some f -> f | None -> Filename.concat (Elab.std_dir ()) "term.ol"
let src = read_file file
let p = Elab.compile ~file src
let vint i = C.VInt (Zint.z_of_int i)

(* the fields of term.ol's vt record, in order, from its source (a record's
   value nests to the right, like a tuple of its parts) *)
let vt_fields =
  let a = Str.search_forward (Str.regexp_string "type vt = (") src 0 + String.length "type vt = (" in
  let b = String.index_from src a ')' in
  List.map
    (fun f -> String.trim (List.hd (String.split_on_char ':' f)))
    (String.split_on_char ',' (String.sub src a (b - a)))

let rec flat n v = if n = 1 then [ v ] else match v with C.VPair (a, b) -> a :: flat (n - 1) b | _ -> failwith "vt"
let field fs name = List.assoc name fs
let int_of = function C.VInt z -> Z.to_int z | _ -> failwith "int"
let str_of = function C.VStr s -> s | _ -> failwith "str"
let bool_of = function C.VBool b -> b | _ -> failwith "bool"

(* the host's: a character its last bytes start waits for the next chunk *)
let utf8_cut s =
  let n = String.length s in
  let rec back i k =
    if i < 0 || k > 3 then n
    else
      let c = Char.code s.[i] in
      if c land 0xC0 = 0x80 then back (i - 1) (k + 1)
      else if c >= 0xC0 then
        let need = if c >= 0xF0 then 4 else if c >= 0xE0 then 3 else 2 in
        if n - i < need then i else n
      else n
  in
  back (n - 1) 0

let utf8_fix s =
  if C.utf8_valid s then s
  else begin
    let b = Buffer.create (String.length s + 16) in
    let n = String.length s in
    let rec go i =
      if i < n then begin
        let d = String.get_utf_8_uchar s i in
        let k = Uchar.utf_decode_length d in
        if Uchar.utf_decode_is_valid d then Buffer.add_string b (String.sub s i k) else Buffer.add_string b "\xef\xbf\xbd";
        go (i + max 1 k)
      end
    in
    go 0;
    Buffer.contents b
  end

(* a case: its size and chunks *)
let read_case f =
  let s = read_file f in
  let i = String.index s '\n' in
  let cols, rows = Scanf.sscanf (String.sub s 0 i) " %d %d" (fun c r -> (c, r)) in
  let rec go i acc =
    if i >= String.length s then List.rev acc
    else
      let j = String.index_from s i '\n' in
      let n = int_of_string (String.sub s i (j - i)) in
      go (j + 1 + n) (String.sub s (j + 1) n :: acc)
  in
  (cols, rows, go (i + 1) [])

(* ---------- the dump (as xterm_dump.js writes it) ---------- *)

let uchars s =
  let rec go i acc =
    if i >= String.length s then List.rev acc
    else
      let d = String.get_utf_8_uchar s i in
      let k = Uchar.utf_decode_length d in
      go (i + max 1 k) (String.sub s i k :: acc)
  in
  go 0 []

let quote_char b ch =
  if ch = "\\" then Buffer.add_string b "\\\\"
  else if ch = "\"" then Buffer.add_string b "\\\""
  else if String.length ch = 1 && (Char.code ch.[0] < 32 || Char.code ch.[0] = 127) then
    Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code ch.[0]))
  else Buffer.add_string b ch

let quote s =
  let b = Buffer.create 64 in
  Buffer.add_char b '"';
  List.iter (quote_char b) (uchars s);
  Buffer.add_char b '"';
  Buffer.contents b

let pad = "\xe2\x80\x8b"

(* a row's text as cells: a wide character's pad as \z, trailing blanks left out *)
let quote_cells t =
  let cs = List.map (fun c -> if c = pad then "\000z" else c) (uchars t) in
  let rec drop = function " " :: r -> drop r | r -> r in
  let cs = List.rev (drop (List.rev cs)) in
  let b = Buffer.create 64 in
  Buffer.add_char b '"';
  List.iter (fun c -> if c = "\000z" then Buffer.add_string b "\\z" else quote_char b c) cs;
  Buffer.add_char b '"';
  Buffer.contents b

let pen_at s x =
  let pw = 24 in
  if (x + 1) * pw > String.length s then "0:-1:-1" else String.trim (String.sub s (x * pw) pw)

let runs cols s =
  let pens = Array.init cols (pen_at s) in
  let out = ref [] and a = ref 0 in
  for x = 1 to cols do
    if x = cols || pens.(x) <> pens.(!a) then begin
      if pens.(!a) <> "0:-1:-1" then out := Printf.sprintf "%d-%d %s" !a (x - 1) pens.(!a) :: !out;
      a := x
    end
  done;
  String.concat " " (List.rev !out)

let has_bit n b = n / b mod 2 = 1

(* feeds a case to term.ol; its dump, as lines *)
let upto = ref max_int

let ol_dump (cols, rows, chunks) =
  let chunks = List.filteri (fun i _ -> i < !upto) chunks in
  let fuel = 100_000 in
  let ist = ref (C.ist_new fuel p.Elab.prog (C.add_facts [] [])) and rid = ref 0 in
  let reply = Buffer.create 16 and bells = ref 0 in
  let tick inputs =
    incr rid;
    match C.ist_tick !ist (List.map (fun (r, vs) -> (r, vint !rid :: vs)) inputs) with
    | Some (((i, _), _), out) ->
        ist := i;
        List.iter
          (function
            | "reply", [ _; C.VStr b ] -> Buffer.add_string reply b
            | "bell", [ _ ] -> incr bells
            | _ -> ())
          out
    | None -> failwith (Printf.sprintf "tick %d ran out of fuel" !rid)
  in
  tick [ ("size", [ vint cols; vint rows ]) ];
  let tail = ref "" in
  List.iter
    (fun c ->
      let s = !tail ^ c in
      let cut = utf8_cut s in
      tail := String.sub s cut (String.length s - cut);
      if cut > 0 then tick [ ("data", [ C.VStr (utf8_fix (String.sub s 0 cut)) ]) ])
    chunks;
  let db = (C.ist_db !ist) in
  let v =
    match List.find_map (function "term", [ v ] -> Some v | _ -> None) db with
    | Some v -> List.combine vt_fields (flat (List.length vt_fields) v)
    | None -> failwith "no term fact"
  in
  let gi n = int_of (field v n) and gb n = bool_of (field v n) in
  let modes = gi "modes" in
  let bit b = if has_bit modes b then 1 else 0 in
  let rows_of rel =
    List.sort compare
      (List.filter_map (function r, [ C.VInt y; C.VStr t; C.VStr s ] when r = rel -> Some (Z.to_int y, t, s) | _ -> None) db)
  in
  let out = ref [] in
  let add fmt = Printf.ksprintf (fun l -> out := l :: !out) fmt in
  add "size %d %d" (gi "cols") (gi "rows");
  add "cursor %d %d" (gi "x") (gi "y");
  add "pendwrap %d" (if gb "wrap" then 1 else 0);
  add "alt %d" (if gb "alt" then 1 else 0);
  add "region %d %d" (gi "top") (gi "bot");
  add "modes cursor=%d wrap=%d appcur=%d paste=%d insert=%d origin=%d mouse=%d sgrmouse=%d focus=%d keypad=%d" (bit 1)
    (bit 2) (bit 4) (bit 8) (bit 16) (bit 32) (bit 64) (bit 128) (bit 256) (bit 512);
  add "title %s" (quote (str_of (field v "title")));
  add "bell %d" !bells;
  add "reply %s" (quote (Buffer.contents reply));
  let c = gi "cols" in
  let scr = rows_of "row" in
  for y = 0 to gi "rows" - 1 do
    let t, s = match List.find_opt (fun (r, _, _) -> r = y) scr with Some (_, t, s) -> (t, s) | None -> ("", "") in
    add "row %d %s" y (quote_cells t);
    let r = runs c s in
    if r <> "" then add "style %d %s" y r
  done;
  let sb = rows_of "sb" in
  add "sbcount %d" (List.length sb);
  List.iteri
    (fun k (_, t, s) ->
      add "sb %d %s" k (quote_cells t);
      let r = runs c s in
      if r <> "" then add "sbstyle %d %s" k r)
    sb;
  List.rev !out

(* ---------- comparing ---------- *)

(* a line's key: its first word, and the second for the lines of rows *)
let key_of l =
  match String.split_on_char ' ' l with
  | w :: n :: _ when List.mem w [ "row"; "style"; "sb"; "sbstyle" ] -> w ^ " " ^ n
  | w :: _ -> w
  | [] -> ""

let lines_of s = List.filter (( <> ) "") (String.split_on_char '\n' s)

(* known.txt: "CASE KEY[*] -- why" (KEY a line's key, or with * its start:
   "row*" every row), # comments *)
let known =
  let f = Filename.concat dir "known.txt" in
  if not (Sys.file_exists f) then []
  else
    List.filter_map
      (fun l ->
        let l = String.trim l in
        if l = "" || l.[0] = '#' then None
        else
          let body, why =
            match Str.bounded_split (Str.regexp_string " -- ") l 2 with [ b; w ] -> (b, w) | _ -> (l, "")
          in
          match String.split_on_char ' ' (String.trim body) with
          | case :: key -> Some (case, String.concat " " key, why)
          | [] -> None)
      (lines_of (read_file f))

let covers pat key =
  let n = String.length pat in
  if n > 0 && pat.[n - 1] = '*' then String.length key >= n - 1 && String.sub key 0 (n - 1) = String.sub pat 0 (n - 1)
  else pat = key

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  let verbose = List.mem "-v" args and dump = List.mem "-dump" args in
  (* -upto N: the first N chunks only (with -dump, to see where a screen goes wrong) *)
  let rec opt = function "-upto" :: n :: r -> upto := int_of_string n; opt r | a :: r -> a :: opt r | [] -> [] in
  let args = opt args in
  let only = List.filter (fun a -> a <> "" && a.[0] <> '-') args in
  let cdir = Filename.concat dir "cases" in
  let names =
    List.sort compare
      (List.filter_map
         (fun f -> if Filename.check_suffix f ".case" then Some (Filename.chop_suffix f ".case") else None)
         (Array.to_list (Sys.readdir cdir)))
  in
  let names = if only = [] then names else List.filter (fun n -> List.mem n only) names in
  let pass = ref 0 and kn = ref 0 and failed = ref [] and used = Hashtbl.create 16 in
  List.iter
    (fun name ->
      let ours = ol_dump (read_case (Filename.concat cdir (name ^ ".case"))) in
      if dump then (Printf.printf "== %s\n" name; List.iter print_endline ours);
      let gold = lines_of (read_file (Filename.concat cdir (name ^ ".golden"))) in
      let tbl l = let h = Hashtbl.create 64 in List.iter (fun x -> Hashtbl.replace h (key_of x) x) l; h in
      let th = tbl ours and gh = tbl gold in
      let keys = List.sort_uniq compare (List.map key_of gold @ List.map key_of ours) in
      (* in the order of the dump: the screen's lines first *)
      let order k = match List.find_index (fun l -> key_of l = k) gold with Some i -> i | None -> 1_000_000 in
      let keys = List.stable_sort (fun a b -> compare (order a) (order b)) keys in
      let diffs = List.filter (fun k -> Hashtbl.find_opt th k <> Hashtbl.find_opt gh k) keys in
      let unknown =
        List.filter
          (fun k ->
            match List.find_opt (fun (c, pat, _) -> c = name && covers pat k) known with
            | Some (c, pat, _) -> Hashtbl.replace used (c, pat) (); false
            | None -> true)
          diffs
      in
      if diffs = [] then incr pass
      else if unknown = [] then incr kn
      else begin
        failed := name :: !failed;
        Printf.printf "--- %s: %d lines differ (- xterm.js, + term.ol)\n" name (List.length unknown);
        List.iteri
          (fun i k ->
            if verbose || i < 12 then begin
              (match Hashtbl.find_opt gh k with Some l -> Printf.printf "  - %s\n" l | None -> Printf.printf "  - (no %s)\n" k);
              match Hashtbl.find_opt th k with Some l -> Printf.printf "  + %s\n" l | None -> Printf.printf "  + (no %s)\n" k
            end)
          unknown;
        if (not verbose) && List.length unknown > 12 then Printf.printf "  ... and %d more\n" (List.length unknown - 12)
      end)
    names;
  List.iter
    (fun (c, pat, why) ->
      if List.mem c names && not (Hashtbl.mem used (c, pat)) then
        Printf.printf "known difference no longer seen: %s %s (%s)\n" c pat why)
    known;
  let n = List.length names in
  Printf.printf "term conformance: %d of %d cases as xterm.js, %d with known differences, %d failing%s\n" !pass n !kn
    (List.length !failed)
    (if !failed = [] then "" else ": " ^ String.concat " " (List.rev !failed));
  if !failed <> [] then exit 1
