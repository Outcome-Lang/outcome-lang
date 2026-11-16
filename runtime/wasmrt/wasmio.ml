(* Facts into and out of a Wasm instance's memory, through the proved codec
   (theories/WasmCodec.v, extracted into Oc_core: [encode_rels_n] and
   [decode_rels_n], defined as [encode_rels_s] and [decode_rels] and
   realized as byte loops checked against them). TRUSTED glue only: the
   bytes written are exactly [encode_rels_n]'s image, and the facts read
   are [decode_rels_n]'s result on the instance's memory ([getb] is the byte
   at an address, 256 outside memory), so [decode_rels_n_encode] applies. *)

module C = Oc_core
(* the structured layout's reference encoder, for runtime/test/wasm_codec_agrees.ml *)
module Structured_codec = Structured_codec
let structured = Structured_codec.structured

(* the instance's memory as the codec's [getb] (the byte at an address, or
   256 outside memory): a view of the memory itself, used at once (before
   any other call into the instance) *)
let getter (i : Wasmrt.inst) : int -> int =
  let v = Wasmrt.view i in
  let n = Bigarray.Array1.dim v in
  fun a -> if a >= 0 && a < n then Char.code (Bigarray.Array1.unsafe_get v a) else 256

(* [write_rels i schemas facts base]: the relations' image (header of
   (ptr, count) pairs, then each relation) written at [base]; its length, or
   None if the codec refuses the facts or the image does not fit memory *)
let write_rels i schemas facts base =
  match C.encode_rels_n schemas facts base with
  | Some s when Wasmrt.mem_reserve i (base + String.length s) && Wasmrt.write i base s -> Some (String.length s)
  | _ -> None
(* the relations whose header is at [hdr] (as a module returns its outputs) *)
let read_rels (i : Wasmrt.inst) (schemas : C.ty list list) (hdr : int) : C.value list list list option =
  let v = Wasmrt.view i in
  let n = Bigarray.Array1.dim v in
  let b a = Char.code (Bigarray.Array1.unsafe_get v a) in
  (* [getw]: the same memory, 4 bytes at a time (2^32 when one is outside,
     where [getter] gives 256); [gets]: in bulk (None exactly when a byte of
     it is outside) *)
  let getw a = if a >= 0 && a + 4 <= n then b a lor (b (a + 1) lsl 8) lor (b (a + 2) lsl 16) lor (b (a + 3) lsl 24) else 1 lsl 32 in
  let gets a k =
    if a < 0 || k < 0 || a + k > n then None
    else if k > 256 then Wasmrt.read i a k
    else begin
      let s = Bytes.create k in
      for j = 0 to k - 1 do Bytes.unsafe_set s j (Bigarray.Array1.unsafe_get v (a + j)) done;
      Some (Bytes.unsafe_to_string s)
    end in
  C.decode_rels_n (getter i) getw gets schemas hdr

(* ---- the codec on a byte view, layouts computed once (the carried step's
   path, girwasm.ml) ----

   TRUSTED realizations, like [encode_rels_n] and [decode_rels_n] in
   extraction/Extract.v and checked the same way
   (runtime/test/wasm_codec_agrees.ml, against the extracted
   [encode_rels_s] and [decode_rels]): the same layout (WasmCodec.v's
   [row_layout]: int 8/8, bool 4/4, str 8/4, unit 0/1, rows rounded to 8;
   each relation's rows, then its strings' bytes, then zeros to a multiple
   of 8; a header of (ptr, count) pairs first), the same refusals. What
   differs is only where the bytes go: the image is written straight into
   the memory view (its size computed first, so the host can make room),
   and decoding reads the view with the layouts prepared once per schema
   list instead of once per call. *)

type view = Wasmrt.view

external get32u : view -> int -> int32 = "%caml_bigstring_get32u"
external get64u : view -> int -> int64 = "%caml_bigstring_get64u"
external set32u : view -> int -> int32 -> unit = "%caml_bigstring_set32u"
external set64u : view -> int -> int64 -> unit = "%caml_bigstring_set64u"

(* little-endian, whatever the host (the primitives use its byte order) *)
let byte v a = Char.code (Bigarray.Array1.unsafe_get v a)
let get32 v a =
  if Sys.big_endian then Int32.of_int (byte v a lor (byte v (a + 1) lsl 8) lor (byte v (a + 2) lsl 16) lor (byte v (a + 3) lsl 24))
  else get32u v a
let get64 v a =
  if Sys.big_endian then
    Int64.logor (Int64.logand (Int64.of_int32 (get32 v a)) 0xffffffffL) (Int64.shift_left (Int64.of_int32 (get32 v (a + 4))) 32)
  else get64u v a
let set32 v a (x : int32) =
  if Sys.big_endian then
    for k = 0 to 3 do Bigarray.Array1.unsafe_set v (a + k) (Char.unsafe_chr ((Int32.to_int x lsr (8 * k)) land 0xff)) done
  else set32u v a x
let set64 v a (x : int64) =
  if Sys.big_endian then (set32 v a (Int64.to_int32 x); set32 v (a + 4) (Int64.to_int32 (Int64.shift_right_logical x 32)))
  else set64u v a x

(* one relation's layout: each column with its offset, the row size, and
   whether every column is flat (int, bool, str, unit) *)
type rlay = { cols : (C.ty * int) array; rs : int; flat : bool }

type codec = rlay array

let prepare (schemas : C.ty list list) : codec =
  let flat t = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let al t = match t with C.TInt -> 8 | C.TBool | C.TStr -> 4 | _ -> 1 in
  let sz t = match t with C.TInt | C.TStr -> 8 | C.TBool -> 4 | _ -> 0 in
  let up k o = (o + k - 1) / k * k in
  let layout ts =
    if Structured_codec.structured [ts] then
      let cols, rs = Structured_codec.layout ts in
      { cols = Array.of_list cols; rs; flat = false }
    else
    let rec go off = function [] -> ([], off) | t :: ts -> let o = up (al t) off in let (l, e) = go (o + sz t) ts in ((t, o) :: l, e) in
    let (l, e) = go 0 ts in
    { cols = Array.of_list l; rs = up 8 e; flat = List.for_all flat ts } in
  Array.of_list (List.map layout schemas)

let lim = 1 lsl 32
let up8 o = (o + 7) land (lnot 7)

(* the image's size: exact for the facts [encode_rels_n] accepts (as its
   own [total]); -1 when the number of relations differs (refused) *)
let image_size (c : codec) (facts : C.value list list list) : int =
  let rec strlen (cols : (C.ty * int) array) k vs acc =
    if k >= Array.length cols then acc
    else match fst cols.(k), vs with
      | C.TStr, C.VStr s :: vs -> strlen cols (k + 1) vs (acc + String.length s)
      | _, _ :: vs -> strlen cols (k + 1) vs acc
      | _, [] -> acc in
  let rec go k facts tot =
    match facts with
    | [] -> if k = Array.length c then tot else -1
    | rows :: facts ->
        if k >= Array.length c then -1
        else
          let l = c.(k) in
          let rec rel rows acc = match rows with [] -> acc | vs :: rows -> rel rows (strlen l.cols 0 vs (acc + l.rs)) in
          go (k + 1) facts (tot + up8 (rel rows 0)) in
  go 0 facts (8 * Array.length c)

exception Refused

(* [write_image c v base total facts]: [encode_rels_n]'s image of [facts]
   (of size [total], from [image_size]) written at [base] of the view, every
   byte of [base, base + total) included (padding zeroed); false when the
   codec refuses the facts or the image does not fit the view (the bytes of
   [base, base + total) are then unspecified, nothing outside them is
   written). *)
let write_image (c : codec) (v : view) (base : int) (total : int) (facts : C.value list list list) : bool =
  let n = Bigarray.Array1.dim v in
  if total < 0 || base < 0 || base + total > n || total land 7 <> 0 then false
  else begin
    let fin = base + total in
    (* zeros first: padding is never written *)
    let a = ref base in
    while !a < fin do set64 v !a 0L; a := !a + 8 done;
    let sp = ref 0 in
    let rec cols (lc : (C.ty * int) array) row k vs =
      match vs with
      | [] -> if k <> Array.length lc then raise Refused
      | x :: vs ->
          if k >= Array.length lc then raise Refused;
          let (t, o) = Array.unsafe_get lc k in
          let at = row + o in
          (match t, x with
           | C.TInt, C.VInt z ->
               if Big_int_Z.is_int_big_int z then set64 v at (Int64.of_int (Big_int_Z.int_of_big_int z)) else raise Refused
           | C.TBool, C.VBool b -> if b then Bigarray.Array1.unsafe_set v at '\001'
           | C.TStr, C.VStr s ->
               let m = String.length s in
               if !sp + m >= lim || !sp + m > fin then raise Refused;
               set32 v at (Int32.of_int !sp);
               set32 v (at + 4) (Int32.of_int m);
               if m <= 16 then
                 for j = 0 to m - 1 do Bigarray.Array1.unsafe_set v (!sp + j) (String.unsafe_get s j) done
               else if not (Wasmrt.view_blit v !sp s) then raise Refused;
               sp := !sp + m
           | C.TUnit, C.VUnit -> ()
           | _ -> raise Refused);
          cols lc row (k + 1) vs in
    try
      let pos = ref (8 * Array.length c) in
      let rec rels k facts =
        match facts with
        | [] -> if k <> Array.length c then raise Refused
        | rows :: facts ->
            if k >= Array.length c then raise Refused;
            let l = c.(k) in
            if not l.flat then raise Refused;
            let start = base + !pos in
            let cnt = List.length rows in
            if l.rs = 0 && cnt > 1 then raise Refused;
            (* the rows must lie inside the image ([image_size] counted
               them), so the unchecked stores below stay in it *)
            if start + cnt * l.rs > fin then raise Refused;
            sp := start + cnt * l.rs;
            List.iteri (fun r vs -> cols l.cols (start + r * l.rs) 0 vs) rows;
            pos := !pos + up8 (!sp - start);
            if base + !pos >= lim || cnt >= lim then raise Refused;
            set32 v (base + 8 * k) (Int32.of_int start);
            set32 v (base + 8 * k + 4) (Int32.of_int cnt);
            rels (k + 1) facts in
      rels 0 facts;
      !pos = total
    with Refused -> false
  end

exception Room

(* an int column's value: Zarith keeps every integer that fits OCaml's int
   as that int itself (an immediate), which is checked first; anything else
   goes through Zarith as [encode_rels_n] does *)
let int_of_z (z : Big_int_Z.big_int) : int =
  if Obj.is_int (Obj.repr z) then (Obj.magic z : int)
  else if Big_int_Z.is_int_big_int z then Big_int_Z.int_of_big_int z
  else raise Refused

let zero (v : view) a e =
  let a = ref a in
  while !a + 8 <= e do set64 v !a 0L; a := !a + 8 done;
  while !a < e do Bigarray.Array1.unsafe_set v !a '\000'; incr a done

(* one row's columns at [row]; its strings from [sp]; the next [sp] *)
let rec put_cols (v : view) n (lc : (C.ty * int) array) row k vs sp =
  match vs with
  | [] -> if k <> Array.length lc then raise Refused else sp
  | x :: vs ->
      if k >= Array.length lc then raise Refused;
      let (t, o) = Array.unsafe_get lc k in
      let at = row + o in
      (match t, x with
       | C.TInt, C.VInt z -> set64 v at (Int64.of_int (int_of_z z)); put_cols v n lc row (k + 1) vs sp
       | C.TBool, C.VBool b -> if b then Bigarray.Array1.unsafe_set v at '\001'; put_cols v n lc row (k + 1) vs sp
       | C.TStr, C.VStr s ->
           let m = String.length s in
           if sp + m >= lim then raise Refused;
           if sp + m > n then raise Room;
           set32 v at (Int32.of_int sp);
           set32 v (at + 4) (Int32.of_int m);
           if m <= 16 then
             for j = 0 to m - 1 do Bigarray.Array1.unsafe_set v (sp + j) (String.unsafe_get s j) done
           else if not (Wasmrt.view_blit v sp s) then raise Room;
           put_cols v n lc row (k + 1) vs (sp + m)
       | C.TUnit, C.VUnit -> put_cols v n lc row (k + 1) vs sp
       | _ -> raise Refused)

let rec put_rows v n (l : rlay) r rows sp =
  match rows with [] -> sp | vs :: rows -> put_rows v n l (r + l.rs) rows (put_cols v n l.cols r 0 vs sp)

(* the relations from [k] on, relation [k]'s image at [base + pos]; the
   image's length *)
let rec put_rels (c : codec) v n base k pos facts =
  match facts with
  | [] -> if k <> Array.length c then raise Refused else pos
  | rows :: facts ->
      if k >= Array.length c then raise Refused;
      let l = Array.unsafe_get c k in
      if not l.flat then raise Refused;
      let start = base + pos in
      let cnt = List.length rows in
      if l.rs = 0 && cnt > 1 then raise Refused;
      let rows_end = start + cnt * l.rs in
      if rows_end > n then raise Room;
      zero v start rows_end;
      let sp = put_rows v n l start rows rows_end in
      let e = start + up8 (sp - start) in
      if e > n then raise Room;
      zero v sp e;
      let pos = e - base in
      if base + pos >= lim || cnt >= lim then raise Refused;
      set32 v (base + 8 * k) (Int32.of_int start);
      set32 v (base + 8 * k + 4) (Int32.of_int cnt);
      put_rels c v n base (k + 1) pos facts

(* [write_view c v base facts]: [write_image] in one pass, without the size
   first: [encode_rels_n]'s image written at [base], each relation's rows
   zeroed before its columns are written and its padding after its
   strings; its length, -1 when the codec refuses the facts, -2 when the
   image does not fit the view (nothing is written outside it; the bytes
   from [base] to the view's end are then unspecified, and the caller makes
   room and uses [image_size] and [write_image]). *)
let write_view (c : codec) (v : view) (base : int) (facts : C.value list list list) : int =
  let n = Bigarray.Array1.dim v in
  try
    if base < 0 then raise Refused;
    if base + 8 * Array.length c > n then raise Room;
    put_rels c v n base 0 (8 * Array.length c) facts
  with Refused -> -1 | Room -> -2

(* ---- decoding ---- *)

let u32 (v : view) n a = if a >= 0 && a + 4 <= n then Int32.to_int (get32 v a) land 0xffffffff else raise Refused

(* Long strings kept from one decode to the next ([decode_reusing], the
   carried step's results): a string of [reuse_min] bytes or more whose
   bytes are those of a string the previous decode returned is returned as
   that same string instead of a new copy. The facts decoded are the same
   values either way (strings are immutable); what is saved is the
   allocation, which for a long string is made in the major heap and paid
   for in collector work (about a third of a nanosecond a byte in the
   suite's process: some 20 us of each 70 kB page). A handler asked for the
   same page again answers with the same bytes, and then the copy is a
   comparison. At most [reuse_max] strings and [reuse_cap] bytes are kept. *)
type reuse = { mutable last : string list; mutable cur : string list; mutable kept : int; mutable bytes : int }
let reuse () : reuse = { last = []; cur = []; kept = 0; bytes = 0 }
let reuse_min = 1024
let reuse_max = 16
let reuse_cap = 8 lsl 20

let rec find_reused (v : view) p k (l : string list) : string =
  match l with
  | [] -> Wasmrt.view_sub v p k
  | s :: rest -> if String.length s = k && Wasmrt.view_eq v p s then s else find_reused v p k rest

let get_str (rc : reuse option) (v : view) n p k =
  if k = 0 then C.VStr ""
  else if p < 0 || p + k > n then raise Refused
  else if k <= 32 then begin
    let s = Bytes.create k in
    for j = 0 to k - 1 do Bytes.unsafe_set s j (Bigarray.Array1.unsafe_get v (p + j)) done;
    C.VStr (Bytes.unsafe_to_string s)
  end
  else
    match rc with
    | Some r when k >= reuse_min ->
        let s = find_reused v p k r.last in
        if r.kept < reuse_max && r.bytes + k <= reuse_cap then begin
          r.cur <- s :: r.cur; r.kept <- r.kept + 1; r.bytes <- r.bytes + k
        end;
        C.VStr s
    | _ -> C.VStr (Wasmrt.view_sub v p k)

let get_field rc (v : view) n t a =
  match t with
  | C.TInt ->
      if a < 0 || a + 8 > n then raise Refused;
      let x = get64 v a in
      if Int64.compare x (Int64.of_int min_int) >= 0 && Int64.compare x (Int64.of_int max_int) <= 0
      then C.VInt (Big_int_Z.big_int_of_int (Int64.to_int x)) else raise Refused
  | C.TBool -> let u = u32 v n a in if u = 0 then C.VBool false else if u = 1 then C.VBool true else raise Refused
  | C.TStr -> let p = u32 v n a in let k = u32 v n (a + 4) in get_str rc v n p k
  | C.TUnit -> C.VUnit
  | _ -> raise Refused

let rec get_cols rc v n (lc : (C.ty * int) array) a k =
  if k >= Array.length lc then []
  else
    let (t, o) = Array.unsafe_get lc k in
    let x = get_field rc v n t (a + o) in
    x :: get_cols rc v n lc a (k + 1)

(* rows [0 .. r] of a relation at [p], from the last down (a count past the
   memory fails at once), onto [acc] *)
let rec get_rows rc v n (l : rlay) p r acc =
  if r < 0 then acc else get_rows rc v n l p (r - 1) (get_cols rc v n l.cols (p + r * l.rs) 0 :: acc)

let rec get_rels rc (c : codec) v n k h =
  if k >= Array.length c then []
  else
    let p = u32 v n h in
    let cnt = u32 v n (h + 4) in
    let l = Array.unsafe_get c k in
    if not l.flat then raise Refused;
    if l.rs = 0 && cnt > 1 then raise Refused;
    let r = get_rows rc v n l p (cnt - 1) [] in
    r :: get_rels rc c v n (k + 1) (h + 8)

(* [decode c v h]: [decode_rels_n] on the view (its [getb], [getw] and
   [gets] all read [v], with the same bounds), for the schemas [c] was
   prepared from, at the header [h] *)
let decode (c : codec) (v : view) (h : int) : C.value list list list option =
  try Some (get_rels None c v (Bigarray.Array1.dim v) 0 h) with Refused -> None

(* [decode], its long strings shared with those the previous call with [r]
   returned where the bytes are the same *)
let decode_reusing (r : reuse) (c : codec) (v : view) (h : int) : C.value list list list option =
  r.cur <- []; r.kept <- 0; r.bytes <- 0;
  match get_rels (Some r) c v (Bigarray.Array1.dim v) 0 h with
  | rows -> r.last <- r.cur; r.cur <- []; Some rows
  | exception Refused -> r.last <- []; r.cur <- []; None

(* Structured values use their native GIR layout. Flat schemas continue
   through the established flat codec and its differential tests. *)
module Structured = struct
type nonrec codec = codec
let prepare = prepare
let structured = structured
let schemas c = Array.to_list (Array.map (fun r -> Array.to_list (Array.map fst r.cols)) c)
let has_structured c = Array.exists (fun r -> not r.flat) c
(* A relation with structured columns that is passed without rows (a
   view's row input always is) has the same image in both layouts: its
   header pair (where its rows would start, zero) and nothing else, as a
   flat relation of no columns has. So when every structured relation of
   [facts] is empty, the image is the flat codec's for [c] with those
   relations taken as relations of no columns, written straight into the
   view in one pass, instead of [Structured_codec.encode]'s buffer, layouts
   and copy on every step (about a microsecond and a half of each step of a
   program with a list-valued view). runtime/test/wasm_codec_agrees.ml
   compares the two images byte for byte. *)
let flat_memo : (codec * codec) option ref = ref None
let flat_of (c : codec) : codec =
  match !flat_memo with
  | Some (c0, f) when c0 == c -> f
  | _ ->
      let f = Array.map (fun r -> if r.flat then r else { cols = [||]; rs = 0; flat = true }) c in
      flat_memo := Some (c, f); f
let rec structured_empty_go (c : codec) k (facts : C.value list list list) =
  match facts with
  | [] -> true
  | rows :: rest -> (k >= Array.length c || (Array.unsafe_get c k).flat || rows = []) && structured_empty_go c (k + 1) rest
(* OL_WASM_EMPTY_FAST=0: always through Structured_codec, as before (A/B) *)
let empty_fast = Sys.getenv_opt "OL_WASM_EMPTY_FAST" <> Some "0"
let structured_empty c k facts = empty_fast && structured_empty_go c k facts
let image_size c facts =
  if has_structured c then
    if structured_empty c 0 facts then image_size (flat_of c) facts else
    match Structured_codec.encode (schemas c) facts 0 with Some s -> String.length s | None -> -1
  else image_size c facts
let write_image c v base total facts =
  if has_structured c then
    if structured_empty c 0 facts then write_image (flat_of c) v base total facts else
    match Structured_codec.encode (schemas c) facts base with
    | Some s when String.length s = total -> Wasmrt.view_blit v base s
    | _ -> false
  else write_image c v base total facts
let write_view c v base facts =
  if has_structured c then
    if structured_empty c 0 facts then write_view (flat_of c) v base facts else
    match Structured_codec.encode (schemas c) facts base with
    | None -> -1
    | Some s -> if Wasmrt.view_blit v base s then String.length s else -2
  else write_view c v base facts
let decode c v h =
  if has_structured c then Structured_codec.decode (schemas c) v h else decode c v h
type nonrec reuse = reuse
let reuse = reuse
let decode_reusing r c v h =
  if has_structured c then Structured_codec.decode (schemas c) v h else decode_reusing r c v h
let write_rels i schemas facts base =
  let encoded = if Structured_codec.structured schemas then Structured_codec.encode schemas facts base
    else C.encode_rels_n schemas facts base in
  match encoded with
  | Some s when Wasmrt.mem_reserve i (base + String.length s) && Wasmrt.write i base s -> Some (String.length s)
  | _ -> None
let read_rels i schemas header =
  if Structured_codec.structured schemas then Structured_codec.decode schemas (Wasmrt.view i) header
  else read_rels i schemas header
end
