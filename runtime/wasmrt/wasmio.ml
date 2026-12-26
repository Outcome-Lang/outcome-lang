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

(* What one decode of an instance's output may read, in bytes of the memory
   it reads: rows (with a little for each, since a row costs the host more
   than its bytes) and string bytes, each counted every time it is read. The
   module chose every pointer and count, so nothing stops a header from
   naming the same megabyte as the string of a million rows; an honest image
   reads each of its bytes about once. By default the host's work is bounded
   by a multiple of the instance's memory; a sandbox passes a tighter budget
   (girwasm.ml). Past it the decode refuses (None: a bail), as for any
   malformed image. *)
let default_budget (n : int) : int = (1 lsl 20) + (if n <= max_int / 16 then 8 * n else max_int / 2)
let row_cost = 8

(* [write_rels i schemas facts base]: the relations' image (header of
   (ptr, count) pairs, then each relation) written at [base]; its length, or
   None if the codec refuses the facts or the image does not fit memory *)
let write_rels i schemas facts base =
  match C.encode_rels_n schemas facts base with
  | Some s when Wasmrt.mem_reserve i (base + String.length s) && Wasmrt.write i base s -> Some (String.length s)
  | _ -> None
(* the relations whose header is at [hdr] (as a module returns its outputs) *)
let read_rels ?budget (i : Wasmrt.inst) (schemas : C.ty list list) (hdr : int) : C.value list list list option =
  (* the view is used at once, before any other call into the instance,
     and does not leave this function *)
  let v = Wasmrt.view i in
  let n = Bigarray.Array1.dim v in
  let left = ref (match budget with Some b -> b | None -> default_budget n) in
  let b a = Char.code (Bigarray.Array1.unsafe_get v a) in
  (* the codec's [getb]: the byte at an address, 256 outside memory;
     [getw]: the same memory, 4 bytes at a time (2^32 when one is outside);
     [gets]: in bulk (None exactly when a byte of it is outside). Once the
     budget is spent every read answers "outside", which the proved decoder
     refuses. *)
  let getb a = if a >= 0 && a < n && (decr left; !left >= 0) then b a else 256 in
  let getw a =
    if a >= 0 && a + 4 <= n && (left := !left - 4; !left >= 0)
    then b a lor (b (a + 1) lsl 8) lor (b (a + 2) lsl 16) lor (b (a + 3) lsl 24) else 1 lsl 32 in
  let gets a k =
    if a < 0 || k < 0 || a + k > n || k > !left then None
    else begin
      left := !left - k;
      if k > 256 then Wasmrt.read i a k
      else begin
        let s = Bytes.create k in
        for j = 0 to k - 1 do Bytes.unsafe_set s j (Bigarray.Array1.unsafe_get v (a + j)) done;
        Some (Bytes.unsafe_to_string s)
      end
    end in
  let res = C.decode_rels_n getb getw gets schemas hdr in
  (* Keep [i] (whose finalizer frees the memory) reachable until here. *)
  ignore (Sys.opaque_identity i);
  res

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

exception Refused

(* Long strings kept from one decode to the next ([decode_reusing], the
   carried step's results): a string of [reuse_min] bytes or more whose
   bytes are those of a string the previous decode returned is returned as
   that same string instead of a new copy. *)
type reuse = {
  mutable last : string list;
  mutable cur : string list;
  mutable kept : int;
  mutable bytes : int;
  budget : int ref;
}
let reuse () : reuse = { last = []; cur = []; kept = 0; bytes = 0; budget = ref 0 }
let reuse_min = 1024
let reuse_max = 16
let reuse_cap = 8 lsl 20

let rec find_reused (v : view) p k (l : string list) : string =
  match l with
  | [] -> Wasmrt.view_sub v p k
  | s :: rest -> if String.length s = k && Wasmrt.view_eq v p s then s else find_reused v p k rest

let get_str (budget : int ref) (rc : reuse option) (v : view) n p k =
  if k = 0 then C.VStr ""
  else if p < 0 || p + k > n then raise Refused
  else begin
    if k > !budget then raise Refused;
    budget := !budget - k;
    if k <= 64 then begin
      let s = Bytes.create k in
      if k >= 8 then begin
        let j = ref 0 in
        while !j < k - 8 do
          Bytes.set_int64_ne s !j (get64u v (p + !j));
          j := !j + 8
        done;
        Bytes.set_int64_ne s (k - 8) (get64u v (p + k - 8))
      end else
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
  end

let get_int v a =
  let x = get64 v a in
  let i = Int64.to_int x in
  if Int64.of_int i <> x then raise Refused;
  C.VInt (Z.of_int i)

(* Unchecked column readers: callers verify the entire row span [p, p + cnt * rs)
   lies inside [0, n) once per relation before iterating over rows. *)
let col_reader (t, o) =
  match t with
  | C.TInt -> fun _ _ v _ a -> get_int v (a + o)
  | C.TBool ->
      fun _ _ v _ a ->
        let u = Int32.to_int (get32 v (a + o)) land 0xffffffff in
        if u = 0 then C.VBool false else if u = 1 then C.VBool true else raise Refused
  | C.TStr ->
      fun budget rc v n a ->
        let p = Int32.to_int (get32 v (a + o)) land 0xffffffff in
        let k = Int32.to_int (get32 v (a + o + 4)) land 0xffffffff in
        get_str budget rc v n p k
  | C.TUnit -> fun _ _ _ _ _ -> C.VUnit
  | _ -> fun _ _ _ _ _ -> raise Refused

let make_row_reader (cols : (C.ty * int) array) :
    int ref -> reuse option -> view -> int -> int -> C.value list =
  match cols with
  | [||] -> fun _ _ _ _ _ -> []
  | [| c0 |] ->
      let f0 = col_reader c0 in
      fun b rc v n a -> [ f0 b rc v n a ]
  | [| c0; c1 |] ->
      let f0 = col_reader c0 and f1 = col_reader c1 in
      fun b rc v n a ->
        let v0 = f0 b rc v n a in
        let v1 = f1 b rc v n a in
        [ v0; v1 ]
  | [| c0; c1; c2 |] ->
      let f0 = col_reader c0 and f1 = col_reader c1 and f2 = col_reader c2 in
      fun b rc v n a ->
        let v0 = f0 b rc v n a in
        let v1 = f1 b rc v n a in
        let v2 = f2 b rc v n a in
        [ v0; v1; v2 ]
  | [| c0; c1; c2; c3 |] ->
      let f0 = col_reader c0 and f1 = col_reader c1 and f2 = col_reader c2 and f3 = col_reader c3 in
      fun b rc v n a ->
        let v0 = f0 b rc v n a in
        let v1 = f1 b rc v n a in
        let v2 = f2 b rc v n a in
        let v3 = f3 b rc v n a in
        [ v0; v1; v2; v3 ]
  | _ ->
      let fs = Array.map col_reader cols in
      let len = Array.length fs in
      fun b rc v n a ->
        let rec go k =
          if k >= len then []
          else
            let x = (Array.unsafe_get fs k) b rc v n a in
            x :: go (k + 1)
        in
        go 0

(* one relation's layout: each column with its offset, the row size, and
   whether every column is flat (int, bool, str, unit) *)
type rlay = {
  cols : (C.ty * int) array;
  rs : int;
  last_end : int;
  flat : bool;
  packed_ints : bool;
  read_row : int ref -> reuse option -> view -> int -> int -> C.value list;
}

type codec = rlay array

let prepare (schemas : C.ty list list) : codec =
  let flat t = match t with C.TInt | C.TBool | C.TStr | C.TUnit -> true | _ -> false in
  let al t = match t with C.TInt -> 8 | C.TBool | C.TStr -> 4 | _ -> 1 in
  let sz t = match t with C.TInt | C.TStr -> 8 | C.TBool -> 4 | _ -> 0 in
  let up k o = (o + k - 1) / k * k in
  let layout ts =
    if Structured_codec.structured [ts] then
      let cols, rs = Structured_codec.layout ts in
      let cols = Array.of_list cols in
      { cols; rs; last_end = rs; flat = false; packed_ints = false; read_row = (fun _ _ _ _ _ -> raise Refused) }
    else
      let rec go off = function [] -> ([], off) | t :: ts -> let o = up (al t) off in let (l, e) = go (o + sz t) ts in ((t, o) :: l, e) in
      let (l, e) = go 0 ts in
      let cols = Array.of_list l in
      let is_flat = List.for_all flat ts in
      { cols; rs = up 8 e; last_end = e; flat = is_flat;
        packed_ints = ts <> [] && List.for_all ((=) C.TInt) ts;
        read_row = if is_flat then make_row_reader cols else (fun _ _ _ _ _ -> raise Refused) } in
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
          let size = if l.packed_ints then List.length rows * l.rs else up8 (rel rows 0) in
          go (k + 1) facts (tot + size) in
  go 0 facts (8 * Array.length c)

(* Callers have checked that the whole string fits. Copy common short
   fields a word at a time; the last word may overlap its predecessor.
   A native load and store preserve the bytes on either endian. *)
let put_string v at s =
  let len = String.length s in
  if len > 32 then Wasmrt.view_blit v at s
  else if len >= 8 then begin
    let i = ref 0 in
    while !i < len - 8 do
      set64u v (at + !i) (String.get_int64_ne s !i);
      i := !i + 8
    done;
    set64u v (at + len - 8) (String.get_int64_ne s (len - 8));
    true
  end else begin
    for i = 0 to len - 1 do Bigarray.Array1.unsafe_set v (at + i) (String.unsafe_get s i) done;
    true
  end

(* [write_image c v base total facts]: [encode_rels_n]'s image of [facts]
   (of size [total], from [image_size]) written at [base] of the view, every
   byte of [base, base + total) included (padding zeroed); false when the
   codec refuses the facts or the image does not fit the view (the bytes of
   [base, base + total) are then unspecified, nothing outside them is
   written). *)
let write_image ?(empty_ok = false) (c : codec) (v : view) (base : int) (total : int) (facts : C.value list list list) : bool =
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
               if not (put_string v !sp s) then raise Refused;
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
            if not l.flat && not (empty_ok && rows = []) then raise Refused;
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
  (* Clear large row buffers in bulk. Small spans, including the final
     alignment padding, avoid allocating a subview. *)
  if e - a >= 128 then Bigarray.Array1.fill (Bigarray.Array1.sub v a (e - a)) '\000' else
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
           if not (put_string v sp s) then raise Room;
           put_cols v n lc row (k + 1) vs (sp + m)
       | C.TUnit, C.VUnit -> put_cols v n lc row (k + 1) vs sp
       | _ -> raise Refused)

let rec put_rows v n (l : rlay) r rows sp =
  match rows with [] -> sp | vs :: rows -> put_rows v n l (r + l.rs) rows (put_cols v n l.cols r 0 vs sp)

(* An integer-only row fills its whole stride. It needs neither a padding
   pass nor a string area. *)
let rec put_int_cols v at stop = function
  | C.VInt z :: vs when at < stop ->
      set64 v at (Int64.of_int (int_of_z z));
      put_int_cols v (at + 8) stop vs
  | [] when at = stop -> ()
  | _ -> raise Refused

let rec put_int_rows v stride at = function
  | [] -> ()
  | vs :: rows ->
      let stop = at + stride in
      put_int_cols v at stop vs;
      put_int_rows v stride stop rows

(* the relations from [k] on, relation [k]'s image at [base + pos]; the
   image's length *)
let rec put_rels ~empty_ok (c : codec) v n base k pos facts =
  match facts with
  | [] -> if k <> Array.length c then raise Refused else pos
  | [] :: facts ->
      if k >= Array.length c then raise Refused;
      let l = Array.unsafe_get c k in
      if not l.flat && not empty_ok then raise Refused;
      let start = base + pos in
      if start >= lim then raise Refused;
      if not Sys.big_endian then set64u v (base + 8 * k) (Int64.of_int start)
      else (set32 v (base + 8 * k) (Int32.of_int start); set32 v (base + 8 * k + 4) 0l);
      put_rels ~empty_ok c v n base (k + 1) pos facts
  | rows :: facts ->
      if k >= Array.length c then raise Refused;
      let l = Array.unsafe_get c k in
      if not l.flat then raise Refused;
      let start = base + pos in
      let cnt = List.length rows in
      if l.rs = 0 && cnt > 1 then raise Refused;
      if l.rs > 0 && cnt > (n - start) / l.rs then raise Room;
      let rows_end = start + cnt * l.rs in
      let e =
        if l.packed_ints then begin
          put_int_rows v l.rs start rows;
          rows_end
        end else begin
          zero v start rows_end;
          let sp = put_rows v n l start rows rows_end in
          let e = start + up8 (sp - start) in
          if e > n then raise Room;
          zero v sp e;
          e
        end in
      let pos = e - base in
      if base + pos >= lim || cnt >= lim then raise Refused;
      set32 v (base + 8 * k) (Int32.of_int start);
      set32 v (base + 8 * k + 4) (Int32.of_int cnt);
      put_rels ~empty_ok c v n base (k + 1) pos facts

(* [write_view c v base facts]: [write_image] in one pass, without the size
   first: [encode_rels_n]'s image written at [base], with all row and
   string padding zeroed; its length, -1 when the codec refuses the facts,
   -2 when the image does not fit the view (nothing is written outside it; the bytes
   from [base] to the view's end are then unspecified, and the caller makes
   room and uses [image_size] and [write_image]). *)
let write_view ?(empty_ok = false) (c : codec) (v : view) (base : int) (facts : C.value list list list) : int =
  let n = Bigarray.Array1.dim v in
  try
    if base < 0 then raise Refused;
    if base > n || Array.length c > (n - base) / 8 then raise Room;
    put_rels ~empty_ok c v n base 0 (8 * Array.length c) facts
  with Refused -> -1 | Room -> -2

(* ---- decoding ---- *)

let u32 (v : view) n a = if a >= 0 && a + 4 <= n then Int32.to_int (get32 v a) land 0xffffffff else raise Refused

(* rows [0 .. r] of a relation at [p], from the last down, onto [acc].
   Caller has checked [p >= 0 && p + (r + 1) * l.rs <= n]. *)
let rec get_rows budget rc v n (l : rlay) p r acc =
  if r < 0 then acc else get_rows budget rc v n l p (r - 1) (l.read_row budget rc v n (p + r * l.rs) :: acc)

let rec get_int_cols v first stop acc =
  if first = stop then acc else
  let at = stop - 8 in
  get_int_cols v first at (get_int v at :: acc)

let rec get_int_rows v stride first stop acc =
  if first = stop then acc else
  let at = stop - stride in
  get_int_rows v stride first at (get_int_cols v at stop [] :: acc)

let rec get_rels budget rc (c : codec) v n k h =
  if k >= Array.length c then []
  else
    let p = u32 v n h in
    let cnt = u32 v n (h + 4) in
    let l = Array.unsafe_get c k in
    if not l.flat then raise Refused;
    if l.rs = 0 && cnt > 1 then raise Refused;
    (* the rows are paid for before any is read: a count past the budget
       allocates nothing *)
    if cnt > (!budget - 8) / (l.rs + row_cost) then raise Refused;
    budget := !budget - 8 - cnt * (l.rs + row_cost);
    let r =
      if cnt = 0 then []
      else if l.rs = 0 then [ l.read_row budget rc v n p ]
      else begin
        if p < 0 || p > n || (cnt - 1) > (n - p) / l.rs || p + (cnt - 1) * l.rs + l.last_end > n then raise Refused;
        if l.packed_ints then get_int_rows v l.rs p (p + cnt * l.rs) []
        else get_rows budget rc v n l p (cnt - 1) []
      end in
    r :: get_rels budget rc c v n (k + 1) (h + 8)


(* [decode c v h]: [decode_rels_n] on the view (its [getb], [getw] and
   [gets] all read [v], with the same bounds), for the schemas [c] was
   prepared from, at the header [h] *)
let budget_of budget (v : view) = match budget with Some b -> b | None -> default_budget (Bigarray.Array1.dim v)

let decode ?budget (c : codec) (v : view) (h : int) : C.value list list list option =
  try Some (get_rels (ref (budget_of budget v)) None c v (Bigarray.Array1.dim v) 0 h) with Refused -> None

(* [decode], its long strings shared with those the previous call with [r]
   returned where the bytes are the same *)
let decode_reusing ?budget (r : reuse) (c : codec) (v : view) (h : int) : C.value list list list option =
  let n = Bigarray.Array1.dim v in
  r.cur <- []; r.kept <- 0; r.bytes <- 0; r.budget := budget_of budget v;
  match get_rels r.budget (Some r) c v n 0 h with
  | rows -> r.last <- r.cur; r.cur <- []; Some rows
  | exception Refused -> r.last <- []; r.cur <- []; None

(* Structured values use their native GIR layout. Flat schemas continue
   through the established flat codec and its differential tests. *)
module Structured = struct
type codec = { flat : rlay array; has_struct : bool; schemas : C.ty list list }
let prepare schemas =
  let flat = prepare schemas in
  { flat; has_struct = Array.exists (fun (r : rlay) -> not r.flat) flat; schemas }
let structured = structured
let has_structured (c : codec) = c.has_struct
let empty_fast = Sys.getenv_opt "OL_WASM_EMPTY_FAST" <> Some "0"
let rows_structured (c : codec) facts =
  let rec go k = function
    | [] -> false
    | rows :: facts -> (k < Array.length c.flat && not c.flat.(k).flat && rows <> []) || go (k + 1) facts in
  (not empty_fast) || go 0 facts
let image_size c facts =
  if c.has_struct && rows_structured c facts then
    match Structured_codec.encode c.schemas facts 0 with Some s -> String.length s | None -> -1
  else image_size c.flat facts
let write_image c v base total facts =
  if c.has_struct && rows_structured c facts then
    match Structured_codec.encode c.schemas facts base with
    | Some s when String.length s = total -> Wasmrt.view_blit v base s
    | _ -> false
  else write_image ~empty_ok:true c.flat v base total facts
let write_view c v base facts =
  if c.has_struct && rows_structured c facts then
    match Structured_codec.encode c.schemas facts base with
    | None -> -1
    | Some s -> if Wasmrt.view_blit v base s then String.length s else -2
  else write_view ~empty_ok:true c.flat v base facts
(* the structured encoder itself, for the differential test *)
let reference_encode = Structured_codec.encode
let decode ?budget c v h =
  if c.has_struct then Structured_codec.decode ?budget c.schemas v h else decode ?budget c.flat v h
type nonrec reuse = reuse
let reuse = reuse
let decode_reusing ?budget r c v h =
  if c.has_struct then Structured_codec.decode ?budget c.schemas v h else decode_reusing ?budget r c.flat v h
let write_rels i schemas facts base =
  let encoded = if Structured_codec.structured schemas then Structured_codec.encode schemas facts base
    else C.encode_rels_n schemas facts base in
  match encoded with
  | Some s when Wasmrt.mem_reserve i (base + String.length s) && Wasmrt.write i base s -> Some (String.length s)
  | _ -> None
let read_rels ?budget i schemas header =
  if Structured_codec.structured schemas then begin
    let res = Structured_codec.decode ?budget schemas (Wasmrt.view i) header in
    ignore (Sys.opaque_identity i);
    res
  end else read_rels ?budget i schemas header
end
