(* OL_WASM_SYMBOLS=1 (W8; theories/Symbols.v, SymbolsGir.v, SymbolsWasm.v):
   the host's side of symbols, string columns the program reads only by
   equality, carried as integers. [sg] is the involution the theorems take
   ([Symbols.sym_tick]: sg_inv, sg_short): a string of at most 7 bytes is
   its [Symbols.pack] (its bytes plus one as base-257 digits, the first the
   lowest; at least 0), a longer one -(1 + its index in this table), an
   integer that stands for a string that string, and every other value
   itself. The table only grows, so each answer it gave is the final
   table's: the program's constants are renamed when it is compiled
   (Symbols.sym_prog calls [sg]), each tick's inputs on the way in, the
   module's rows on the way out (TRUSTED glue: that this is an involution,
   and [rows] below, which is [norm (map rnf ...)] slot by slot). *)

module C = Oc_core

type t = { ids : (string, int) Hashtbl.t; mutable names : string array; mutable n : int }
let create () = { ids = Hashtbl.create 256; names = Array.make 64 ""; n = 0 }
(* [Symbols.pack], for strings of at most 7 bytes *)
let pack s =
  let r = ref 0 in
  for i = 6 downto 0 do
    r := !r * 257 + (if i < String.length s then Char.code (String.unsafe_get s i) + 1 else 0)
  done;
  !r
(* the string of at most 7 bytes a nonnegative integer packs, if any *)
let unpack n =
  let b = Bytes.create 7 in
  let rec go n i len =
    if i = 7 then (if n = 0 then Some (Bytes.sub_string b 0 len) else None)
    else
      let d = n mod 257 in
      if d = 0 then go (n / 257) (i + 1) len
      else if len < i then None
      else (Bytes.unsafe_set b i (Char.unsafe_chr (d - 1)); go (n / 257) (i + 1) (i + 1)) in
  if n < 0 then None else go n 0 0
let intern t s =
  match Hashtbl.find_opt t.ids s with
  | Some i -> i
  | None ->
      let i = t.n in
      if i = Array.length t.names then begin
        let a = Array.make (2 * i) "" in
        Array.blit t.names 0 a 0 i;
        t.names <- a
      end;
      t.names.(i) <- s; t.n <- i + 1; Hashtbl.add t.ids s i; i
let sg t (v : C.value) : C.value =
  match v with
  | C.VStr s ->
      if String.length s <= 7 then C.VInt (Big_int_Z.big_int_of_int (pack s))
      else C.VInt (Big_int_Z.big_int_of_int (-1 - intern t s))
  | C.VInt z when Big_int_Z.is_int_big_int z ->
      let n = Big_int_Z.int_of_big_int z in
      if n >= 0 then (match unpack n with Some s -> C.VStr s | None -> v)
      else
        let i = -1 - n in
        if i < t.n then C.VStr t.names.(i) else v
  | v -> v
let size t = t.n
(* one row with [sg] at the columns [idx] (ascending) *)
let row t idx (vs : C.value list) =
  let rec go i idx vs =
    match idx, vs with
    | [], _ -> vs
    | j :: idx', v :: vs' -> if i = j then sg t v :: go (i + 1) idx' vs' else v :: go (i + 1) idx vs'
    | _ :: _, [] -> [] in
  go 0 idx vs
let cmp a b = match C.vals_cmp a b with C.Lt -> -1 | C.Eq -> 0 | C.Gt -> 1
(* the slots of relations [names] (each a strictly sorted list of rows),
   [sg] at the symbol columns [cs], each slot sorted again *)
let slots t (cs : (string * int) list) (names : string list) : C.value list list list -> C.value list list list =
  let per = List.map (fun r -> List.sort_uniq compare (List.filter_map (fun (r', i) -> if r' = r then Some i else None) cs)) names in
  if List.for_all (fun l -> l = []) per then Fun.id
  else fun rows -> List.map2 (fun idx rs -> if idx = [] then rs else List.sort cmp (List.map (row t idx) rs)) per rows
