(* Files and messages in the proved codec (theories/Codec.v).

   Every byte read from a file or a socket is decoded by the extracted
   [Oc_core.cd_decode] (proved: [Codec.cd_roundtrip], decoding the bytes of a
   tree gives the tree back; total on any input). The core's data (facts,
   programs, schemas, properties, events, column types) go through the
   extracted [*_to_cd] / [*_of_cd], each proved to round-trip. This module
   only builds and takes apart trees, which OCaml's types keep memory-safe,
   and reads with size limits. There is no Marshal here.

   The same source is compiled into the headless host's narrowed core
   (runtime/headless_core/dune copies it). *)

module C = Oc_core

exception Bad of string

let bad what = raise (Bad what)

(* ---------- bytes ---------- *)

let to_string (t : C.cdtree) : string = C.cd_bytes t

let of_string (s : string) : C.cdtree option = C.cd_decode (C.cd_string_reader s)

(* ---------- building trees ---------- *)

let z = Big_int_Z.big_int_of_int
let str s = C.CdStr s
let int n = C.CdInt (z n)
let big n = C.CdInt n
let node tag kids = C.CdNode (z tag, kids)
let list f l = node 0 (List.rev (List.rev_map f l))
let pair f g (a, b) = node 0 [ f a; g b ]
let opt f = function None -> node 0 [] | Some x -> node 1 [ f x ]
let bool b = int (if b then 1 else 0)

(* ---------- taking them apart: [Bad] on any other shape ---------- *)

let is_tag n t = Big_int_Z.eq_big_int t (z n)
let get_str = function C.CdStr s -> s | _ -> bad "expected a string"
let get_big = function C.CdInt n -> n | _ -> bad "expected an integer"

let get_int = function
  | C.CdInt n when Big_int_Z.is_int_big_int n -> Big_int_Z.int_of_big_int n
  | _ -> bad "expected a small integer"

let get_node n = function
  | C.CdNode (t, kids) when is_tag n t -> kids
  | _ -> bad (Printf.sprintf "expected node %d" n)

let get_list f t = List.rev (List.rev_map f (get_node 0 t))
let get_pair f g t = match get_node 0 t with [ a; b ] -> (f a, g b) | _ -> bad "expected a pair"

let get_opt f = function
  | C.CdNode (t, []) when is_tag 0 t -> None
  | C.CdNode (t, [ x ]) when is_tag 1 t -> Some (f x)
  | _ -> bad "expected an option"

let get_bool t = match get_int t with 0 -> false | 1 -> true | _ -> bad "expected a boolean"

(* A proved decoder of the core's data ([db_of_cd], [prog_of_cd], ...). *)
let proved what f t = match f t with Some x -> x | None -> bad ("expected " ^ what)

(* ---------- files ---------- *)

(* The whole file, refused when it is larger than [limit] bytes. *)
let read_file ~limit path =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
      let n = in_channel_length ic in
      if n < 0 || n > limit then bad (Printf.sprintf "%s is larger than %d bytes" path limit);
      really_input_string ic n)

(* Writes [contents] to [path] through a unique temporary file and a rename,
   so a reader never sees half a file and concurrent writers never collide. *)
let write_file ?(perm = 0o644) path contents =
  let dir = Filename.dirname path in
  let tmp, oc = Filename.open_temp_file ~temp_dir:dir ~perms:perm ~mode:[ Open_binary ] ".ol-cd-" ".tmp" in
  try
    output_string oc contents;
    close_out oc;
    Sys.rename tmp path
  with e ->
    close_out_noerr oc;
    (try Sys.remove tmp with Sys_error _ -> ());
    raise e

(* A file holding a header line [magic] and one tree (writes magic and payload
   separately to avoid copying multi-MB payloads). *)
let save ?(perm = 0o644) ~magic path t =
  let payload = to_string t in
  let dir = Filename.dirname path in
  let tmp, oc = Filename.open_temp_file ~temp_dir:dir ~perms:perm ~mode:[ Open_binary ] ".ol-cd-" ".tmp" in
  try
    output_string oc magic;
    output_string oc payload;
    close_out oc;
    Sys.rename tmp path
  with e ->
    close_out_noerr oc;
    (try Sys.remove tmp with Sys_error _ -> ());
    raise e

let parse ~magic ~what (s : string) : C.cdtree =
  let n = String.length magic in
  if String.length s < n || String.sub s 0 n <> magic then bad (what ^ ": not this format or version");
  match of_string (String.sub s n (String.length s - n)) with
  | Some t -> t
  | None -> bad (what ^ ": corrupt")

let load ~magic ~what ~limit path = parse ~magic ~what (read_file ~limit path)

(* ---------- records: one tree after another ---------- *)

(* A record is its length in decimal, a newline, then the tree's bytes. The
   length line is at most 20 bytes, so a reader never reads an unbounded line. *)
let output_record oc t =
  let s = to_string t in
  output_string oc (string_of_int (String.length s));
  output_char oc '\n';
  output_string oc s

(* The next record, [None] at the end of the input or at a record cut short
   (a writer that stopped in the middle of one). [limit] bounds a record. *)
let input_record ~limit ic : C.cdtree option =
  if limit < 0 then bad "negative record limit";
  let rec line acc k =
    if k > 20 then bad "record length too long"
    else
      match input_char ic with
      | '\n' -> if k = 0 then bad "empty record length" else Some acc
      | c when c >= '0' && c <= '9' ->
          let d = Char.code c - 48 in
          if acc > (limit - d) / 10 then bad "record too large";
          line ((acc * 10) + d) (k + 1)
      | _ -> bad "bad record length"
  in
  match line 0 0 with
  | exception End_of_file -> None
  | None -> None
  | Some n ->
      if n > limit then bad "record too large";
      (match really_input_string ic n with
       | s -> (match of_string s with Some t -> Some t | None -> bad "corrupt record")
       | exception End_of_file -> None)
