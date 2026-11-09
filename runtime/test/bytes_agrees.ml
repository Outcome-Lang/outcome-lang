(* The byte-string built-ins (slice, slice_chars, byte, from_byte, find,
   split, repeat) run as OCaml string operations (extraction/Extract.v); this
   checks each against its list-based definition in Expr.v (slice_l,
   cslice_l, byte_l, of_byte_l, find_l, split_l, repeat_l) on random strings
   heavy in what matters: repeated separators and near-matches, multi-byte
   UTF-8 characters, stray continuation bytes and truncated sequences, and
   positions and counts around the ends, negative and far out of range. *)

open Oc_core

let z = Zint.z_of_int
let chars s = List.init (String.length s) (String.get s)
let str l = String.of_seq (List.to_seq l)

let pieces =
  [| "a"; "b"; "ab"; ","; ",,"; ";"; "\x1b"; "["; "\xc3\xa9"; "\xe2\x94\x80"; "\xf0\x9f\x98\x80"; "\x80"; "\xbf";
     "\xc3"; "\xe2\x94"; "\xff"; "" |]

let random_string () =
  String.concat "" (List.init (Random.int 9) (fun _ -> pieces.(Random.int (Array.length pieces))))

(* positions and counts: small ones around the string, and huge ones that
   are not OCaml ints at all *)
let big = Big_int_Z.power_int_positive_int 10 30

let random_int () =
  match Random.int 12 with
  | 0 -> big
  | 1 -> Big_int_Z.minus_big_int big
  | 2 -> z max_int
  | 3 -> z min_int
  | _ -> z (Random.int 30 - 8)

let fail fmt = Printf.ksprintf (fun m -> print_endline m; exit 1) fmt
let zs = Big_int_Z.string_of_big_int

let () =
  Random.init 31;
  let n = 200_000 in
  for _ = 1 to n do
    let s = random_string () and sub = random_string () in
    let expected = List.fold_right (fun c tail -> VCons (VStr (String.make 1 c), tail)) (chars s) VNil in
    if chars_val (chars s) <> expected then fail "chars %S: byte order or values differ" s;
    let strings = List.map (String.make 1) (chars s) in
    assert (strs_val strings = expected && strs_of expected = Some strings);
    let i = random_int () and k = random_int () in
    let a = str_slice s i k and b = str (slice_l (chars s) i k) in
    if a <> b then fail "slice %S %s %s: native %S, definition %S" s (zs i) (zs k) a b;
    let a = str_slice_chars s i k and b = str (cslice_l (chars s) (z (-1)) i k) in
    if a <> b then fail "slice_chars %S %s %s: native %S, definition %S" s (zs i) (zs k) a b;
    let a = str_byte s i and b = byte_l (chars s) i in
    if not (Big_int_Z.eq_big_int a b) then fail "byte %S %s: native %s, definition %s" s (zs i) (zs a) (zs b);
    let a = str_find s sub i and b = find_l (chars s) (chars sub) i (z 0) in
    if not (Big_int_Z.eq_big_int a b) then fail "find %S %S %s: native %s, definition %s" s sub (zs i) (zs a) (zs b);
    (* separators drawn from the string itself as well, so they occur *)
    let sep =
      if Random.bool () || s = "" then sub
      else let p = Random.int (String.length s) in String.sub s p (1 + Random.int (min 3 (String.length s - p)))
    in
    let a = str_splits s sep and b = List.map str (split_l (chars sep) (chars s)) in
    if a <> b then fail "split %S %S: native [%s], definition [%s]" s sep (String.concat "|" a) (String.concat "|" b);
    let k = z (Random.int 9 - 3) in
    let a = str_repeat s k and b = str (repeat_l (max 0 (Big_int_Z.int_of_big_int k)) (chars s)) in
    if a <> b then fail "repeat %S %s: native %S, definition %S" s (zs k) a b
  done;
  let long = String.init 200_000 (fun i -> Char.chr (i mod 256)) in
  let rec check_chars i = function
    | VNil -> assert (i = String.length long)
    | VCons (VStr c, rest) -> assert (c = String.make 1 long.[i]); check_chars (i + 1) rest
    | _ -> fail "chars: not a byte-string list" in
  check_chars 0 (chars_val (chars long));
  let strings = List.map (String.make 1) (chars long) in
  check_chars 0 (strs_val strings);
  assert (Option.map (String.concat "") (strs_of (strs_val strings)) = Some long);
  assert (strs_of (VCons (VUnit, VNil)) = None);
  assert (strs_of (VCons (VStr "ok", VUnit)) = None);
  (* repeat: huge counts of the empty string, and nothing for counts <= 0 *)
  if str_repeat "" big <> "" || str_repeat "ab" (Big_int_Z.minus_big_int big) <> "" then fail "repeat: huge counts";
  for v = -300 to 300 do
    if str_of_byte (z v) <> str (of_byte_l (z v)) then fail "from_byte %d differs" v
  done;
  List.iter
    (fun v -> if str_of_byte v <> str (of_byte_l v) then fail "from_byte %s differs" (zs v))
    [ big; Big_int_Z.minus_big_int big; z max_int; z min_int ];
  Printf.printf
    "bytes: slice, slice_chars, byte, find, split and repeat agree with their definitions on %d strings; from_byte on -300..300 and huge numbers\n"
    n
