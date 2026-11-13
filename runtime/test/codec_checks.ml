(* The proved codec (theories/Codec.v), as extracted.

   1. Its two realized string accessors (Extract.v: OCaml's String.get and
      String.sub for [cd_str_at] and [cd_str_sub]) against the definitions
      they replace ([cd_str_at_ref], [cd_str_sub_ref]; proved equal to the
      Rocq functions by [cd_str_at_ref_eq], [cd_str_sub_ref_eq]).
   2. Trees: decoding the bytes gives the tree back (Codec.cd_roundtrip),
      through the extracted code and the realizations.
   3. Any input: random bytes, damaged encodings and impossible counts are
      decoded without an exception, and what is accepted is exactly the
      encoding of what comes back (the format is canonical).
   4. The core's data: programs, properties, schemas, facts and events
      round-trip through their proved conversions. *)

open Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("codec: " ^ m); exit 1) fmt
let z = Big_int_Z.big_int_of_int

let () = Random.init 20261113

let rnd_bytes n = String.init n (fun _ -> Char.chr (Random.int 256))

let rnd_z () =
  match Random.int 5 with
  | 0 -> z 0
  | 1 -> z (Random.int 1000)
  | 2 -> z (- Random.int 1000 - 1)
  | 3 -> Big_int_Z.power_int_positive_int 10 (Random.int 40)
  | _ -> Big_int_Z.minus_big_int (Big_int_Z.power_int_positive_int 7 (Random.int 60))

let rec rnd_tree d =
  match if d = 0 then Random.int 2 else Random.int 3 with
  | 0 -> CdStr (rnd_bytes (Random.int 16))
  | 1 -> CdInt (rnd_z ())
  | _ -> CdNode (rnd_z (), List.init (Random.int 5) (fun _ -> rnd_tree (d - 1)))

let decode s = cd_decode (cd_string_reader s)

(* 1. the realized accessors *)
let () =
  for _ = 1 to 200_000 do
    let s = rnd_bytes (Random.int 24) in
    let i = Random.int (String.length s + 4) and n = Random.int (String.length s + 4) in
    (* the realizations are inlined into the string reader, where the decoder calls them *)
    let r = cd_string_reader s in
    if r.cd_len <> String.length s then fail "the reader's length of %S" s;
    if r.cd_get i <> cd_str_at_ref i s then fail "cd_str_at %d differs from its definition on %S" i s;
    let sub = if i + n <= String.length s then Some (cd_str_sub_ref i n s) else None in
    if r.cd_sub i n <> sub then fail "cd_str_sub %d %d differs from its definition on %S" i n s
  done;
  print_endline "codec: the realized accessors agree with their definitions on 200000 strings and positions"

(* 2. trees round-trip *)
let () =
  for _ = 1 to 20_000 do
    let t = rnd_tree 4 in
    match decode (cd_bytes t) with
    | Some t' when t' = t -> ()
    | _ -> fail "a tree did not come back: %S" (cd_bytes t)
  done;
  print_endline "codec: 20000 random trees decode to themselves"

(* 3. any input *)
let accept what s =
  match decode s with
  | None -> ()
  | Some t -> if cd_bytes t <> s then fail "%s: accepted %S, which is not the encoding of what came back" what s

let () =
  let alphabet = "sin0123456789:;-" in
  for _ = 1 to 300_000 do
    let s = String.init (Random.int 30) (fun _ ->
      if Random.int 4 = 0 then Char.chr (Random.int 256) else alphabet.[Random.int (String.length alphabet)]) in
    accept "random input" s
  done;
  for _ = 1 to 50_000 do
    let s = cd_bytes (rnd_tree 3) in
    let cut = String.sub s 0 (Random.int (String.length s + 1)) in
    accept "a cut encoding" cut;
    let b = Bytes.of_string s in
    let k = Random.int (Bytes.length b) in
    Bytes.set b k (Char.chr (Random.int 256));
    accept "a changed encoding" (Bytes.to_string b);
    accept "an encoding with more after it" (s ^ "x")
  done;
  List.iter (fun s -> if decode s <> None then fail "%S was accepted" s)
    [ "n0:99999999999999999999999:"; "s99999999999999:"; "n0:4611686018427387904:"; "s-1:"; "i-0;";
      "i007;"; "n00:0:"; "s1:"; "n0:1:"; String.make 100_000 'n' ];
  print_endline "codec: random, cut and changed input, and impossible counts, decode without an exception; what is accepted is canonical"

(* 4. the core's data *)
let src =
  {|input request(rid: int, method: str, path: str)
input note(rid: int, who: str, text: str, tags: list<str>)
state entry(id: int, who: str, text: str, tags: list<str>)
state seen(who: str, n: int)
view count(who: str, n: int)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
answers request(rid) by response(rid).
next entry(rid, w, t, g) :- note(rid, w, t, g), rid >= 0.
next entry(id, w, t, g) :- entry(id, w, t, g).
count(w, n) :- entry(id, w, _, _), n = id - id + 1.
next seen(w, n) :- count(w, n).
response(rid, 200, "text/plain", "ok " ++ show(1 + 2)) :- request(rid, "GET", p), p != "/x".
response(rid, 404, "text/plain", "no") :- request(rid, "GET", "/x").
response(rid, 405, "text/plain", "method") :- request(rid, m, _), m != "GET".
always entry(id, w, t, g) => id >= 0 || w == "".
|}

let () =
  let p = Elab.compile ~file:"codec.ol" src in
  let back what to_cd of_cd x = match of_cd (to_cd x) with Some y when y = x -> () | _ -> fail "%s did not come back" what in
  back "the program" prog_to_cd prog_of_cd p.Elab.prog;
  back "the program, through bytes" (fun x -> cd_bytes (prog_to_cd x)) (fun s -> Option.bind (decode s) prog_of_cd) p.Elab.prog;
  back "the properties" props_to_cd props_of_cd p.Elab.props;
  back "the schema" schema_to_cd schema_of_cd
    { msgs = p.Elab.msgs_in; exts = p.Elab.exts; contract = p.Elab.contracts; jsons = p.Elab.jsons };
  let rec rnd_value d =
    match if d = 0 then Random.int 4 else Random.int 9 with
    | 0 -> VUnit | 1 -> VBool (Random.bool ()) | 2 -> VInt (rnd_z ()) | 3 -> VStr (rnd_bytes (Random.int 8))
    | 4 -> VPair (rnd_value (d - 1), rnd_value (d - 1)) | 5 -> VInl (rnd_value (d - 1))
    | 6 -> VInr (rnd_value (d - 1)) | 7 -> VNil | _ -> VCons (rnd_value (d - 1), rnd_value (d - 1))
  in
  for _ = 1 to 2_000 do
    let db = List.init (Random.int 20) (fun _ -> (rnd_bytes 3, List.init (Random.int 4) (fun _ -> rnd_value 3))) in
    back "facts" (fun x -> cd_bytes (db_to_cd x)) (fun s -> Option.bind (decode s) db_of_cd) db
  done;
  let long = List.init 100_000 (fun i -> ("row", [ VInt (z i); VStr (string_of_int i) ])) in
  back "100000 facts" (fun x -> cd_bytes (db_to_cd x)) (fun s -> Option.bind (decode s) db_of_cd) long;
  List.iter (back "an event" event_to_cd event_of_cd)
    [ EvHttp (z 1, z 2, "GET", "/a?b=c", "text/plain", "body", [ ("h", "v"); ("x", "") ], "rnd");
      EvBoot (z 3, z 4); EvClock (z 5, z 6); EvWsOpen (z 7, z 8, z 9); EvWsMsg (z 1, z 2, z 3, "hi");
      EvWsClose (z 4, z 5, z 6); EvExtern (z 7, z 8, "ext") ];
  print_endline "codec: a program, its properties and schema, random facts, 100000 facts and every kind of event come back"
