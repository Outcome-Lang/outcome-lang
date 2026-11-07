(* The extracted Wasm codec (theories/WasmCodec.v) on random facts, and the
   wasmtime bindings (runtime/wasmrt):

   1. codec round trips: random relations of flat column types (ints at and
      past GIR's range edges, unusual strings, bools, units), encoded at a
      random base into a byte buffer full of junk, decoded back: the facts
      come back exactly when the encoder accepts them; the encoder accepts
      exactly the rows Gir.row_enc accepts; images are multiples of 8 bytes;
      ints sit at 8-aligned addresses (checked through row_layout);
   2. with wasmtime (the ol-dev:wasmrt image): every module this test emits
      passes `wasm-tools validate`; facts written into an instance's memory
      through Wasmio read back the same, also after the module rewrote a
      count; a trap (unreachable, integer division by zero, a load outside
      memory) is a bail (None), and the instance keeps working after it.
   Without wasmtime part 2 is skipped (and says so). *)

open Oc_core

let rounds = match Sys.getenv_opt "WASM_CODEC_ROUNDS" with Some n -> int_of_string n | None -> 20000

let z = Big_int_Z.big_int_of_int
let zs = Big_int_Z.big_int_of_string
let edge_ints =
  [ zs "4611686018427387903"; zs "-4611686018427387904"; (* GIR's range ends *)
    zs "4611686018427387904"; zs "-4611686018427387905"; (* just outside *)
    zs "9223372036854775807"; zs "-9223372036854775808"; zs "18446744073709551616"; z 0; z 1; z (-1); z 255; z 256 ]

let rand_int () = if Random.int 4 = 0 then List.nth edge_ints (Random.int (List.length edge_ints)) else z (Random.int 2_000_001 - 1_000_000)
let alphabet = "ab\000\255Z<&\xc3\xa9 \n"
let rand_str () = String.init (if Random.int 10 = 0 then Random.int 300 else Random.int 6) (fun _ -> alphabet.[Random.int (String.length alphabet)])
let flat_tys = [| TInt; TBool; TStr; TUnit |]
let rand_ty () = if Random.int 30 = 0 then TProd (TInt, TInt) else flat_tys.(Random.int 4)

let rec rand_val t =
  if Random.int 200 = 0 then VStr "wrong type"
  else
    match t with
    | TInt -> VInt (rand_int ())
    | TBool -> VBool (Random.bool ())
    | TStr -> VStr (rand_str ())
    | TUnit -> VUnit
    | TProd (a, b) -> VPair (rand_val a, rand_val b)
    | _ -> VUnit

let rand_rel () =
  let ts = List.init (Random.int 5) (fun _ -> rand_ty ()) in
  let rows = List.init (Random.int 6) (fun _ -> List.map rand_val ts) in
  (ts, rows)

let flat t = match t with TInt | TBool | TStr | TUnit -> true | _ -> false

(* a memory of [n] junk bytes, with [img] at [base] *)
let memory n base img =
  let b = Bytes.init n (fun _ -> Char.chr (Random.int 256)) in
  Bytes.blit_string img 0 b base (String.length img);
  b

let get_of b a = if a >= 0 && a < Bytes.length b then Some (Bytes.get b a) else None

let fail fmt = Printf.ksprintf failwith fmt

let codec_round_trips () =
  let accepted = ref 0 and refused = ref 0 in
  for _ = 1 to rounds do
    let nrel = 1 + Random.int 3 in
    let rels = List.init nrel (fun _ -> rand_rel ()) in
    let schemas = List.map fst rels and facts = List.map snd rels in
    let base = 8 * Random.int 64 + (if Random.int 10 = 0 then Random.int 8 else 0) in
    let gir_ok =
      List.for_all (fun (ts, rows) -> List.for_all flat ts && List.for_all (fun r -> row_enc ts r <> None) rows) rels
    in
    (* one relation alone *)
    let ts, rows = List.hd rels in
    (match encode_facts_s ts rows base with
     | Some (img, (p, n)) ->
         if p <> base || n <> List.length rows then fail "encode_facts: header";
         if String.length img mod 8 <> 0 then fail "encode_facts: image not a multiple of 8";
         let mem = memory (base + String.length img + 64) base img in
         if decode_facts (get_of mem) ts p n <> Some rows then fail "decode_facts (encode_facts x) <> x";
         (* every int column 8-aligned (base 8-aligned), from row_layout *)
         let offs, size = row_layout ts in
         if base mod 8 = 0 then
           List.iteri
             (fun k t ->
               if t = TInt then
                 for r = 0 to n - 1 do
                   if (base + (r * Big_int_Z.int_of_big_int size) + Big_int_Z.int_of_big_int (List.nth offs k)) mod 8 <> 0 then fail "unaligned int"
                 done)
             ts
     | None ->
         if List.for_all flat ts && List.for_all (fun r -> row_enc ts r <> None) rows then
           fail "encode_facts refused rows row_enc accepts");
    (match encode_rels_s schemas facts base with
     | Some img ->
         incr accepted;
         if not gir_ok then fail "encode_rels accepted rows row_enc refuses";
         let mem = memory (base + String.length img + 64) base img in
         if decode_rels (get_of mem) schemas base <> Some facts then fail "decode_rels (encode_rels x) <> x";
         (* the decoder reads nothing outside the image *)
         let only = Bytes.of_string img in
         let get a = if a >= base && a < base + Bytes.length only then Some (Bytes.get only (a - base)) else None in
         if decode_rels get schemas base <> Some facts then fail "decode_rels read outside the image"
     | None ->
         incr refused;
         if gir_ok then fail "encode_rels refused rows row_enc accepts")
  done;
  Printf.printf "wasm codec: %d round trips agree (%d refused, all outside GIR's rows)\n%!" !accepted !refused

(* ---------- with wasmtime ---------- *)

let wasm_tools = "wasm-tools"

let have_wasm_tools () = Sys.command (wasm_tools ^ " --version > /dev/null 2>&1") = 0

let tmp = Filename.get_temp_dir_name ()

(* assembles and validates a WAT module; its bytes *)
let assemble name wat =
  let w = Filename.concat tmp (name ^ ".wat") and b = Filename.concat tmp (name ^ ".wasm") in
  let oc = open_out_bin w in
  output_string oc wat;
  close_out oc;
  if Sys.command (Printf.sprintf "%s parse %s -o %s" wasm_tools (Filename.quote w) (Filename.quote b)) <> 0 then fail "parse %s" name;
  if Sys.command (Printf.sprintf "%s validate --features mvp,bulk-memory,sign-extension %s" wasm_tools (Filename.quote b)) <> 0 then
    fail "wasm-tools validate %s" name;
  let ic = open_in_bin b in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let ok = function Ok x -> x | Error e -> failwith e

let trap_module =
  {|(module
  (memory (export "memory") 1)
  (func (export "boom") (result i32) unreachable)
  (func (export "div") (param i64 i64) (result i64) (i64.div_s (local.get 0) (local.get 1)))
  (func (export "peek") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "add") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1)))
  (func (export "big") (result i64) (i64.const 9223372036854775807))
  ;; a relation's count: the i32 at hdr+4, set to n
  (func (export "set_count") (param $hdr i32) (param $n i32) (i32.store offset=4 (local.get $hdr) (local.get $n))))|}

let traps () =
  let m = ok (Wasmrt.compile (assemble "wasm_codec_traps" trap_module)) in
  let i = ok (Wasmrt.instantiate m) in
  let f name sg = ok (Wasmrt.func i name sg) in
  let expect what got want = if got <> want then fail "%s: unexpected result" what in
  expect "boom" (Wasmrt.call (f "boom" ":i") [||]) None;
  expect "add after trap" (Wasmrt.call (f "add" "ii:i") [| 2; 40 |]) (Some 42);
  expect "div by zero" (Wasmrt.call (f "div" "II:I") [| 7; 0 |]) None;
  (* -2^62 / -1 = 2^62, an i64 past OCaml's int: None *)
  expect "div past int" (Wasmrt.call (f "div" "II:I") [| min_int; -1 |]) None;
  expect "div" (Wasmrt.call (f "div" "II:I") [| -7; 2 |]) (Some (-3));
  expect "peek outside" (Wasmrt.call (f "peek" "i:i") [| 65536 |]) None;
  expect "peek inside" (Wasmrt.call (f "peek" "i:i") [| 0 |]) (Some 0);
  expect "i64 past OCaml's int" (Wasmrt.call (f "big" ":I") [||]) None;
  expect "i32 wraps" (Wasmrt.call (f "add" "ii:i") [| 0x7fffffff; 1 |]) (Some (-0x80000000));
  (match Wasmrt.func i "add" "i:i" with Ok _ -> fail "a wrong signature was accepted" | Error _ -> ());
  (match Wasmrt.func i "nosuch" ":i" with Ok _ -> fail "a missing export was found" | Error _ -> ());
  if Wasmrt.write i 65530 "0123456789" then fail "a write past memory succeeded";
  if Wasmrt.read i 65530 10 <> None then fail "a read past memory succeeded";
  if Wasmrt.get_byte i 65536 <> -1 then fail "get_byte past memory";
  print_endline "wasmrt: traps are bails (unreachable, division by zero, out-of-bounds load), the instance works after them";
  (* facts through the instance's memory *)
  let n = ref 0 in
  for _ = 1 to max 1 (rounds / 10) do
    let rels = List.init (1 + Random.int 3) (fun _ -> rand_rel ()) in
    let schemas = List.map fst rels and facts = List.map snd rels in
    let base = 8 * Random.int 512 in
    match Wasmio.write_rels i schemas facts base with
    | Some _ ->
        incr n;
        if Wasmio.read_rels i schemas base <> Some facts then fail "Wasmio.read_rels (write_rels x) <> x";
        (* the module drops all but the first row of relation 0 *)
        (match facts with
         | (_ :: _) as r0 :: rest ->
             ignore (Wasmrt.call (f "set_count" "ii:") [| base; 1 |]);
             if Wasmio.read_rels i schemas base <> Some ([ List.hd r0 ] :: rest) then fail "count rewritten by the module"
         | _ -> ())
    | None -> ()
  done;
  Printf.printf "wasmio: %d relation lists through an instance's memory read back exactly\n%!" !n;
  (* the cache: a second compile of the same bytes loads the artifact *)
  let dir = Filename.concat tmp (Printf.sprintf "wasm_codec_cache_%d" (Unix.getpid ())) in
  let bytes = assemble "wasm_codec_cache" trap_module in
  let m1 = ok (Wasmrt.compile ~cache_dir:dir bytes) in
  let files = Sys.readdir dir in
  if Array.length files <> 1 then fail "cache: %d files" (Array.length files);
  let m2 = ok (Wasmrt.compile ~cache_dir:dir bytes) in
  List.iter
    (fun m ->
      let i = ok (Wasmrt.instantiate m) in
      if Wasmrt.call (ok (Wasmrt.func i "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "cached module")
    [ m1; m2 ];
  (* a corrupt artifact is compiled again *)
  let art = Filename.concat dir files.(0) in
  let oc = open_out_bin art in
  output_string oc "not an artifact";
  close_out oc;
  let m3 = ok (Wasmrt.compile ~cache_dir:dir bytes) in
  let i3 = ok (Wasmrt.instantiate m3) in
  if Wasmrt.call (ok (Wasmrt.func i3 "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "recompiled module";
  print_endline "wasmrt: the module cache reuses artifacts and recompiles a corrupt one"

let () =
  Random.init 7;
  codec_round_trips ();
  if not Wasmrt.available then print_endline "wasmrt: built without wasmtime, instance checks skipped"
  else if not (have_wasm_tools ()) then print_endline "wasmrt: wasm-tools not found, instance checks skipped"
  else traps ()
