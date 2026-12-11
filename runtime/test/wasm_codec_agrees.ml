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

(* rows that take no bytes (only unit columns) come at most one at a time *)
let count_ok ts rows = List.exists (fun t -> t <> TUnit) ts || List.length rows <= 1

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
      List.for_all (fun (ts, rows) -> List.for_all flat ts && count_ok ts rows && List.for_all (fun r -> row_enc ts r <> None) rows) rels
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
         if List.for_all flat ts && count_ok ts rows && List.for_all (fun r -> row_enc ts r <> None) rows then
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
  (* a junk count for rows of no bytes is refused at once, not decoded *)
  let hdr = Bytes.make 16 (Char.chr 0) in
  Bytes.set_int32_le hdr 0 16l;
  Bytes.set_int32_le hdr 4 (-1l);
  let getb a = if a >= 0 && a < 16 then Char.code (Bytes.get hdr a) else 256 in
  let getw a = if a >= 0 && a + 4 <= 16 then Int32.to_int (Bytes.get_int32_le hdr a) land 0xffffffff else 1 lsl 32 in
  let gets _ _ = None in
  List.iter
    (fun ts ->
      if decode_rels (get_of hdr) [ ts ] 0 <> None || decode_rels_n getb getw gets [ ts ] 0 <> None then
        fail "a junk count of empty rows was decoded")
    [ []; [ TUnit ]; [ TUnit; TUnit ] ];
  if encode_rels_s [ [] ] [ [ []; [] ] ] 0 <> None || encode_rels_n [ [] ] [ [ []; [] ] ] 0 <> None then
    fail "two empty rows were encoded";
  Printf.printf "wasm codec: %d round trips agree (%d refused, all outside GIR's rows); junk counts of empty rows refused\n%!" !accepted !refused

(* ---------- with wasmtime ---------- *)

let wasm_tools = "wasm-tools"

let have_wasm_tools () =
  Sys.command (wasm_tools ^ " --version > " ^ (if Sys.win32 then "nul" else "/dev/null") ^ " 2>&1") = 0

let tmp = Filename.get_temp_dir_name ()

(* assembles and validates a WAT module; its bytes *)
let assemble name wat =
  let w = Filename.concat tmp (name ^ ".wat") and b = Filename.concat tmp (name ^ ".wasm") in
  let oc = open_out_bin w in
  output_string oc wat;
  close_out oc;
  if Sys.command (Printf.sprintf "%s parse %s -o %s" wasm_tools (Filename.quote w) (Filename.quote b)) <> 0 then fail "parse %s" name;
  if Sys.command (Printf.sprintf "%s validate --features mvp,mutable-global,bulk-memory,sign-extension %s" wasm_tools (Filename.quote b)) <> 0 then
    fail "wasm-tools validate %s" name;
  let ic = open_in_bin b in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let ok = function Ok x -> x | Error e -> failwith e

let trap_module =
  {|(module
  (memory (export "memory") 1)
  (global (export "g") (mut i32) (i32.const 5))
  (global (export "k") i32 (i32.const 7))
  ;; x + g, trapping on x = 0 (the fast path's call1_i32)
  (func (export "addg") (param i32) (result i32)
    (if (i32.eqz (local.get 0)) (then unreachable))
    (i32.add (local.get 0) (global.get 0)))
  (func (export "boom") (result i32) unreachable)
  (func (export "div") (param i64 i64) (result i64) (i64.div_s (local.get 0) (local.get 1)))
  (func (export "peek") (param i32) (result i32) (i32.load (local.get 0)))
  (func (export "add") (param i32 i32) (result i32) (i32.add (local.get 0) (local.get 1)))
  (func (export "big") (result i64) (i64.const 9223372036854775807))
  ;; a relation's count: the i32 at hdr+4, set to n
  (func (export "set_count") (param $hdr i32) (param $n i32) (i32.store offset=4 (local.get $hdr) (local.get $n)))
  ;; runs forever
  (func (export "spin") (result i32) (loop $l (br $l)) (i32.const 0))
  ;; grows memory by n pages at a time until it cannot; the pages it reached
  (func (export "grow") (param $n i32) (result i32)
    (block $done (loop $l (br_if $done (i32.eq (memory.grow (local.get $n)) (i32.const -1))) (br $l)))
    (memory.size)))|}

(* a runaway call is a bail after its time limit; growth stops at the
   memory limit *)
let limits () =
  let m = ok (Wasmrt.compile (assemble "wasm_codec_limits" trap_module)) in
  let i = ok (Wasmrt.instantiate ~timeout_ms:200 ~max_memory:(16 lsl 20) m) in
  let t0 = Unix.gettimeofday () in
  if Wasmrt.call (ok (Wasmrt.func i "spin" ":i")) [||] <> None then fail "spin returned";
  let dt = Unix.gettimeofday () -. t0 in
  if dt < 0.15 || dt > 3.0 then fail "spin stopped after %.3f s, not about 0.2" dt;
  if Wasmrt.call (ok (Wasmrt.func i "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "instance after a timeout";
  (match Wasmrt.call (ok (Wasmrt.func i "grow" "i:i")) [| 16 |] with
   | Some pages -> if pages * 65536 > 16 lsl 20 || pages * 65536 < (16 lsl 20) - (16 * 65536) then fail "grew to %d pages" pages
   | None -> fail "grow trapped");
  Wasmrt.set_timeout i 0;
  if Wasmrt.call (ok (Wasmrt.func i "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "instance without a limit";
  Printf.printf "wasmrt: a runaway call is a bail after %.2f s (limit 0.2 s); memory stops growing at the 16 MiB limit\n%!" dt

(* Compare the full integer-row image, including an unaligned base and a
   partially fitting final row. Exercise both ends of the integer range. *)
let packed_ints_agree () =
  List.iter (fun width ->
    let schemas = [List.init width (fun _ -> TInt)] in
    let facts = [List.init 7 (fun r -> List.init width (fun k ->
      VInt (z (match (r + k) mod 4 with 0 -> min_int | 1 -> max_int | _ -> r - k))))] in
    let c = Wasmio.prepare schemas and base = 3 in
    let image = Option.get (encode_rels_s schemas facts base) in
    let len = String.length image in
    let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (base + len) in
    Bigarray.Array1.fill v '\255';
    assert (Wasmio.write_view c v base facts = len);
    assert (String.init len (fun i -> v.{base + i}) = image);
    assert (Wasmio.decode c v base = Some facts);
    let short = Bigarray.Array1.sub v 0 (base + len - 1) in
    assert (Wasmio.decode c short base = None);
    assert (Wasmio.write_view c short base facts = -2);
    assert (Wasmio.write_view c v base [[[]]] = -1);
    (* Drop the sign of the first min_int, making it too large for the host. *)
    v.{base + 8 + 7} <- '\127';
    assert (Wasmio.decode c v base = None);
    for j = 4 to 7 do v.{base + j} <- '\255' done;
    assert (Wasmio.decode c v base = None);
    (* An empty relation never dereferences its row pointer. *)
    for j = 0 to 3 do v.{base + j} <- '\255'; v.{base + 4 + j} <- '\000' done;
    assert (Wasmio.decode c v base = Some [[]])) [1; 3; 8; 17]

(* Vary every short-copy boundary and start offset. Check the header, the
   string area and its padding against the extracted encoder. *)
let short_strings_agree () =
  let schemas = [[TStr]] in
  let c = Wasmio.prepare schemas in
  let rows = List.init 35 (fun n ->
    [VStr (String.init n (fun j -> Char.chr ((61 * n + j) land 255)))]) in
  for base = 0 to 7 do
    let facts = [rows] in
    let image = Option.get (encode_rels_s schemas facts base) in
    let len = String.length image in
    let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (base + len + 1) in
    let check write =
      Bigarray.Array1.fill v '\255';
      assert (write ());
      assert (String.init len (fun i -> v.{base + i}) = image);
      assert ((base = 0 || v.{base - 1} = '\255') && v.{base + len} = '\255') in
    check (fun () -> Wasmio.write_view c v base facts = len);
    check (fun () -> Wasmio.write_image c v base len facts)
  done

(* the native realizations ([encode_rels_n], [decode_rels_n]) against the
   extracted definitions ([encode_rels_s], [decode_rels]) *)
let realizations_agree () =
  let n = ref 0 and nv = ref 0 in
  for _ = 1 to rounds do
    let rels = List.init (Random.int 4) (fun _ -> rand_rel ()) in
    let schemas = List.map fst rels and facts = List.map snd rels in
    let facts = if Random.int 20 = 0 then List.tl (facts @ [ [] ]) else facts in
    let base = 8 * Random.int 64 + (if Random.int 10 = 0 then Random.int 8 else 0) in
    let a = encode_rels_s schemas facts base and b = encode_rels_n schemas facts base in
    if a <> b then fail "encode_rels_n disagrees with encode_rels_s";
    (* decoding: the image, or junk, or the image with a byte changed, in a
       memory that may end early *)
    let img = match a with Some s -> s | None -> String.init (Random.int 64) (fun _ -> Char.chr (Random.int 256)) in
    let mem = memory (base + String.length img + 64) base img in
    if Random.int 3 = 0 && Bytes.length mem > 0 then Bytes.set mem (Random.int (Bytes.length mem)) (Char.chr (Random.int 256));
    let cut = if Random.int 4 = 0 then Random.int (Bytes.length mem + 1) else Bytes.length mem in
    let get x = if x >= 0 && x < cut then Some (Bytes.get mem x) else None in
    let small_counts = (* junk counts can be huge: only decode where every header count is small *)
      let rec ok k = k >= List.length schemas || (match get (base + 8 * k + 4), get (base + 8 * k + 5), get (base + 8 * k + 6), get (base + 8 * k + 7) with
        | Some c0, Some c1, Some c2, Some c3 -> Char.code c1 + Char.code c2 + Char.code c3 = 0 && Char.code c0 < 64 && ok (k + 1) | _ -> false) in
      ok 0 in
    let getb x = match get x with Some c -> Char.code c | None -> 256 + Random.int 3 in
    if small_counts then begin
      incr n;
      let gets a k = if a >= 0 && k >= 0 && a + k <= cut then Some (Bytes.sub_string mem a k) else None in
      let getw a = match get a, get (a + 1), get (a + 2), get (a + 3) with
        | Some c0, Some c1, Some c2, Some c3 -> Char.code c0 lor (Char.code c1 lsl 8) lor (Char.code c2 lsl 16) lor (Char.code c3 lsl 24)
        | _ -> (1 lsl 32) + Random.int 3 in
      if decode_rels get schemas base <> decode_rels_n getb getw gets schemas base then fail "decode_rels_n disagrees with decode_rels"
    end;
    (* the view realizations (Wasmio.prepare, image_size, write_image,
       decode: the carried step's path): the same image, written into a
       view full of junk, every byte of it (padding too) and nothing
       outside it; the same facts decoded from the same memory *)
    let c = Wasmio.prepare schemas in
    let sz = Wasmio.image_size c facts in
    (match a with Some img when sz <> String.length img -> fail "Wasmio.image_size <> the image's length" | _ -> ());
    let vlen = base + max sz 0 + Random.int 64 in
    let junk = String.init vlen (fun _ -> Char.chr (Random.int 256)) in
    let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout vlen in
    String.iteri (fun k ch -> v.{k} <- ch) junk;
    let wrote = sz >= 0 && Wasmio.write_image c v base sz facts in
    (match a with
     | Some img ->
         if not wrote then fail "Wasmio.write_image refused what encode_rels_s accepts";
         for k = 0 to vlen - 1 do
           let want = if k >= base && k < base + sz then img.[k - base] else junk.[k] in
           if v.{k} <> want then fail "Wasmio.write_image: byte %d differs" k
         done
     | None ->
         if wrote then fail "Wasmio.write_image accepted what encode_rels_s refuses";
         for k = 0 to vlen - 1 do
           if (k < base || k >= base + max sz 0) && v.{k} <> junk.[k] then fail "Wasmio.write_image wrote outside the image"
         done);
    (* the one-pass writer: the image when it fits, -2 when it does not
       (then nothing outside the view), -1 or -2 when the codec refuses *)
    let vlen' = base + (if Random.int 3 = 0 then Random.int (max 1 (max sz 0 + 1)) else max sz 0 + Random.int 64) in
    let v' = Bigarray.Array1.create Bigarray.char Bigarray.c_layout vlen' in
    for k = 0 to vlen' - 1 do v'.{k} <- Char.chr (Random.int 256) done;
    let r = Wasmio.write_view c v' base facts in
    (match a with
     | Some img when base + String.length img <= vlen' ->
         if r <> String.length img then fail "Wasmio.write_view: %d, not the image's %d bytes" r (String.length img);
         for k = 0 to String.length img - 1 do
           if v'.{base + k} <> img.[k] then fail "Wasmio.write_view: byte %d differs" k
         done
     | Some _ -> if r <> -2 then fail "Wasmio.write_view: %d for an image past the view" r
     | None -> if r <> -1 && r <> -2 then fail "Wasmio.write_view accepted what encode_rels_s refuses");
    (* a view that ends before the image does is refused *)
    (match a with
     | Some img when String.length img > 0 ->
         let short = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (base + sz - 1) in
         if Wasmio.write_image c short base sz facts then fail "Wasmio.write_image wrote past the view"
     | _ -> ());
    if small_counts || Random.int 4 = 0 then begin
      incr nv;
      let mv = Bigarray.Array1.create Bigarray.char Bigarray.c_layout cut in
      for k = 0 to cut - 1 do mv.{k} <- Bytes.get mem k done;
      let d = Wasmio.decode c mv base in
      (* with junk counts, decode_rels can take very long: compare only
         where every count is small, or where the view decoder decoded
         (then every row is in memory) *)
      if (small_counts || d <> None) && decode_rels get schemas base <> d then fail "Wasmio.decode disagrees with decode_rels"
    end
  done;
  Printf.printf "wasm codec: native encode agrees with the extracted definition on %d inputs, native decode on %d memories; through a view (Wasmio.write_image, write_view, decode) on %d inputs and %d memories\n%!" rounds !n rounds !nv

(* Wasmio.Structured (the codec the Wasm host uses) on relations with
   structured columns (lists, pairs, sums): when no such relation has
   facts it takes the flat writer, otherwise the structured encoder; either
   way image_size, write_image and write_view give Structured_codec's image
   byte for byte (and refuse what it refuses), padding included, nothing
   written outside the image. *)
let structured_agree () =
  let s_tys = [| TList TInt; TProd (TInt, TStr); TSum (TInt, TUnit); TList TStr |] in
  let rec sval t =
    if Random.int 300 = 0 then VStr "wrong type" else
    match t with
    | TList te -> List.fold_left (fun acc _ -> VCons (sval te, acc)) VNil (List.init (Random.int 4) Fun.id)
    | TSum (a, b) -> if Random.bool () then VInl (sval a) else VInr (sval b)
    | TProd (a, b) -> VPair (sval a, sval b)
    | t -> rand_val t in
  let n = ref 0 and fast = ref 0 in
  for _ = 1 to rounds / 4 do
    let rels = List.init (1 + Random.int 5) (fun _ ->
      let structured = Random.int 3 = 0 in
      let ts = List.init (Random.int 4 + (if structured then 0 else 1)) (fun _ -> rand_ty ()) in
      let ts = if structured then ts @ [ s_tys.(Random.int (Array.length s_tys)) ] else ts in
      let rows = if structured && Random.int 3 > 0 then [] else List.init (Random.int 4) (fun _ -> List.map sval ts) in
      (ts, rows)) in
    let schemas = List.map fst rels and facts = List.map snd rels in
    let c = Wasmio.Structured.prepare schemas in
    let base = 8 * Random.int 64 in
    let want = Wasmio.Structured.reference_encode schemas facts base in
    if Wasmio.Structured.has_structured c && not (Wasmio.Structured.rows_structured c facts) then incr fast;
    incr n;
    let sz = Wasmio.Structured.image_size c facts in
    (match want with
     | Some img -> if sz <> String.length img then fail "Structured.image_size: %d, not %d" sz (String.length img)
     | None -> if sz >= 0 && Wasmio.Structured.rows_structured c facts then fail "Structured.image_size accepted a refused image");
    let check what r vlen v junk =
      match want with
      | Some img when r ->
          for k = 0 to vlen - 1 do
            let w = if k >= base && k < base + String.length img then img.[k - base] else junk.[k] in
            if v.{k} <> w then fail "Structured.%s: byte %d differs" what k
          done
      | Some _ -> fail "Structured.%s refused an image the encoder makes" what
      | None -> if r then fail "Structured.%s accepted what the encoder refuses" what in
    let vlen = base + max sz 0 + Random.int 64 in
    let junk = String.init vlen (fun _ -> Char.chr (Random.int 256)) in
    let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout vlen in
    String.iteri (fun k ch -> v.{k} <- ch) junk;
    check "write_view" (Wasmio.Structured.write_view c v base facts >= 0) vlen v junk;
    String.iteri (fun k ch -> v.{k} <- ch) junk;
    check "write_image" (sz >= 0 && Wasmio.Structured.write_image c v base sz facts) vlen v junk
  done;
  Printf.printf "wasm codec: Wasmio.Structured agrees with the structured encoder on %d inputs (%d through the flat writer, structured relations empty)\n%!" !n !fast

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
  (* the carried step's fast path: call1_i32 (unsigned result, -1 for a
     trap or a function of another type), the globals, mem_reserve, and the
     view's lifetime (view_ok false once the memory grew) *)
  let g = ok (Wasmrt.global i "g") in
  (match Wasmrt.global i "k" with Ok _ -> fail "an immutable global was accepted" | Error _ -> ());
  (match Wasmrt.global i "addg" with Ok _ -> fail "a function was accepted as a global" | Error _ -> ());
  expect "global_get" (Wasmrt.global_get i g) 5;
  let addg = f "addg" "i:i" in
  expect "call1_i32" (Wasmrt.call1_i32 addg 10) 15;
  if not (Wasmrt.global_set i g (-1)) then fail "global_set";
  expect "global_get unsigned" (Wasmrt.global_get i g) 0xffffffff;
  expect "call1_i32 unsigned" (Wasmrt.call1_i32 addg 3) 2;
  expect "call1_i32 trap" (Wasmrt.call1_i32 addg 0) (-1);
  expect "call1_i32 after trap" (Wasmrt.call1_i32 addg 1) 0;
  expect "call1_i32 of another type" (Wasmrt.call1_i32 (f "add" "ii:i") 1) (-1);
  ignore (Wasmrt.global_set i g 5);
  expect "call1_i32 agrees with call" (Some (Wasmrt.call1_i32 addg 1234)) (Wasmrt.call addg [| 1234 |]);
  let v0 = Wasmrt.view i in
  if not (Wasmrt.view_ok i v0) then fail "a fresh view is not ok";
  ignore (Wasmrt.call1_i32 addg 1);
  if not (Wasmrt.view_ok i v0) then fail "a call that did not grow the memory invalidated the view";
  let sz = Wasmrt.mem_size i in
  if not (Wasmrt.mem_reserve i sz) then fail "mem_reserve within memory";
  if Wasmrt.mem_size i <> sz then fail "mem_reserve grew a memory that was large enough";
  if not (Wasmrt.mem_reserve i (sz + 1)) then fail "mem_reserve one byte past";
  if Wasmrt.mem_size i <> sz + 65536 then fail "mem_reserve grew by %d bytes, not a page" (Wasmrt.mem_size i - sz);
  if Wasmrt.view_ok i v0 then fail "a view taken before memory grew is still ok";
  if not (Wasmrt.view_ok i (Wasmrt.view i)) then fail "a view after growth is not ok";
  if Wasmrt.mem_reserve i (1 lsl 32) then fail "mem_reserve to 2^32";
  print_endline "wasmrt: call1_i32, globals, mem_reserve; a memory view stops being ok once the memory grew";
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
  let dir = Filename.temp_file "wasm_codec_cache_" "" in
  Sys.remove dir;
  Unix.mkdir dir 0o700;
  let bytes = assemble "wasm_codec_cache" trap_module in
  let m1 = ok (Wasmrt.compile ~cache_dir:dir bytes) in
  let files = Sys.readdir dir in
  if Array.length files <> 1 then fail "cache: %d files" (Array.length files);
  let m2 = ok (Wasmrt.compile ~cache_dir:dir bytes) in
  let portable = Filename.concat tmp "wasm_codec_portable.wasm" in
  Out_channel.with_open_bin portable (fun oc -> output_string oc bytes);
  let mf = ok (Wasmrt.compile_file ~cache_dir:dir portable) in
  if Array.length (Sys.readdir dir) <> 1 then fail "file compile did not reuse the byte compile cache";
  List.iter
    (fun m ->
      let i = ok (Wasmrt.instantiate m) in
      if Wasmrt.call (ok (Wasmrt.func i "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "cached module")
    [ m1; m2; mf ];
  (* a corrupt artifact is compiled again *)
  let art = Filename.concat dir files.(0) in
  (* Cached code may be mapped by a live module. Replace the file atomically,
     as the cache writer does, instead of truncating its mapped storage. *)
  let replacement = art ^ ".replacement" in
  let oc = open_out_bin replacement in
  output_string oc "not an artifact";
  close_out oc;
  let corrupt_dir =
    try Unix.rename replacement art; dir
    with Unix.Unix_error (Unix.EACCES, _, _) when Sys.win32 ->
      (* Windows may lock a mapped executable image against replacement.
         The cache writer treats this as best effort too. Check recovery in
         a fresh cache directory while keeping the original module alive. *)
      let fresh = dir ^ "_corrupt" in
      Unix.mkdir fresh 0o755;
      Unix.rename replacement (Filename.concat fresh files.(0));
      fresh in
  let existing = ok (Wasmrt.instantiate mf) in
  if Wasmrt.call (ok (Wasmrt.func existing "add" "ii:i")) [| 3; 4 |] <> Some 7 then fail "mapped module changed after cache replacement";
  let m3 = ok (Wasmrt.compile ~cache_dir:corrupt_dir bytes) in
  let i3 = ok (Wasmrt.instantiate m3) in
  if Wasmrt.call (ok (Wasmrt.func i3 "add" "ii:i")) [| 1; 2 |] <> Some 3 then fail "recompiled module";
  print_endline "wasmrt: the module cache reuses artifacts and recompiles a corrupt one"

(* WASM_CODEC_BENCH=1: microseconds per 1000 todo-like rows (int, str, bool)
   each way, through a byte buffer: the extracted definitions and the
   native realizations the host uses *)
let codec_bench () =
  let ts = [ TInt; TStr; TBool ] in
  let rows = List.init 1000 (fun i -> [ VInt (z (i + 1)); VStr ("Task " ^ string_of_int (i + 1) ^ " <x> & 'q'"); VBool (i mod 3 = 0) ]) in
  let time n f =
    let best = ref infinity and r = ref None in
    for _ = 1 to 5 do
      let t0 = Unix.gettimeofday () in
      for _ = 1 to n do r := Some (f ()) done;
      best := min !best ((Unix.gettimeofday () -. t0) /. float n *. 1e6)
    done;
    (Option.get !r, !best) in
  let img, te = time 3 (fun () -> encode_rels_s [ ts ] [ rows ] 64) in
  let img = Option.get img in
  let mem = memory (64 + String.length img + 64) 64 img in
  let back, td = time 3 (fun () -> decode_rels (get_of mem) [ ts ] 64) in
  if back <> Some [ rows ] then fail "bench round trip";
  let img', ten = time 200 (fun () -> encode_rels_n [ ts ] [ rows ] 64) in
  if img' <> Some img then fail "bench: native encode";
  let getb a = if a >= 0 && a < Bytes.length mem then Char.code (Bytes.unsafe_get mem a) else 256 in
  let gets a k = if a >= 0 && k >= 0 && a + k <= Bytes.length mem then Some (Bytes.sub_string mem a k) else None in
  let getw a = if a >= 0 && a + 4 <= Bytes.length mem then Int32.to_int (Bytes.get_int32_le mem a) land 0xffffffff else 1 lsl 32 in
  let back', tdn = time 200 (fun () -> decode_rels_n getb getw gets [ ts ] 64) in
  if back' <> back then fail "bench: native decode";
  Printf.printf "wasm codec bench: 1000 rows (int, str, bool), %d bytes: extracted encode %.1f us, decode %.1f us; native encode %.1f us, decode %.1f us (best of 5)%s"
    (String.length img) te td ten tdn "\n"

(* Wasmio.Structured's writers against Structured_codec.encode: the same
   image byte for byte, in particular through the flat fast path taken when
   every relation with structured columns is passed without rows (a step's
   view inputs), and the same refusals. *)
let empty_structured_agree () =
  let module W = Wasmio.Structured in
  let structured_tys = [| TList TInt; TProd (TInt, TStr); TList (TProd (TInt, TStr)); TSum (TInt, TUnit) |] in
  let fast = ref 0 in
  for _ = 1 to 3000 do
    let rels = List.init (1 + Random.int 6) (fun _ ->
      if Random.int 3 = 0 then
        (List.init (1 + Random.int 3) (fun _ -> if Random.bool () then structured_tys.(Random.int 4) else flat_tys.(Random.int 4)), [])
      else rand_rel ()) in
    let schemas = List.map fst rels and facts = List.map snd rels in
    if Wasmio.structured schemas then begin
      if List.for_all (fun (ts, rows) -> List.for_all flat ts || rows = []) rels then incr fast;
      let base = 8 * Random.int 64 in
      let c = W.prepare schemas in
      let want = Wasmio.Structured_codec.encode schemas facts base in
      let n = base + 64 + (match want with Some img -> String.length img | None -> 4096) in
      let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout n in
      let same what img =
        for k = 0 to String.length img - 1 do
          if v.{base + k} <> img.[k] then fail "Wasmio.Structured.%s: byte %d differs from Structured_codec.encode" what k
        done;
        for k = 0 to n - 1 do
          if (k < base || k >= base + String.length img) && v.{k} <> 'ª' then fail "Wasmio.Structured.%s wrote outside the image" what
        done in
      Bigarray.Array1.fill v 'ª';
      let r = W.write_view c v base facts in
      (match want with
       | None -> if r >= 0 then fail "Wasmio.Structured.write_view accepted what Structured_codec.encode refuses"
       | Some img ->
           if r <> String.length img then fail "Wasmio.Structured.write_view: %d, not the image's %d bytes" r (String.length img);
           same "write_view" img;
           if W.image_size c facts <> String.length img then fail "Wasmio.Structured.image_size <> the image's length";
           Bigarray.Array1.fill v 'ª';
           if not (W.write_image c v base (String.length img) facts) then fail "Wasmio.Structured.write_image refused";
           same "write_image" img)
    end
  done;
  Printf.printf "wasm codec: structured writers agree with Structured_codec.encode (%d images through the empty-view fast path)
%!" !fast

(* Wasmio.decode_reusing against Wasmio.decode: the same facts on every
   call, whatever the previous call decoded; a long string whose bytes did
   not change is the previous call's own string. *)
let reuse_agrees () =
  let long () = String.init (Wasmio.reuse_min + Random.int 3000) (fun _ -> alphabet.[Random.int (String.length alphabet)]) in
  let shared = ref 0 and calls = ref 0 in
  for _ = 1 to 300 do
    let schemas = [ [ TInt; TStr ]; [ TStr; TBool; TStr ] ] in
    let c = Wasmio.prepare schemas in
    let r = Wasmio.reuse () in
    let v = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (1 lsl 16) in
    let facts = ref [ List.init (Random.int 4) (fun k -> [ VInt (z k); VStr (if Random.bool () then long () else rand_str ()) ]);
                      List.init (Random.int 3) (fun _ -> [ VStr (long ()); VBool (Random.bool ()); VStr (rand_str ()) ]) ] in
    let prev = ref None in
    for step = 1 to 6 do
      (* every third step changes the last byte of some long strings *)
      if step mod 3 = 0 then
        facts := List.map (List.map (List.map (fun x -> match x with
          | VStr s when String.length s >= Wasmio.reuse_min && Random.int 3 = 0 ->
              VStr (String.mapi (fun i ch -> if i = String.length s - 1 then (if ch = 'a' then 'b' else 'a') else ch) s)
          | x -> x))) !facts;
      Bigarray.Array1.fill v '\x55';
      let base = 8 * Random.int 64 in
      if Wasmio.write_view c v base !facts < 0 then fail "reuse: the image was refused";
      let plain = Wasmio.decode c v base and got = Wasmio.decode_reusing r c v base in
      incr calls;
      if plain <> Some !facts || got <> plain then fail "Wasmio.decode_reusing disagrees with Wasmio.decode";
      let longs rows = List.concat_map (List.concat_map (List.filter_map (function
        | VStr s when String.length s >= Wasmio.reuse_min -> Some s | _ -> None))) rows in
      (match !prev, got with
       | Some old_rows, Some new_rows ->
           List.iter (fun s ->
             match List.find_opt (fun o -> o = s) (longs old_rows) with
             | Some _ -> if List.exists (fun o -> o == s) (longs old_rows) then incr shared
                         else fail "Wasmio.decode_reusing copied a long string it had"
             | None -> ()) (longs new_rows)
       | _ -> ());
      prev := got
    done
  done;
  Printf.printf "wasm codec: decode_reusing agrees with decode on %d decodes (%d long strings shared)\n%!" !calls !shared

let () =
  Random.init 7;
  if Sys.getenv_opt "WASM_CODEC_BENCH" = Some "1" then (codec_bench (); exit 0);
  codec_round_trips ();
  realizations_agree ();
  packed_ints_agree ();
  short_strings_agree ();
  structured_agree ();
  empty_structured_agree ();
  reuse_agrees ();
  if not Wasmrt.available then print_endline "wasmrt: built without wasmtime, instance checks skipped"
  else if not (have_wasm_tools ()) then print_endline "wasmrt: wasm-tools not found, instance checks skipped"
  else (traps (); limits ())
