(* Differential check of the proved primitive library's functions through
   wasmtime: each function runs in a small module next to GirWasm.alloc and
   f_strcmp, on random inputs written into the memory, and its result is
   compared with a reference (another proved function, or OCaml).
   Covered: PSortPairs by hash grouping against the plain sort, and the
   proved OParseInt, OPrefix, OCharLen and PLookup entries against prim_sem.
   Without wasmtime it prints a notice and succeeds. *)
open Oc_core

let z = Big_int_Z.big_int_of_int
let string_of_chars l = String.init (List.length l) (List.nth l)

let hp0 = 1 lsl 16

(* wrapper k: calls function k on (local 0) and stores its two results at 8 and 12 *)
let wrapper k =
  { fn_params = [ I32 ]; fn_results = []; fn_locals = [ I32; I32 ];
    fn_body = [ ILocalGet 0; ICall k; ILocalSet 1; ILocalSet 2;
                IConst (I32, z 8); ILocalGet 2; IStore (I32, None, z 0);
                IConst (I32, z 12); ILocalGet 1; IStore (I32, None, z 0) ] }

let module_of (fs : func list) =
  let n = 2 + List.length fs in
  { wm_funcs = [ alloc; f_strcmp ] @ fs @ List.mapi (fun i _ -> wrapper (2 + i)) fs;
    wm_globals = [ { gl_type = I32; gl_mut = true; gl_init = z hp0 } ];
    wm_mem_min = z 4; wm_mem_max = Some (z 4096); wm_data = [];
    wm_exports = ("memory", EMem) :: ("hp", EGlobal 0) :: List.mapi (fun i _ -> (Printf.sprintf "w%d" i, EFunc (n + i))) fs }

let le32 v = String.init 4 (fun i -> Char.chr ((v lsr (8 * i)) land 255))
let le64 v = String.init 8 (fun i -> Char.chr (Int64.to_int (Int64.logand (Int64.shift_right_logical (Int64.of_int v) (8 * i)) 255L)))
let rd32 s o = Char.code s.[o] lor (Char.code s.[o + 1] lsl 8) lor (Char.code s.[o + 2] lsl 16) lor (Char.code s.[o + 3] lsl 24)
let rd64 s o = Int64.to_int (String.get_int64_le s o)

(* the pairs (k, v) as list cells from 1024: next pointer, padding, the row *)
let cells pairs =
  let base = 1024 in
  let n = List.length pairs in
  String.concat ""
    (List.mapi (fun i (k, v) -> le32 (if i + 1 < n then base + 24 * (i + 1) else 0) ^ le32 0 ^ le64 k ^ le64 v) pairs)

let check_arr_list () =
  let get = function Ok x -> x | Error e -> failwith e in
  let row = YT [ YI; YI ] in
  let f = match proved_inst PArr [ YL row ] with
    | Some (YA _, f) -> f | _ -> failwith "missing proved list PArr" in
  let bytes = match encode0 (module_of [ f ]) with
    | Some b -> string_of_chars b | None -> failwith "PArr encoder refuses" in
  let md = get (Wasmrt.compile bytes) in
  Random.init 8311;
  for trial = 0 to 200 do
    let n = if trial = 0 then 0 else Random.int 200 in
    let pairs = List.init n (fun _ -> Random.int 5 - 2, Random.int 7 - 3) in
    let inst = get (Wasmrt.instantiate md) in
    let input = cells pairs in
    assert (Wasmrt.write inst 1024 input);
    let run = get (Wasmrt.func inst "w0" "i:") in
    if Wasmrt.call run [| if n = 0 then 0 else 1024 |] = None then failwith "PArr trapped";
    let hdr = Option.get (Wasmrt.read inst 8 8) in
    let p = rd32 hdr 0 and count = rd32 hdr 4 in
    let data = Option.get (Wasmrt.read inst p (16 * count)) in
    let result = List.init count (fun i -> GT1 [ GI (z (rd64 data (16 * i))); GI (z (rd64 data (16 * i + 8))) ]) in
    let args = GL0 (List.map (fun (a, b) -> GT1 [ GI (z a); GI (z b) ]) pairs) in
    if prim_sem PArr [ args ] <> Some (GA0 result) then failwith "PArr changed order or duplicates";
    if Wasmrt.read inst 1024 (String.length input) <> Some input then failwith "PArr overwrote input"
  done;
  print_endline "prims_wasm_agree: 201 proved list PArr checks preserve order, duplicates and input"

let check_insrows () =
  let get = function Ok x -> x | Error e -> failwith e in
  let row = YT [ YI; YS ] in
  let choose tl = match mixed_lib.pl_inst (PInsRows [ TInt; TStr ]) [ YRef row; tl ] with
    | Some (YRef _, f) -> f | _ -> failwith "missing mixed insertion" in
  let fl = choose (YL row) and fv = choose (YV row) in
  if fl <> f_insrows (YL row) [ YI; YS ] || fv <> f_insrows (YV row) [ YI; YS ] then
    failwith "mixed insertion did not select proved scratch implementation";
  let m = { (module_of []) with wm_funcs = [ alloc; f_strcmp; fl; fv ];
    wm_exports = [ "memory", EMem; "hp", EGlobal 0; "list", EFunc 2; "vec", EFunc 3 ] } in
  let bytes = match encode0 m with Some b -> string_of_chars b | None -> failwith "insertion encoder refuses" in
  let md = get (Wasmrt.compile bytes) in
  Random.init 8312;
  let checks = ref 0 in
  for trial = 0 to 120 do
    let n = if trial < 3 then trial else Random.int 90 in
    let all = List.init n (fun i -> i, String.make (i mod 13) (Char.chr (65 + i mod 26))) in
    let old, added = List.partition (fun _ -> Random.bool ()) all in
    let payload i = 32768 + 32 * i in
    let row_bytes (i, s) = le64 i ^ le32 (payload i) ^ le32 (String.length s) in
    let input_cells = String.concat "" (List.mapi (fun k v ->
      le32 (if k + 1 = List.length added then 0 else 1024 + 24 * (k + 1)) ^ le32 0 ^ row_bytes v) added) in
    let input_vec = String.concat "" (List.map row_bytes added) in
    List.iter (fun vector ->
      List.iter (fun overflow ->
        let inst = get (Wasmrt.instantiate md) in
        let cap = if overflow then List.length old else n + 3 in
        let header = le32 16384 ^ le32 (List.length old) ^ le32 cap ^ le32 (List.length old) in
        let oldbuf = String.concat "" (List.map row_bytes old) ^
          String.make (16 * (cap - List.length old)) '\x5a' in
        assert (Wasmrt.write inst 8 header && Wasmrt.write inst 16384 oldbuf);
        assert (Wasmrt.write inst 1024 input_cells && Wasmrt.write inst 8192 input_vec);
        List.iter (fun (i, s) -> assert (Wasmrt.write inst (payload i) s)) all;
        let before = Option.get (Wasmrt.read inst 0 hp0) in
        let run = get (Wasmrt.func inst (if vector then "vec" else "list") (if vector then "iii:i" else "ii:i")) in
        let result = Wasmrt.call run (if vector then [| 8; 8192; List.length added |]
          else [| 8; if added = [] then 0 else 1024 |]) in
        incr checks;
        if result <> Some 8 then failwith "insertion trapped or changed handle";
        let grew = overflow && added <> [] in
        (* in place, only the rows from the first new one's place on are
           written, and the low-water word says so; no new row, no write *)
        let place = match added with
          | [] -> List.length old
          | (i, _) :: _ -> List.length (List.filter (fun (j, _) -> j < i) old) in
        let h = Option.get (Wasmrt.read inst 8 16) in
        let ptr = rd32 h 0 in
        if (if grew then ptr < hp0 else ptr <> 16384) || rd32 h 4 <> n ||
           rd32 h 8 <> (if grew then 2 * n else cap) ||
           rd32 h 12 <> (if grew then List.length old else place) then
          failwith "insertion header mismatch";
        let merged = String.concat "" (List.map row_bytes all) in
        if Wasmrt.read inst ptr (16 * n) <> Some merged then failwith "insertion rows or string origins differ";
        if grew && Wasmrt.read inst 16384 (String.length oldbuf) <> Some oldbuf then
          failwith "growth modified old buffer";
        let after = Option.get (Wasmrt.read inst 0 hp0) in
        for i = 0 to hp0 - 1 do
          if not ((8 <= i && i < 24) || (not grew && added <> [] && 16384 + 16 * place <= i && i < 16384 + 16 * cap)) &&
             before.[i] <> after.[i] then failwith "insertion escaped owned write regions"
        done) [ false; true ]) [ false; true ]
  done;
  Printf.printf "prims_wasm_agree: %d proved insertion list/vector, header, origin, frame and doubled growth checks passed\n" !checks

(* The rows with a key, by one search (PLookup): a part of the table itself,
   on sorted tables and on others, for keys in the table and keys not in it. *)
let check_lookup () =
  let get = function Ok x -> x | Error e -> failwith e in
  let checks = ref 0 and found = ref 0 in
  let table = 16384 and key_at = 1024 and text i = 65536 + 16 * i in
  Random.init 8313;
  List.iter (fun strings ->
    let kt = if strings then YS else YI in
    let f = match proved_lib_st.pl_inst (PLookup 2) [ YA (YT [ kt; YI ]); kt ] with
      | Some (YA _, f) -> f | _ -> failwith "missing proved lookup" in
    let np = if strings then 4 else 3 in
    let wrap =
      { fn_params = (if strings then [ I32; I32; I32; I32 ] else [ I32; I32; I64 ]); fn_results = []; fn_locals = [ I32; I32 ];
        fn_body = List.init np (fun i -> ILocalGet i) @
          [ ICall 2; ILocalSet np; ILocalSet (np + 1);
            IConst (I32, z 8); ILocalGet (np + 1); IStore (I32, None, z 0);
            IConst (I32, z 12); ILocalGet np; IStore (I32, None, z 0) ] } in
    let m = { (module_of []) with wm_funcs = [ alloc; f_strcmp; f; wrap ];
      wm_exports = [ "memory", EMem; "hp", EGlobal 0; "lookup", EFunc 3 ] } in
    let bytes = match encode0 m with Some b -> string_of_chars b | None -> failwith "lookup encoder refuses" in
    let inst = get (Wasmrt.instantiate (get (Wasmrt.compile bytes))) in
    let run = get (Wasmrt.func inst "lookup" (if strings then "iiii:" else "iiI:")) in
    (* keys in the order of the rows: a shared start, so that the strings differ late *)
    let name k = String.make (k mod 5) 'a' ^ Printf.sprintf "k%03d" k in
    let key k = if strings then GS (name k) else GI (z (k - 6)) in
    for k = 0 to 15 do assert (Wasmrt.write inst (text k) (name k)) done;
    for trial = 0 to 400 do
      let n = if trial < 4 then trial else Random.int 60 in
      let rows = List.init n (fun _ -> Random.int 14, Random.int 9) in
      let rows = if trial mod 3 = 0 then rows
        else List.sort_uniq (fun (a, x) (b, y) ->
          if strings && a <> b then compare (name a) (name b) else compare (a, x) (b, y)) rows in
      let n = List.length rows in
      let data = String.concat "" (List.map (fun (k, v) ->
        (if strings then le32 (text k) ^ le32 (String.length (name k)) else le64 (k - 6)) ^ le64 v) rows) in
      assert (Wasmrt.write inst table data);
      let tab = GA0 (List.map (fun (k, v) -> GT1 [ key k; GI (z v) ]) rows) in
      for k = 0 to 15 do
        incr checks;
        assert (Wasmrt.write inst key_at (name k));
        let args = if strings then [| table; n; key_at; String.length (name k) |] else [| table; n; k - 6 |] in
        if Wasmrt.call run args = None then failwith "lookup trapped";
        let hdr = Option.get (Wasmrt.read inst 8 8) in
        let p = rd32 hdr 0 and c = rd32 hdr 4 in
        let first = (p - table) / 16 in
        if p < table || (p - table) mod 16 <> 0 || first + c > n then failwith "lookup result is not a part of the table";
        let part = List.filteri (fun i _ -> first <= i && i < first + c) rows in
        if prim_sem (PLookup 2) [ tab; key k ] <> Some (GA0 (List.map (fun (k, v) -> GT1 [ key k; GI (z v) ]) part)) then
          failwith "lookup disagrees with prim_sem";
        if trial mod 3 <> 0 then begin
          if part <> List.filter (fun (j, _) -> j = k) rows then failwith "lookup on a sorted table misses rows";
          found := !found + c
        end;
        if Wasmrt.read inst table (16 * n) <> Some data then failwith "lookup wrote to the table"
      done
    done) [ false; true ];
  if !found = 0 then failwith "lookup found no row";
  Printf.printf "prims_wasm_agree: %d proved lookups, by int and by string, agree with prim_sem (%d rows found)\n" !checks !found

let check_text_primitives () =
  let ops = [ PUn OParseInt, [ YS ]; PBin OPrefix, [ YS; YS ]; PUn OCharLen, [ YS ] ] in
  let fs = List.map (fun (p, ats) ->
    match proved_inst p ats with Some (_, f) -> f | None -> failwith "missing proved text primitive") ops in
  let m = { (module_of []) with
    wm_funcs = [ alloc; f_strcmp ] @ fs;
    wm_exports = [ "memory", EMem; "hp", EGlobal 0; "parse", EFunc 2; "prefix", EFunc 3; "charlen", EFunc 4 ] } in
  let get = function Ok x -> x | Error e -> failwith e in
  let bytes = match encode0 m with Some b -> string_of_chars b | None -> failwith "text encoder refuses" in
  let inst = get (Wasmrt.instantiate (get (Wasmrt.compile bytes))) in
  let parse = get (Wasmrt.func inst "parse" "ii:I") in
  let prefix = get (Wasmrt.func inst "prefix" "iiii:i") in
  let charlen = get (Wasmrt.func inst "charlen" "ii:I") in
  let checks = ref 0 in
  let check p f args strs =
    incr checks;
    let expected = match prim_sem p (List.map (fun s -> GS s) strs) with
      | Some (GI n) -> Some (Big_int_Z.int_of_big_int n)
      | Some (GB b) -> Some (if b then 1 else 0)
      | None -> None
      | _ -> failwith "unexpected text result" in
    let got = Wasmrt.call f args in
    if got <> expected then
      failwith (Printf.sprintf "text primitive disagreement on %s: expected %s, got %s"
        (String.concat ", " (List.map (Printf.sprintf "%S") strs))
        (match expected with None -> "trap" | Some n -> string_of_int n)
        (match got with None -> "trap" | Some n -> string_of_int n)) in
  let unary p f s =
    assert (Wasmrt.write inst 1024 s);
    check p f [| 1024; String.length s |] [ s ] in
  let binary a b =
    assert (Wasmrt.write inst 1024 a && Wasmrt.write inst 16384 b);
    check (PBin OPrefix) prefix [| 1024; String.length a; 16384; String.length b |] [ a; b ] in
  List.iter (unary (PUn OParseInt) parse)
    [ ""; "-"; "+1"; " 12"; "--1"; "-0"; "00000123z"; "-123x45";
      "4611686018427387903"; "4611686018427387904";
      "-4611686018427387904"; "-4611686018427387905";
      "-46116860184273879040"; "4611686018427387903tail";
      "-4611686018427387904tail"; String.make 100 '9' ];
  List.iter (fun s -> unary (PUn OCharLen) charlen s)
    [ ""; "ascii"; "\xc3\xa9"; "\xf0\x9f\x8c\x8d"; String.init 256 Char.chr ];
  for c = 0 to 255 do
    let s = String.make 1 (Char.chr c) in
    unary (PUn OParseInt) parse s;
    unary (PUn OCharLen) charlen s
  done;
  List.iter (fun n ->
    let a = String.init n (fun i -> Char.chr ((i * 71) land 255)) in
    binary a a; binary a (a ^ "extra"); binary (a ^ "extra") a;
    if n > 0 then begin
      let b = Bytes.of_string a in Bytes.set b (n - 1) (Char.chr ((Char.code a.[n - 1] + 1) land 255));
      binary a (Bytes.to_string b)
    end) [ 0; 1; 3; 4; 7; 8; 9; 15; 16; 17; 31; 32; 33 ];
  Random.init 8301;
  for _ = 1 to 500 do
    let a = String.init (Random.int 100) (fun _ -> Char.chr (Random.int 256)) in
    unary (PUn OCharLen) charlen a;
    unary (PUn OParseInt) parse a;
    let digits = (if Random.bool () then "-" else "") ^
      String.init (Random.int 24) (fun _ -> Char.chr (48 + Random.int 10)) ^ "x" in
    unary (PUn OParseInt) parse digits;
    binary (String.sub a 0 (Random.int (String.length a + 1))) a
  done;
  Printf.printf "prims_wasm_agree: %d proved parse/prefix/charlen checks agree with prim_sem\n" !checks

let () =
  if not Wasmrt.available then print_endline "prims_wasm_agree: wasmtime not available, skipped"
  else begin
    check_arr_list ();
    check_insrows ();
    check_lookup ();
    check_text_primitives ();
    let m = module_of [ f_groupv [ YI ] YI; f_sortpairs [ YI ] YI ] in
    let bytes = match encode0 m with Some b -> string_of_chars b | None -> failwith "encoder refuses" in
    let md = match Wasmrt.compile bytes with Ok md -> md | Error e -> failwith e in
    Random.init 7;
    let bad = ref 0 in
    for t = 1 to (try int_of_string (Sys.getenv "PRIMS_N") with _ -> 300) do
      let inst = match Wasmrt.instantiate md with Ok i -> i | Error e -> failwith e in
      let hp = match Wasmrt.global inst "hp" with Ok g -> g | Error e -> failwith e in
      let n = 1 + Random.int (if t < 50 then 6 else 400) in
      let nk = 1 + Random.int (max 1 (n / (1 + Random.int 5))) in
      let pairs = List.init n (fun _ -> (Random.int nk - nk / 2, Random.int (if Random.bool () then 3 else 1000))) in
      let run w =
        ignore (Wasmrt.global_set inst hp hp0);
        ignore (Wasmrt.write inst 1024 (cells pairs));
        let f = match Wasmrt.func inst w "i:" with Ok f -> f | Error e -> failwith e in
        match Wasmrt.call f [| 1024 |] with
        | None -> None
        | Some _ ->
            let r = Option.get (Wasmrt.read inst 8 8) in
            let p = rd32 r 0 and c = rd32 r 4 in
            let d = Option.get (Wasmrt.read inst p (16 * c)) in
            Some (List.init c (fun i -> (rd64 d (16 * i), rd64 d (16 * i + 8))))
      in
      let a = run "w0" and b = run "w1" in
      let expect = List.sort_uniq compare pairs in
      let show = function
        | None -> "trap"
        | Some l -> String.concat " " (List.map (fun (k, v) -> Printf.sprintf "(%d,%d)" k v) l) in
      if a <> b || b <> Some expect then begin
        incr bad;
        if !bad <= 3 then
          Printf.printf "DIFF n=%d input %s\n group %s\n sort  %s\n" n
            (show (Some pairs)) (show a) (show b)
      end
    done;
    if !bad > 0 then (Printf.printf "prims_wasm_agree: %d disagreements\n" !bad; exit 1)
    else print_endline "prims_wasm_agree: f_groupv agrees with f_sortpairs and List.sort_uniq"
  end
