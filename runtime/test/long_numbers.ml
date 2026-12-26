(* Numbers that a program or a client writes are exact integers of any length,
   while [nat] (lengths, positions, constants of a cost bound) is a machine int
   in the extracted core. This checks both sides of that line:

   - decimal text and integers convert both ways in less than quadratic time,
     and agree with Zarith and with the digit-at-a-time definitions;
   - a string's length on the wire, a window of positions and a guard on a
     length are compared as integers, so none of them wraps;
   - the conversions between [nat] and the integers (Extract.v) are exact, and
     raise instead of wrapping;
   - a guard past a machine int does not lower a sandboxed program's bound. *)
module C = Oc_core
module B = Big_int_Z

let fail fmt = Printf.ksprintf failwith fmt

(* every part runs, so one run shows everything that is wrong *)
let failed = ref false
let part name f =
  match f () with
  | () -> print_endline ("long numbers: " ^ name)
  | exception e -> failed := true; prerr_endline ("long numbers: FAILED: " ^ name ^ ": " ^ Printexc.to_string e)
let z = Z.of_string
let short s = if String.length s <= 60 then s else Printf.sprintf "%s... (%d characters)" (String.sub s 0 60) (String.length s)

(* the numbers around which something could change: machine ints of 31, 32, 63
   and 64 bits, and powers of two and ten *)
let edges =
  let p2 = List.map (fun k -> Z.shift_left Z.one k) [ 0; 1; 28; 29; 30; 31; 32; 58; 60; 61; 62; 63; 64; 65; 87; 127; 128; 320 ] in
  let p10 = List.map (fun k -> Z.pow (Z.of_int 10) k) [ 1; 2; 9; 18; 19; 20; 38; 39; 40; 41; 80; 160; 1000 ] in
  List.concat_map (fun v -> List.map (fun d -> Z.add v (Z.of_int d)) [ -2; -1; 0; 1; 2; 5 ]) (p2 @ p10)

let digits n = String.init n (fun i -> if i = 0 then Char.chr (49 + Random.int 9) else Char.chr (48 + Random.int 10))

(* what [int(s)] gives: an optional '-', then the digits at the front *)
let expected s =
  let n = String.length s in
  let neg = n > 0 && s.[0] = '-' in
  let from = if neg then 1 else 0 in
  let j = ref from in
  while !j < n && s.[!j] >= '0' && s.[!j] <= '9' do incr j done;
  let v = if !j = from then Z.zero else z (String.sub s from (!j - from)) in
  if neg then Z.neg v else v

let () = part "decimal text agrees with Zarith and with the definitions" (fun () ->
  Random.init 26;
  let show v = if C.show_int v <> Z.to_string v then fail "show_int %s gave %s" (short (Z.to_string v)) (short (C.show_int v)) in
  let parse s =
    let v = C.parse_int s in
    if not (Z.equal v (expected s)) then fail "parse_int %S gave %s" (short s) (short (Z.to_string v));
    if String.length s <= 400 && not (Z.equal v (C.parse_int_ref s)) then fail "parse_int %S is not its definition" (short s) in
  let both v = show v; show (Z.neg v); parse (Z.to_string v); parse (Z.to_string (Z.neg v)) in
  List.iter both edges;
  List.iter parse [ ""; "-"; "--1"; "+1"; "x"; "-x"; "00"; "007"; "-0"; " 1"; "1 "; "12x34"; String.make 41 '0'; String.make 500 '0'; "-" ^ String.make 100 '9' ];
  let check_len n =
    let s = digits n in
    both (z s);
    List.iter parse
      [ s; "-" ^ s; "000" ^ s; s ^ "x" ^ digits 5; s ^ "-1"; "+" ^ s; "-" ^ s ^ " "; s ^ "\xff"; "--" ^ s; String.make n '0' ^ s;
        (let b = Bytes.of_string s in Bytes.set b (Random.int n) "/:.xA\x00".[Random.int 6]; Bytes.to_string b) ];
    if n <= 300 && C.show_int (z s) <> C.show_int_ref (z s) then fail "show_int is not its definition on %s" (short s);
    let ds = List.init n (fun i -> Char.code s.[i] - 48) in
    if not (Z.equal (C.big_val ds) (z s)) || not (Z.equal (C.big_val ds) (C.big_val_ref ds)) then fail "big_val %s" (short s) in
  for n = 1 to 130 do for _ = 1 to 20 do check_len n done done;
  for _ = 1 to 300 do check_len (1 + Random.int 3000) done;
  (* one long run of zeros or nines: every split of the digits has an empty or a full half *)
  List.iter (fun n -> both (Z.pow (Z.of_int 10) n); both (Z.pred (Z.pow (Z.of_int 10) n))) [ 255; 256; 257; 1023; 1024; 1025; 5000 ])

(* A number of 100,000 digits from a request's text and back, and on the wire.
   Quadratic code took minutes; the limit is far above what this takes (tens of
   milliseconds) so that a loaded machine passes. *)
let () = part "100000 digits convert in less than quadratic time" (fun () ->
  let s = digits 100_000 in
  let v = z s in
  let timed what f =
    let t = Sys.time () in
    let r = f () in
    let ms = (Sys.time () -. t) *. 1000. in
    if ms > 2000. then fail "%s of 100000 digits took %.0f ms" what ms;
    Printf.printf "long numbers: %s of 100000 digits: %.1f ms\n" what ms;
    r in
  (* the old code on a tenth of the digits first, so a failure is reported and not waited for *)
  let s' = String.sub s 0 10_000 in
  let quick what f = let t = Sys.time () in ignore (f ()); if Sys.time () -. t > 1.0 then fail "%s of 10000 digits took over a second" what in
  quick "parsing" (fun () -> C.parse_int s');
  quick "printing" (fun () -> C.show_int (z s'));
  quick "decoding" (fun () -> C.decode [ ("m", [ C.TInt ]) ] ("m " ^ s'));
  if not (Z.equal (timed "parsing" (fun () -> C.parse_int s)) v) then fail "a long number parses wrong";
  if timed "printing" (fun () -> C.show_int v) <> s then fail "a long number prints wrong";
  let m = timed "encoding" (fun () -> C.encode "m" [ C.VInt v ]) in
  (match timed "decoding" (fun () -> C.decode [ ("m", [ C.TInt ]) ] m) with
   | Some ("m", [ C.VInt w ]) when Z.equal v w -> ()
   | _ -> fail "a long number does not round-trip on the wire");
  (match timed "reading JSON" (fun () -> C.json_get [ ("n", C.TInt) ] ("{\"n\":-" ^ s ^ "}")) with
   | Some [ C.VInt w ] when Z.equal (Z.neg v) w -> ()
   | _ -> fail "a long number in JSON");
  if timed "refusing a length" (fun () -> C.decode [ ("m", [ C.TStr ]) ] ("m " ^ s ^ ":abc")) <> None then
    fail "a string of 10^100000 bytes was accepted")

(* A string's length on the wire: exactly the bytes that follow, never the
   length modulo a machine int. *)
let () = part "a string's length on the wire never wraps" (fun () ->
  let schemas = [ ("say", [ C.TStr; C.TStr ]) ] in
  let dec s = C.decode schemas s in
  if dec "say 5:alpha 2:hi" <> Some ("say", [ C.VStr "alpha"; C.VStr "hi" ]) then fail "a plain message";
  let fives = List.concat_map (fun k -> let p = Z.shift_left Z.one k in [ Z.add p (Z.of_int 5); Z.sub p (Z.of_int 5) ]) [ 31; 32; 33; 61; 62; 63; 64; 65; 126; 128; 1000 ] in
  List.iter
    (fun n ->
      let m = "say " ^ Z.to_string n ^ ":alpha 2:hi" in
      match dec m with
      | None -> ()
      | Some (name, vs) -> fail "%S decodes, as %S" (short m) (C.encode name vs))
    fives;
  (* every length near the right one, against the definition *)
  let chars s = List.init (String.length s) (String.get s) in
  Random.init 27;
  for _ = 1 to 20_000 do
    let body = String.init (Random.int 14) (fun _ -> "a:0 5".[Random.int 5]) in
    let n = match Random.int 6 with
      | 0 -> List.nth edges (Random.int (List.length edges))
      | _ -> Z.of_int (Random.int 16) in
    let text = (if Random.int 20 = 0 then "0" else "") ^ Z.to_string n ^ (if Random.int 20 = 0 then "" else ":") ^ body in
    (* the definition converts any length, so it is asked only about those that are machine ints *)
    let small = Z.fits_int (expected text) in
    let got = C.dec_len (chars text) in
    if small && got <> C.dec_len_ref (chars text) then fail "dec_len %S is not its definition" text;
    (match got with
     | Some (k, rest) when k > List.length rest || Z.to_string (Z.of_int k) ^ ":" <> String.sub text 0 (String.length text - List.length rest) ->
         fail "dec_len %S gave %d" text k
     | _ -> ())
  done)

(* The conversions themselves (Extract.v: PosDef.Pos.to_nat, N.of_nat). *)
let () = part "conversions with nat are exact, or raise" (fun () ->
  let raises f = match f () with _ -> false | exception (Failure _ | Invalid_argument _) -> true in
  Random.init 28;
  let ok n = C.Z.to_nat (Z.of_int n) = max n 0 && (n < 0 || Z.equal (C.N.of_nat n) (Z.of_int n)) in
  List.iter (fun n -> if not (ok n) then fail "to_nat, of_nat of %d" n) [ 0; 1; 2; 3; 255; 256; max_int - 1; max_int; -1; min_int ];
  for _ = 1 to 100_000 do
    let n = Int64.to_int (Random.int64 Int64.max_int) asr Random.int 63 in
    if not (ok n) then fail "to_nat, of_nat of %d" n
  done;
  List.iter
    (fun d -> if not (raises (fun () -> C.Z.to_nat (Z.add (Z.of_int max_int) (z d)))) then fail "Z.to_nat of max_int + %s did not raise" d)
    [ "1"; "2"; "4611686018427387904"; "4611686018427387909"; "9223372036854775813"; "18446744073709551616" ];
  if not (raises (fun () -> C.N.of_nat (-1))) || not (raises (fun () -> C.N.of_nat min_int)) then fail "N.of_nat of a negative int did not raise")

(* The positions [lo..hi] of a list, read from the first one: the page a
   request asks for ([TopK.win_read]) against its definition. *)
let () = part "a window of positions never wraps" (fun () ->
  let rec list_of = function [] -> C.VNil | x :: r -> C.VCons (x, list_of r) in
  let klist n = let l = List.init n (fun i -> C.VInt (Z.of_int i)) in { C.kl_len = lazy (C.DNat n); kl_val = list_of l }, l in
  let starts = Z.of_int (-1) :: Z.neg (z "4611686018427387905") :: List.concat_map (fun e -> [ e; Z.neg e ]) edges in
  List.iter
    (fun n ->
      let c, l = klist n in
      List.iter
        (fun lo ->
          List.iter
            (fun hi ->
              if C.win_read lo hi c <> C.enum_win lo hi Z.zero l then
                fail "positions %s to %s of %d" (Z.to_string lo) (Z.to_string hi) n)
            [ lo; Z.add lo (Z.of_int 3); Z.pow (Z.of_int 2) 70 ])
        (List.init 8 Z.of_int @ starts))
    [ 0; 1; 5 ])

(* Constants in cost bounds: an integer constant's magnitude is exact at any
   size, and a guard on a length is used only when its limit is small. *)
let () = part "constants in cost bounds never wrap" (fun () ->
  let none _ = Z.zero in
  List.iter
    (fun v ->
      List.iter
        (fun v ->
          match C.shape_of (C.VInt v) with
          | C.SN b when Z.equal (C.bevalN none b) (Z.abs v) -> ()
          | C.SN b -> fail "the constant %s is bounded by %s" (short (Z.to_string v)) (short (Z.to_string (C.bevalN none b)))
          | _ -> fail "the constant %s has no magnitude" (short (Z.to_string v)))
        [ v; Z.neg v ])
    (z (digits 2000) :: edges);
  let guard v = C.EBin (C.OLe, C.EUn (C.OStrLen, C.EVar "x"), C.EConst (C.VInt v, C.TInt)) in
  List.iter
    (fun v ->
      match C.glen (guard v) with
      | Some ("x", c) when Z.equal (Z.of_int c) v && Z.lt v (z "536870912") -> ()
      | None when Z.sign v < 0 || Z.geq v (z "536870912") -> ()
      | _ -> fail "the guard len(x) <= %s" (short (Z.to_string v)))
    (Z.of_int (-1) :: Z.zero :: z "200" :: edges))

let program guard =
  "input  request(rid: int, method: str, path: str)\n\
   input  form(rid: int, key: str, value: str)\n\
   output response(rid: int, status: int, ctype: str, body: str) { key rid. }\n\
   state note(id: int, t: str) { key id. keep. }\n\
   add note(rid, v) :- form(rid, \"t\", v).\n\
   view hit(rid: int, a: int, b: int, c: int)\n\
   hit(rid, a, b, c) :- request(rid, \"GET\", \"/big\"), note(a, x), note(b, y), note(c, z), " ^ guard
  ^ "x ++ y ++ z == \"never\".\n\
     response(rid, 200, \"text/plain\", \"ok\") :- request(rid, _, _).\n"

let () = part "a guard past a machine int does not lower a sandboxed program's bound" (fun () ->
  let open Olc in
  let limits = { Server.in_facts = 256; st_facts = 10_000; width = 0; vsize = 65_536; int_max = max_int; name = 0 } in
  let bound guard = (* the sandbox's bound, and whether it is admitted *)
    let p = Elab.compile ~file:"guard.ol" (program guard) in
    let module S = Olart.Sandbox_budget in
    let w =
      match S.prepare ~intern:Lexer.intern ~prog:p.Elab.prog ~props:p.Elab.props
              ~state_keys:(List.map (fun (r, ks) -> (Lexer.intern r, ks)) p.Elab.state_keys) ~caps:[]
              { S.in_facts = 256; st_facts = 10_000; vsize = 65_536; int_max = max_int } with
      | Ok b -> b.S.w
      | Error m -> fail "guard %S: %s" guard m in
    let admitted = match Server.prepare_sandbox p limits !Server.tick_limit with _ -> true | exception Invalid_argument _ -> false in
    (w, admitted) in
  let plain, admitted = bound "" in
  if admitted then fail "the program without a guard was admitted";
  List.iter
    (fun c ->
      let w, admitted = bound ("len(x) <= " ^ c ^ ", ") in
      (* the guard costs a few steps and lowers nothing *)
      if admitted || Z.lt w plain || Z.gt w (Z.mul plain (Z.of_int 2)) then
        fail "len(x) <= %s: bound %s, without it %s%s" c (Z.to_string w) (Z.to_string plain) (if admitted then ", admitted" else ""))
    [ "4611686018427387903"; "4611686018427387902"; "4611686018427387800"; "536870912" ];
  let small, _ = bound "len(x) <= 200, len(y) <= 200, len(z) <= 200, " in
  if Z.geq (Z.mul small (Z.of_int 5)) plain then fail "small guards lower the bound to %s only (from %s)" (Z.to_string small) (Z.to_string plain))

let () = if !failed then exit 1
