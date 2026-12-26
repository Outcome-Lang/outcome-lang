open Oc_core

let forms = [
  "input num(rid: int, n: int)\nchecked num(n) => n > 0 && n < 100.";
  "input num(rid: int, n: int)\nchecked num(_, n) => n > 0 && n < 100.";
  "input num(rid: int, n: int) { checked n > 0. checked n < 100. }";
  "input num(rid: int, n: int) { checked always n > 0 && n < 100. }";
]
let body = "\nstate accepted(n: int) { key n. keep. }\nadd accepted(n) :- num(_, n)."
let z n = VInt (Zint.z_of_int n)
let () =
  List.iter (fun src ->
    let p = Elab.compile (src ^ body) in
    assert (p.Elab.keys = [] && p.Elab.input_contracts <> []);
    List.iter (fun ns ->
      let inputs = List.map (fun n -> (Lexer.intern "num", [z 1; z n])) ns @ [(Lexer.intern "tick", [z 1])] in
      let error = Olart.input_error p.Elab.input_contracts p.Elab.input_keys inputs in
      assert ((error = None) = List.for_all (fun n -> n > 0 && n < 100) ns);
      match error with
      | Some e -> assert (String.starts_with ~prefix:"checked input condition failed: num" e)
      | None -> assert (tick 100000 p.Elab.prog p.Elab.init inputs <> None)
    ) [[]; [1]; [99]; [1;99]; [0]; [-1]; [100]; [2;100]; [100;2]]
  ) forms;
  let reject src =
    match Elab.compile src with
    | _ -> failwith ("unexpectedly accepted: " ^ src)
    | exception Ast.Error _ -> () in
  List.iter reject [
    "input num(rid: int, n: int) { checked n + 1. }";
    "input num(rid: int, n: int)\nchecked num(missing) => missing > 0.";
    "input num(rid: int, n: int)\nchecked num(n,n) => n > 0.";
    "state num(n: int) { checked n > 0. }";
    "input num(rid: int, n: int)\nchecked always next num(_,n) => n > 0."
  ];
  let p = Elab.compile {|
input num(rid: int, n: int) { checked key rid. checked n >= 1 && n <= 99. }
input instruction(rid: int, instr: str) { checked key rid. }
output out(rid: int, n: int) { key rid. always n >= 0 && n <= 100. }
out(r,n+1) :- num(r,n), instruction(r,i), i == "+".
out(r,n-1) :- num(r,n), instruction(r,i), i == "-".
|} in
  assert (p.Elab.keys = [] && p.Elab.answers = []);
  assert (List.length p.Elab.input_keys = 2 && List.length p.Elab.input_contracts = 1);
  let art = Olc.Server.client_artifact p in
  assert (Olart.decode (Olart.encode art) = art);
  let server = Olc.Server.server_artifact p in
  assert (Olart.decode_server (Olart.encode_server server) = server);
  (* a damaged artifact is refused as [Bad], whatever is wrong with it *)
  let damaged decode text =
    Random.init 7;
    for _ = 1 to 4000 do
      let b = Bytes.of_string text in
      for _ = 0 to Random.int 3 do
        Bytes.set b (Random.int (String.length text)) "0(): xz#-9_".[Random.int 11]
      done;
      match decode (Bytes.to_string b) with _ -> () | exception Olart.Bad _ -> ()
    done in
  damaged Olart.decode (Olart.encode art);
  damaged Olart.decode_server (Olart.encode_server server);
  (* a negative cost bound is under every limit: never one to admit by *)
  let bound n = Olart.Sandbox_budget.sound_bound (Big_int_Z.big_int_of_int n) in
  assert (Result.is_error (bound (-1)) && Result.is_error (bound min_int));
  assert (Result.is_ok (bound 0) && Result.is_ok (bound max_int));
  List.iter (fun (n, op, expected) ->
    let facts = [("num", [z 1; z n]); ("instruction", [z 1; VStr op])] in
    assert (Olart.input_error p.Elab.input_contracts p.Elab.input_keys facts = None);
    match tick 100000 p.Elab.prog p.Elab.init facts with
    | Some (_, out) -> assert (List.mem ("out", [z 1; z expected]) out)
    | None -> failwith "range example did not finish"
  ) [1,"-",0; 99,"+",100; 2,"+",3];
  assert (Olart.input_error p.Elab.input_contracts p.Elab.input_keys
    [("instruction", [z 1; VStr "+"]); ("instruction", [z 1; VStr "-"])] <> None);
  let guarded = Elab.compile {|
input request(rid:int, method:str, path:str) { checked method == "GET". }
state accepted(path:str) { key path. keep. }
add accepted(path) :- request(_,_,path).
output response(rid:int, status:int, ctype:str, body:str)
response(r,200,"text/plain",password_hash(path,"salt")) :- request(r,_,path).
|} in
  let st = Olc.Server.load_state guarded ~db_path:None in
  let evaluated = ref 0 in
  Olcrypto.pbkdf2_host := Some (fun _ _ _ -> incr evaluated; String.make 64 'a');
  let bad = [("tick", [z 10]); ("request", [z 10; VStr "POST"; VStr "/bad"])] in
  (match Olc.Server.run_tick st bad with
   | Olc.Server.Failed _ -> () | _ -> failwith "native host accepted an invalid request");
  assert (!evaluated = 0 && Olc.Server.db_of st = []);
  let refused = ref false in
  Olc.Server.enqueue_inputs st ~what:"test" ~rid:10 bad (function
    | Olc.Server.Failed _ -> refused := true | _ -> assert false);
  assert (!refused && Queue.is_empty Olc.Server.waiting && !evaluated = 0);
  let good = [("tick", [z 11]); ("request", [z 11; VStr "GET"; VStr "/good"])] in
  (match Olc.Server.run_tick st good with
   | Olc.Server.Committed _ -> () | _ -> failwith "native host refused a valid request");
  assert (!evaluated > 0 && List.mem ("accepted", [VStr "/good"]) (Olc.Server.db_of st));
  Olcrypto.pbkdf2_host := None;
  let schema = { (Olc.Server.schema guarded) with contract = guarded.Elab.input_contracts } in
  let ev = EvHttp (Zint.z_of_int 12, Zint.z_of_int 12, "POST", "/bad", "", "", [], "") in
  assert (not (List.mem_assoc "request" (inputs_of guarded.Elab.prog.decls schema ev)));
  assert (Olart.event_input_error guarded.Elab.prog.decls schema guarded.Elab.input_contracts [] ev <> None);
  let legacy = Olc.Server.client_artifact (Elab.compile ~browser:true "state count(n:int) { key (). init (0). keep. }") in
  let old_art = Obj.new_block 0 9 in
  for i = 0 to 8 do Obj.set_field old_art i (Obj.field (Obj.repr legacy) i) done;
  let old_plan = Obj.new_block 0 3 in
  Obj.set_field old_plan 0 old_art;
  Obj.set_field old_plan 1 (Obj.repr (iplan_of legacy.Olart.prog));
  Obj.set_field old_plan 2 (Obj.repr (wf_prog legacy.Olart.prog));
  (match Olart.plan_read "legacy" (Olart.bin_write old_plan) with
   | Ok plan -> assert (plan.Olart.p_art = legacy)
   | Error error -> failwith error);
  let current = { Olart.p_art = art; p_iplan = iplan_of art.Olart.prog; p_wf = wf_prog art.Olart.prog } in
  (match Olart.plan_read "current" ("OLP3" ^ Olart.bin_write (Obj.repr current)) with
   | Ok plan -> assert (plan = current)
   | Error error -> failwith error);
  (match Olart.bin_read ("OLP3" ^ Olart.bin_write (Obj.repr current)) with
   | _ -> failwith "an old plan reader must reject new input premises"
   | exception Failure _ -> ());
  (* client.plan's writer and reader walk a block's last field (a list's
     tail) in a loop, for ol.js's stack: the bytes are those of the plain
     recursive writer, and a plan with a large state reads back equal. *)
  let rec_write (v : Obj.t) : string =
    let b = Buffer.create 4096 and strings = Hashtbl.create 64 and nstr = ref 0 in
    let rec varint n = if n < 128 then Buffer.add_char b (Char.chr n) else (Buffer.add_char b (Char.chr (n land 127 lor 128)); varint (n lsr 7)) in
    let rec go (o : Obj.t) =
      if Obj.is_int o then begin
        let n : int = Obj.obj o in
        Buffer.add_char b 'i'; varint (if n >= 0 then n lsl 1 else ((-n) lsl 1) - 1)
      end
      else if Obj.tag o = Obj.string_tag then begin
        let s : string = Obj.obj o in
        match Hashtbl.find_opt strings s with
        | Some k -> Buffer.add_char b 'r'; varint k
        | None -> Hashtbl.add strings s !nstr; incr nstr; Buffer.add_char b 's'; varint (String.length s); Buffer.add_string b s
      end
      else begin
        Buffer.add_char b 'b'; varint (Obj.tag o); varint (Obj.size o);
        for i = 0 to Obj.size o - 1 do go (Obj.field o i) done
      end
    in
    go v; Buffer.contents b
  in
  let with_init n = { current with Olart.p_art = { art with Olart.init = List.init n (fun k -> ("item", [ z k; VStr (string_of_int (k mod 97)) ])) } } in
  List.iter (fun p -> assert (rec_write (Obj.repr p) = Olart.bin_write (Obj.repr p))) [ current; with_init 20_000 ];
  (match Olart.plan_read "large" ("OLP3" ^ Olart.bin_write (Obj.repr (with_init 300_000))) with
   | Ok plan -> assert (plan = with_init 300_000)
   | Error error -> failwith error);
  (match Olart.client_sx legacy with
   | Olart.L (_ :: fields) ->
       let old = Olart.L (Olart.A "ol-client-2" :: List.filteri (fun i _ -> i < 11) fields) in
       assert (Olart.sx_client old = legacy)
   | _ -> assert false);
  print_endline "input contracts: syntax, batches, artifacts, output proofs, native admission, and pre-evaluation rejection"
