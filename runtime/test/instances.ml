(* Identical programs deliberately share names AND compiled IR. Their Wasm
   stores, SQLite files, quotas and failures must nevertheless stay independent. *)
open Oc_core
module I = Olc.Instance
let require b m = if not b then failwith m
let src = {|
always counter(n) => n >= 0 && n <= 1000.
input request(rid: int, method: str, path: str)
state counter(n: int) { key (). keep. init (0). }
output observed(rid: int, n: int) { key rid. }
update counter(n + 1) :- counter(n), request(_, "POST", "/increment"), n < 1000.
observed(r, n) :- request(r, _, _), counter(n).
|}
let z n = VInt (Zint.z_of_int n)
let event r n = ["tick",[z r]; "request",[z r; VStr (if n=0 then "GET" else "POST"); VStr (if n=0 then "/" else "/increment")]]
let run instance n =
  let tick method_ = let r = I.next_rid instance in
    match I.tick instance ~rid:r (event r method_) with Ok out -> out | Error e -> failwith e in
  let result = tick 0 in
  for _=1 to n do ignore (tick 1) done;
  result
let value = function ["observed",[_;VInt n]] -> Zint.int_of_z n | _ -> failwith "wrong output"
let () =
  Elab.sandbox := true;
  let p = Elab.compile ~file:"instances.ol" src in
  let limits = { Olc.Server.in_facts=8; st_facts=4; width=0; vsize=128; int_max=9007199254740991; name=0 } in
  let original = Olc.Server.prepare_sandbox p limits 1_000_000_000_000 in
  let data = Olc.Server.save_sandbox original in
  let data = Marshal.from_string (Marshal.to_string data []) 0 in
  let restored = Olc.Server.restore_sandbox p data in
  for symbol=0 to an_n original.sb_cp + 32 do
    require (Big_int_Z.eq_big_int (original.sb_sg symbol) (restored.sb_sg symbol)) "cached sandbox symbol changed"
  done;
  require (Big_int_Z.eq_big_int original.sb_w restored.sb_w) "cached tick bound changed";
  let make ?db_path n =
    let initialize () = match Girwasm.register_server ~sandbox:true p.prog max_int with Ok () -> () | Error e -> failwith e in
    I.create ~initialize ?db_path ~admitted_bounds:restored ~identity:{tenant="tenant-" ^ string_of_int n; deployment=string_of_int n}
      ~limits ~tick_limit:1_000_000_000_000 p in
  let all = Array.init 24 make in
  for round = 0 to 3 do
    Array.iteri (fun n instance -> require (value (run instance (n+1)) = round * (n+1)) "cross-instance state leak") all
  done;
  (* Refuse an input before evaluation without harming a neighbour. *)
  let r = I.next_rid all.(0) in
  require (Result.is_error (I.tick all.(0) ~rid:r ["request",[z r;VStr "GET";VStr(String.make 300 'x')]])) "input quota ignored";
  require (value (run all.(1) 0) = 8) "neighbour changed after rejected input";
  I.close all.(0);
  require (Result.is_error (I.tick all.(0) ~rid:r (event r 0))) "closed instance ran";
  require (value (run all.(2) 0) = 12) "neighbour failed after close";
  let q = Elab.compile ~file:"instance-quota.ol" {|
input request(rid: int, method: str, path: str)
state rows(id: int) { key id. keep. limit 1. }
output observation(id: int)
add rows(r) :- request(r, "POST", _).
observation(r) :- rows(r).
|} in
  let initialize () = match Girwasm.register_server ~sandbox:true q.prog max_int with Ok () -> () | Error e -> failwith e in
  (* A hosted request passes the same limits as ol run's, and its form type
     is read in any case. *)
  let forms = Elab.compile ~file:"instance-forms.ol" {|
input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
output observation(id: int)
observation(r) :- request(r, _, _), form(r, "k", "v").
|} in
  let init_forms () = match Girwasm.register_server ~sandbox:true forms.prog max_int with Ok () -> () | Error e -> failwith e in
  let hosted = I.create ~initialize:init_forms ~identity:{tenant="forms";deployment="forms"} ~limits ~tick_limit:1_000_000_000_000 forms in
  let post n = EvHttp (Zint.z_of_int 1, Zint.z_of_int 0, "POST", "/", "Application/X-WWW-Form-Urlencoded; charset=UTF-8",
    String.concat "&" (List.init n (fun _ -> "k=v")), [], "") in
  require (I.refused (post 2000) = None && List.mem_assoc "form" (I.event_inputs hosted (post 2000))) "a hosted form was not read";
  require (match I.refused (post 2001) with Some (413, _) -> true | _ -> false) "a hosted request past the field limit was not refused";
  require (I.event_inputs hosted (post 2001) = []) "a hosted request past the field limit gave facts";
  I.close hosted;
  let limited = I.create ~initialize ~identity:{tenant="quota";deployment="quota"} ~limits ~tick_limit:1_000_000_000_000 q in
  let tick () = let r=I.next_rid limited in I.tick limited ~rid:r (event r 1) in
  require (Result.is_ok (tick ())) "first bounded state insert failed";
  let overflow = tick () in
  require (Result.is_error overflow && I.stopped limited)
    ("state quota did not stop the instance: " ^ (match overflow with Ok _ -> "committed" | Error e -> e));
  require (value (run all.(3) 0) = 16) "quota failure affected a neighbour";
  (* Every hook failure used to recover through a reference evaluator. A
     compiled-only instance must stop, even though this program is valid. *)
  let codec = Option.get (genh_checked max_int p.prog) in
  let failing initialize = I.create ~initialize ~identity:{tenant="failure";deployment="failure"}
    ~limits ~tick_limit:1_000_000_000_000 p in
  let must_stop instance label =
    let r = I.next_rid instance in
    require (Result.is_error (I.tick instance ~rid:r (event r 1)) && I.stopped instance) label;
    require (Result.is_error (I.tick instance ~rid:(r+1) (event (r+1) 0))) "failed instance resumed";
    require (value (run all.(3) 0) = 16) "Wasm failure affected a neighbour" in
  must_stop (failing (fun () -> ())) "missing compiled module ran the interpreter";
  List.iter (fun kind ->
    let initialize () =
      (match Girwasm.register_server ~sandbox:true p.prog max_int with Ok () -> () | Error e -> failwith e);
      let program = if kind=Gir_hook.Load then codec.gk_load else codec.gk_step in
      Gir_hook.register kind (Obj.repr program) (fun _ -> Obj.repr None) in
    must_stop (failing initialize) "failed Wasm load/step fell back to the evaluator")
    [Gir_hook.Load; Gir_hook.Step];
  (* A real Wasm arithmetic trap: the exact-integer interpreter would
     successfully produce the result, so fallback would make this test fail. *)
  let overflow_program = Elab.compile ~file:"instance-overflow.ol" (src ^ {|
output overflow(rid: int, n: int)
overflow(r, 4611686018427387903 + r) :- request(r, "GET", "/overflow").
|}) in
  let initialize () = match Girwasm.register_server ~sandbox:true overflow_program.prog max_int with
    | Ok () -> () | Error e -> failwith e in
  let overflow = I.create ~initialize ~identity:{tenant="overflow";deployment="overflow"}
    ~limits ~tick_limit:1_000_000_000_000 overflow_program in
  let r = I.next_rid overflow in
  require (Result.is_error (I.tick overflow ~rid:r ["tick",[z r]; "request",[z r;VStr "GET";VStr "/overflow"]])
    && I.stopped overflow) "integer trap recovered through the reference evaluator";
  require (value (run all.(3) 0) = 16) "integer trap affected a neighbour";
  Array.iter I.close all;
  let path = Filename.temp_file "ol-instance-" ".sqlite" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let a = make ~db_path:path 40 in
    ignore (run a 9); I.close a;
    let b = make ~db_path:path 40 in
    require (value (run b 0) = 9) "private persistence did not survive eviction";
    I.close b;
    (* Upgrade schema on wake: Instance.create must invoke Server.migrate automatically. *)
    let src_v2 = {|
always counter(n, _) => n >= 0 && n <= 1000.
always old_counter(n) => n >= 0 && n <= 1000.
input request(rid: int, method: str, path: str)
input old_counter(n: int) from stored counter
key old_counter().
state counter(n: int, tag: str) { key (). }
output observed(rid: int, n: int) { key rid. }
next counter(n, "migrated") :- old_counter(n).
next counter(n, tag) :- counter(n, tag), not old_counter(_).
observed(r, n) :- request(r, _, _), counter(n, _).
|} in
    let p_v2 = Elab.compile ~file:"instances_v2.ol" src_v2 in
    let init_v2 () = match Girwasm.register_server ~sandbox:true p_v2.prog max_int with Ok () -> () | Error e -> failwith e in
    let migrated = I.create ~initialize:init_v2 ~db_path:path
      ~identity:{tenant="tenant-40";deployment="v2"}
      ~limits ~tick_limit:1_000_000_000_000 p_v2 in
    require (value (run migrated 0) = 9) "Instance.create did not migrate stored state on wake";
    I.close migrated;
    I.close migrated;
    (* a wake that is refused leaves the database free, in this process and for others *)
    (match I.create ~initialize:(fun () -> failwith "no module") ~db_path:path
       ~identity:{tenant="tenant-40";deployment="v2"} ~limits ~tick_limit:1_000_000_000_000 p_v2 with
     | _ -> failwith "an instance without its module"
     | exception Failure _ -> ());
    require (Hashtbl.length Olc.Storage.locks = 0) "a refused or closed instance kept its database locked";
    if Sys.os_type <> "Win32" then
      match Unix.fork () with
      | 0 -> (* only the database: a forked child has no timer for Wasm calls, which refuse to run *)
          (match Olc.Storage.open_db path p_v2 with
           | s, _, _, _ -> Olc.Storage.close s; Unix._exit 0
           | exception _ -> Unix._exit 1)
      | pid -> require (snd (Unix.waitpid [] pid) = Unix.WEXITED 0) "another process could not open a closed instance's database");
  let path = Filename.temp_file "ol-instance-trap-" ".sqlite" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let initialize () =
      (match Girwasm.register_server ~sandbox:true p.prog max_int with Ok () -> () | Error e -> failwith e);
      let native = Option.get (Gir_hook.lookup Gir_hook.Step (Obj.repr codec.gk_step)) in
      Gir_hook.register Gir_hook.Step (Obj.repr codec.gk_step) (fun args ->
        ignore (native args); Obj.repr None) in
    let instance = I.create ~initialize ~db_path:path ~identity:{tenant="rollback";deployment="rollback"}
      ~limits ~tick_limit:1_000_000_000_000 p in
    let r = I.next_rid instance in
    require (Result.is_error (I.tick instance ~rid:r (event r 1)) && I.stopped instance)
      "failure after Wasm mutation committed";
    let restored = make ~db_path:path 50 in
    require (value (run restored 0) = 0) "partial Wasm mutation reached durable state";
    I.close restored);
  (* No missing hook or interpreter-owned table may enter the GIR reference
     implementation, including after an exception unwinds a strict scope. *)
  let called = ref false in
  let reference () = called := true; Obj.repr None in
  let key = Obj.repr "unregistered" in
  Gir_hook.with_compiled_only (fun () ->
    ignore (Gir_hook.load key key reference);
    ignore (Gir_hook.step key key [] reference);
    ignore (Gir_hook.dump key [] reference);
    ignore (Gir_hook.step key key [Obj.repr 42] reference);
    ignore (Gir_hook.dump key [Obj.repr 42] reference));
  require (not !called) "compiled-only hook called GIR interpreter";
  (try Gir_hook.with_compiled_only (fun () -> failwith "scope test") with Failure _ -> ());
  ignore (Gir_hook.load key key reference);
  require !called "compiled-only scope leaked into reference tests";
  (* Two contexts with equal IR must restore even when a callback raises. *)
  let a = Gir_hook.context () and b = Gir_hook.context () in
  let key = Obj.repr "same" in
  Gir_hook.with_context a (fun () -> Gir_hook.register Gir_hook.Exec key (fun _ -> Obj.repr 1));
  Gir_hook.with_context b (fun () -> Gir_hook.register Gir_hook.Exec key (fun _ -> Obj.repr 2));
  (try Gir_hook.with_context b (fun () -> failwith "test") with Failure _ -> ());
  Gir_hook.with_context a (fun () -> Gir_hook.with_compiled_only (fun () ->
    require ((Obj.obj ((Option.get (Gir_hook.find Gir_hook.Exec key)) key) : int) = 1) "hook context escaped"));
  print_endline "instances: 24 Wasm-only programs, isolation, quotas, persistence, trapped/missing code, no reference fallback and exception-safe bindings passed"
