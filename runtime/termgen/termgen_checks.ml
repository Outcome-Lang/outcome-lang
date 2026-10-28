module C = Oc_core
module T = Olterminal.Terminal_engine
let i n = C.VInt (Z.of_int n)
let s text = C.VStr text
let () =
  let prog, init = if Array.length Sys.argv > 1 then
    let app = Olart.decode_app (In_channel.with_open_bin Sys.argv.(1) In_channel.input_all) in
    let tp = Option.get app.Olart.terminal in tp.Olart.prog, tp.Olart.init
  else
    let file = Filename.concat (Elab.std_dir ()) "term.ol" in
    let p = Elab.compile ~file (In_channel.with_open_bin file In_channel.input_all) in
    p.Elab.prog, p.Elab.init in
  let codec = Option.get (C.genc 100_000 prog) in
  List.iter (fun (kind, program) ->
    if Gir_hook.find kind (Obj.repr program) = None then failwith "terminal native registration mismatch")
    [Gir_hook.Load, codec.C.gk_load; Gir_hook.Step, codec.C.gk_step; Gir_hook.Dump, codec.C.gk_dump];
  let native = ref (T.create 100_000 prog init) in
  if not (T.generated !native) then failwith "terminal engine did not select native code";
  if T.generated (T.create 99_999 prog init) then failwith "fuel mismatch selected native code";
  let custom = { prog with C.decls =
    { C.rname = "custom_input"; rcols = [C.TInt]; rrole = C.Input } :: prog.C.decls } in
  if T.generated (T.create 100_000 custom init) then failwith "unregistered terminal selected native code";
  let other = T.create 100_000 prog init in
  let other_db = T.state other in
  let reference = ref (C.ist_new 100_000 prog init) in
  let rid = ref 0 in
  let tick ?(commit=true) name inputs =
    incr rid;
    let given = List.map (fun (r, vs) -> Olart.intern r, i !rid :: vs) inputs in
    let before = T.state !native in
    let t0 = Girclock.now () in
    let (next, _, out) = Option.get (T.tick !native given) in
    let t1 = Girclock.now () in
    let (((st, _), _), expected) = Option.get (C.ist_tick !reference given) in
    let t2 = Girclock.now () in
    if List.sort compare out <> List.sort compare expected then failwith ("output mismatch: " ^ name);
    let db = T.state next in
    if List.sort compare db <> List.sort compare st.C.ist_db then failwith ("state mismatch: " ^ name);
    if T.state !native <> before then failwith ("previous state mutated: " ^ name);
    if T.state other <> other_db then failwith ("other terminal mutated: " ^ name);
    if commit then (native := next; reference := st);
    Printf.printf "%s native=%.3f ms interpreted=%.3f ms outputs=%d\n%!" name ((t1-.t0)*.1000.) ((t2-.t1)*.1000.) (List.length out)
  in
  tick "size" ["size", [i 100; i 40]];
  tick "data" ["data", [s "\027[2J\027[Hhello\027[31m red\027[0m\r\n"]];
  tick ~commit:false "draw" ["draw", []];
  let stream frame =
    String.concat "" (List.init 35 (fun row ->
      Printf.sprintf "\027[%d;1Hrow %02d frame %02d " (row+1) row frame ^
      String.concat "" (List.init 6 (fun col -> Printf.sprintf "\027[3%dmword%d " ((row+col) mod 7+1) col)) ^ "\027[0m\027[K"))
  in
  for frame = 0 to 2 do
    tick "stream" ["data", [s (stream frame)]];
    tick ~commit:false "screen" ["draw", []]
  done;
  let dense frame = "\027[H" ^ String.concat "" (List.init 45 (fun row ->
    Printf.sprintf "LEFT row %02d frame %02d " row frame ^
    String.concat "" (List.init 6 (fun col -> Printf.sprintf "\027[3%dmword%d " ((row+col) mod 7+1) col)) ^ "\027[0m\027[K\r\n")) in
  tick "backlog (32 frames)" ["data", [s (String.concat "" (List.init 32 dense))]];
  tick ~commit:false "backlog screen" ["draw", []];
  let saved = T.state !native in
  native := T.create 100_000 prog saved;
  reference := C.ist_new 100_000 prog saved;
  tick ~commit:false "restored screen" ["draw", []];
  tick "key" ["key", [s "ArrowUp"; i 0; s ""]];
  tick "modes" ["data", [s "\027[?1049h\027[?1h\027[?2004h"]];
  tick "paste" ["paste", [s "pasted"]];
  tick "wheel" ["wheel", [i 2; i 3; i 4]];
  tick "resize" ["size", [i 60; i 20]];
  tick "draw resized" ["draw", []];
  tick "resume" ["resume", []];
  print_endline "native terminal outputs and saved state agree"
