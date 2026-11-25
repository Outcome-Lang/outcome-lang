(* The server and the Wasm registrar must select the same code and carried
   schemas. Blog has both a count store and an ordered page. *)
open Olc
module C = Oc_core

let vi i = C.VInt (Zint.z_of_int i)
let vs s = C.VStr s

let () =
  if not Wasmrt.available then print_endline "wasm_delta_select: Wasmtime unavailable, skipped"
  else begin
    let file = Sys.argv.(1) in
    let p = Elab.compile ~file (In_channel.with_open_bin file In_channel.input_all) in
    (match Girwasm.register_server p.Elab.prog (Server.fuel ()) with
     | Error reason -> failwith reason
     | Ok () -> ());
    let st = Server.load_state p ~db_path:None in
    let expected = match Sys.argv.(2) with
      | "KAK" -> C.KAK | "KA" -> C.KA | "KK" -> C.KK | "KD" -> C.KD
      | name -> failwith ("unknown server kind " ^ name) in
    if Server.Cur.gen st.Server.cur <> Some expected then
      failwith ("server did not select " ^ Sys.argv.(2));
    let events = [
      "publish", [vi 1; vi 17; vi 7; vi 30; vs "hello"];
      "author", [vi 2; vi 7];
      "page", [vi 3; vi 0];
      "retract", [vi 4; vi 17];
      "author", [vi 5; vi 7];
      "page", [vi 6; vi 0]
    ] in
    List.iter (fun fact -> match Server.run_tick st [fact] with
      | Server.Committed _ -> ()
      | Server.Failed reason -> failwith reason) events;
    if !Server.Cur.gen_ticks <> List.length events || !Server.gen_checked <> List.length events then
      failwith "expected every tick to run through Wasm and agree with the interpreter"
  end
