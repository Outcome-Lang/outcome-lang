(* The playground: compile, check and run OL programs in the browser.

   ol.js (web/olweb.ml) runs programs `ol` compiled and proved elsewhere and
   has no compiler in it. This has all of it: the same parser, compiler and
   verified checkers `ol check` runs, then the same run (olweb's [make]) on
   the result. Nothing is sent anywhere.

     OLPlay.addFile(path, text)  // a module programs can `use` (std/... too)
     OLPlay.check(src)           // { ok, errors: [{line, col, msg}], report: [...],
                                 //   rels: [{name, role, cols, message}], printed: [...] }
     OLPlay.load(src)            // the same, and when ok, prog: as OL.load's

   Proofs run under step budgets only (as `ol check --deterministic`): there
   are no timers to interrupt them here, and the answer is the same on every
   machine. *)

open Js_of_ocaml

let std = "/static/std"

(* everything the compiler prints while it works (gave-up notes, warnings) *)
let printed = Buffer.create 256

let () =
  Elab.proof_secs := 0.;
  Liveness.no_cpu_limit := true;
  Elab.std_path := Some std;
  Sys_js.set_channel_flusher stderr (Buffer.add_string printed);
  Sys_js.set_channel_flusher stdout (Buffer.add_string printed)

let add_file (path : Js.js_string Js.t) (text : Js.js_string Js.t) =
  let path = Js.to_string path in
  let path = if String.length path > 4 && String.sub path 0 4 = "std/" then std ^ String.sub path 3 (String.length path - 3) else path in
  let path = if Filename.is_relative path then "/static/" ^ path else path in
  try Sys_js.update_file ~name:path ~content:(Js.to_string text)
  with _ -> Sys_js.create_file ~name:path ~content:(Js.to_string text)

(* what was proved, as `ol check` says it (bin/ol.ml summary), shortened *)
let report (p : Elab.program) : string list =
  let lines = ref [] in
  let say s = lines := s :: !lines in
  say
    (Printf.sprintf "ok: %d relations, %d rules in %d strata (+%d next rules); verified checker accepted"
       (List.length p.Elab.rels) p.Elab.nrules
       (List.length p.Elab.prog.Oc_core.strata)
       (List.length p.Elab.prog.Oc_core.next_rules));
  let props title l =
    if l <> [] then begin
      say title;
      List.iter
        (fun ((d : Ast.prop_decl), n) ->
          say (Printf.sprintf "  %-4d %s   (%d rule%s)" d.ppos.line d.ptext n (if n = 1 then "" else "s")))
        l
    end
  in
  let block title l = if l <> [] then (say title; List.iter (fun l -> say ("  " ^ l)) l) in
  block "input contracts (validated before evaluation):"
    (List.map (fun (d : Ast.prop_decl) -> d.ptext) p.Elab.input_report
     @ List.map (fun (r, _) -> "checked input key " ^ r) p.Elab.input_keys);
  block "inferred of views, and proved:" p.Elab.inferred;
  props "proved for every run:" p.Elab.prop_report;
  List.iter say p.Elab.part_report;
  List.iter say p.Elab.cold_report;
  block "keys and answers:" p.Elab.keys_report;
  block "proved to happen:" p.Elab.live_report;
  props "proved across ticks (each new state, against the tick that made it):" p.Elab.next_report;
  let n = List.length p.Elab.keys + List.length p.Elab.answers in
  if n > 0 then
    say
      (Printf.sprintf "WARNING: %d outcome%s NOT proved; checked on every tick instead, where a failure rolls the tick back" n
         (if n = 1 then "" else "s"));
  List.iter (fun l -> say ("WARNING: " ^ l)) p.Elab.div_report;
  List.iter (fun (u, l) -> if u then say ("WARNING: not declared: " ^ l)) p.Elab.requirements;
  List.rev !lines

(* the program as ol.js runs it (Server.client_artifact, for any program) *)
let artifact (c : Elab.program) : Olart.t =
  let inputs =
    List.filter_map
      (fun (n, (ri : Elab.rel_info)) ->
        if ri.Elab.role = Ast.RInput && not (List.mem_assoc n c.Elab.shared) then
          Some (n, List.map (fun (_, t) -> Elab.core_ty t) (List.tl ri.Elab.cols))
        else None)
      c.Elab.rels
  in
  { Olart.prog = c.Elab.prog; init = c.Elab.init; inputs; shared = c.Elab.shared; msgs_in = c.Elab.msgs_in;
    msgs_out = c.Elab.msgs_out; report = []; keys = c.Elab.keys; answers = c.Elab.answers;
    input_contracts = c.Elab.input_contracts; input_keys = c.Elab.input_keys }

let strs l = Js.Unsafe.inject (Js.array (Array.of_list (List.map Js.string l)))

(* the program's relations, for a page to label what a tick gives *)
let rels (p : Elab.program) =
  let role = function Ast.RInput -> "input" | Ast.RState -> "state" | Ast.RView -> "view" | Ast.ROutput -> "output" in
  Js.Unsafe.inject
    (Js.array
       (Array.of_list
          (List.map
             (fun (n, (ri : Elab.rel_info)) ->
               Js.Unsafe.obj
                 [| ("name", Js.Unsafe.inject (Js.string n));
                    ("role", Js.Unsafe.inject (Js.string (role ri.Elab.role)));
                    ("cols", strs (List.map fst ri.Elab.cols));
                    (* a message: the platform gives at most one a tick *)
                    ("message", Js.Unsafe.inject (Js.bool (List.mem_assoc n p.Elab.msgs_in))) |])
             p.Elab.rels)))

let error_obj line col msg =
  Js.Unsafe.obj
    [| ("line", Js.Unsafe.inject line); ("col", Js.Unsafe.inject col); ("msg", Js.Unsafe.inject (Js.string msg)) |]

let compile ~run (src : Js.js_string Js.t) =
  Buffer.clear printed;
  let file = "/static/main.ol" in
  let result =
    match Elab.compile ~file ~browser:true (Js.to_string src) with
    | p ->
        let prog = if run then [ ("prog", Js.Unsafe.inject (Olweb.make ~first_rid:100 ~input_keys:p.Elab.core_spec.cs_input_keys (artifact p))) ] else [] in
        Array.of_list
          ([ ("ok", Js.Unsafe.inject Js._true);
             ("errors", Js.Unsafe.inject (Js.array [||]));
             ("report", strs (report p));
             ("rels", rels p) ]
          @ prog)
    | exception Ast.Error (p, msg) ->
        let where = match Ast.file_of p with Some _ -> Ast.show_pos p ^ ": " | None -> "" in
        let line, col = if Ast.file_of p = None then (p.Ast.line, p.Ast.col) else (0, 0) in
        [| ("ok", Js.Unsafe.inject Js._false);
           ("errors", Js.Unsafe.inject (Js.array [| error_obj line col (where ^ Ast.readable msg) |]));
           ("report", strs []) |]
    | exception (Stack_overflow | Out_of_memory) ->
        [| ("ok", Js.Unsafe.inject Js._false);
           ("errors", Js.Unsafe.inject (Js.array [| error_obj 0 0 "the compiler ran out of memory or stack" |]));
           ("report", strs []) |]
  in
  flush stdout;
  flush stderr;
  let printed = String.split_on_char '\n' (Buffer.contents printed) |> List.filter (( <> ) "") in
  Js.Unsafe.obj (Array.append result [| ("printed", strs printed) |])

let () =
  Js.export "OLPlay"
    (Js.Unsafe.obj
       [| ("addFile", Js.Unsafe.inject (Js.wrap_callback add_file));
          ("check", Js.Unsafe.inject (Js.wrap_callback (compile ~run:false)));
          ("load", Js.Unsafe.inject (Js.wrap_callback (compile ~run:true))) |])
