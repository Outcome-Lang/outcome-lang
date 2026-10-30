(* ol.js: the verified core in the browser, to run a client program.

   `ol` compiles a served client program and proves its properties when it
   checks or starts the server; the page fetches the result (/client.olc, see
   runtime/artifact/olart.ml) and runs it here on the same extracted Rocq code
   the server runs (tick, message codec, replicas), compiled to JavaScript by
   js_of_ocaml. There is no parser, compiler or checker in here: nothing is
   proved again on page load.

     const prog = OL.load(text)            // a compiled client (/client.olc)
     prog.report()                         // what was proved, as text lines
     prog.tick({ dig: [[x, y, z]] })       // one tick; returns { out, send }
     prog.receive(text, inputs)            // a message from the server, as one tick (inputs optional)
     prog.state("known")                   // the rows of a state relation
     prog.reset()                          // a new connection: forget the copies
     prog.inputs()                         // the names of the program's inputs

   A client's copies of shared server state ([shared cell(...)]) are kept
   here by Replica.apply_text: [receive] applies [+cell ...] / [-cell ...]
   messages and returns them as { synced: { cell: { add, del } } } without a
   tick; every tick sees the copy as the input relation [cell].

   Rows leave out the tick id (the first column of every input and output,
   except the page's node, text and attr facts, which have none).
   `send` holds the encoded messages the tick sends to the server, in the
   verified wire format. A client that draws its page with node facts is
   driven by ol-dom.js instead of hand-written page code. *)

open Js_of_ocaml
module C = Oc_core

let fuel = 100_000

(* the page's facts, which have no tick id *)
let page_rels = [ "node"; "text"; "attr" ]

let fail msg =
  Js.Js_error.raise_
    (Js.Js_error.of_error (Js.Unsafe.new_obj Js.error_constr [| Js.Unsafe.inject (Js.string msg) |]))

(* Integers are exact in the core (Zarith, here zarith_stubs_js) and cross to
   JavaScript exactly: as a number when it is a safe integer (|n| < 2^53),
   and as a BigInt otherwise. *)
let safe = Z.of_string "9007199254740991"

let to_js (v : C.value) : Js.Unsafe.any =
  match v with
  | C.VInt z when Z.leq (Z.abs z) safe -> Js.Unsafe.inject (Js.number_of_float (Z.to_float z))
  | C.VInt z -> Js.Unsafe.fun_call (Js.Unsafe.pure_js_expr "BigInt") [| Js.Unsafe.inject (Js.string (Z.to_string z)) |]
  | C.VStr s -> Js.Unsafe.inject (Js.string s)
  | C.VBool b -> Js.Unsafe.inject (Js.bool b)
  | _ -> Js.Unsafe.inject (Js.string "(a structured value)")

(* ... and back: a BigInt, a decimal string, or a number that is a safe
   integer; anything else (1.5, 2^60 as a double, NaN) is refused rather than
   rounded to some other integer *)
let of_js (t : C.ty) (x : Js.Unsafe.any) : C.value =
  match t with
  | C.TInt -> (
      match Js.to_string (Js.typeof x) with
      | "bigint" -> C.VInt (Z.of_string (Js.to_string (Js.Unsafe.meth_call x "toString" [||])))
      | "string" -> (
          match Z.of_string (Js.to_string (Js.Unsafe.coerce x)) with
          | z -> C.VInt z
          | exception _ -> fail "an int from JavaScript must be an integer")
      | _ ->
          let f = Js.float_of_number (Js.Unsafe.coerce x) in
          if Float.is_integer f && Float.abs f <= 9007199254740991. then C.VInt (Z.of_float f)
          else fail "an int from JavaScript must be a safe integer (|n| < 2^53), a BigInt or a decimal string")
  | C.TStr -> C.VStr (Js.to_string (Js.Unsafe.coerce x))
  | C.TBool -> C.VBool (Js.to_bool (Js.Unsafe.coerce x))
  | _ -> fail "only int, str and bool values can come from JavaScript"

let rows_to_js (rows : C.value list list) : Js.Unsafe.any =
  Js.Unsafe.inject
    (Js.array (Array.of_list (List.map (fun vs -> Js.array (Array.of_list (List.map to_js vs))) rows)))

(* [first_rid]: ticks are numbered from the one after it (the playground
   starts past the small ids [init] facts use, as the server's clock does) *)
let make ?(first_rid = 0) (a : Olart.t) =
  let state = ref (C.add_facts a.Olart.init []) in
  let rid = ref first_rid in
  (* the copies of shared server state *)
  let copies = List.map (fun (r, ts) -> (r, ts, ref [])) a.Olart.shared in
  let copy_facts () =
    List.concat_map (fun (r, _, rho) -> List.map (fun vs -> (Olart.intern r, vs)) !rho) copies
  in
  let role r = List.find_map (fun (d : C.reldecl) -> if d.C.rname = r then Some d.C.rrole else None) a.Olart.prog.C.decls in
  (* The [checked] outcomes, as the server checks them (Server.violations):
     a key on the tick's facts of its relation (the next state's, for
     state), and every source fact answered by one of its targets. *)
  let violations d st' =
    (* [d]: all the tick's facts (Partition.tick_d, the same tick: tick_tick_d) *)
    let tick_db r = match role r with Some C.State -> st' | _ -> d in
    List.filter_map
      (fun (r, ks) -> if C.key_check (tick_db r) r ks then None else Some (Printf.sprintf "key %s does not hold: two facts share a key" r))
      a.Olart.keys
    @ List.concat_map
        (fun (src, k, targets) ->
          List.filter_map
            (fun ((r, _) as f : C.fact) ->
              if r <> src || List.exists (fun (t, kt) -> C.answers_check [ f ] (tick_db t) src [ k ] t [ kt ]) targets then None
              else Some (src ^ " fact is not answered"))
            (tick_db src))
        a.Olart.answers
  in
  (* one tick of the verified core on the given facts; a tick that breaks a
     [checked] outcome is refused (an exception naming it), and the state
     stays as it was *)
  let run (facts : C.db) : Js.Unsafe.any =
    match C.tick_d fuel a.Olart.prog !state facts with
    | None -> fail "tick did not reach a fixpoint within the fuel bound"
    | Some (d, (st', out)) ->
        (match violations d st' with
         | [] -> ()
         | errs -> fail ("tick refused (a checked outcome failed, as the server would refuse it): " ^ String.concat "; " errs));
        let changed = st' <> !state in
        state := st';
        let by_rel = Hashtbl.create 8 in
        let sends = ref [] in
        List.iter
          (fun ((r, vs) : C.fact) ->
            let vs = if List.mem r page_rels then vs else match vs with _ :: rest -> rest | [] -> [] in
            if List.mem_assoc r a.Olart.msgs_out then sends := C.encode r vs :: !sends;
            Hashtbl.replace by_rel r (vs :: (try Hashtbl.find by_rel r with Not_found -> [])))
          out;
        let out_obj = Js.Unsafe.obj [||] in
        Hashtbl.iter (fun r rows -> Js.Unsafe.set out_obj (Js.string r) (rows_to_js (List.rev rows))) by_rel;
        Js.Unsafe.obj
          [| ("out", Js.Unsafe.inject out_obj);
             ("send", Js.Unsafe.inject (Js.array (Array.of_list (List.rev_map Js.string !sends))));
             (* the program's own state changed: what it shows next tick may differ *)
             ("changed", Js.Unsafe.inject (Js.bool changed)) |]
  in
  let next_rid () = incr rid; C.VInt (Z.of_int !rid) in
  let inputs_of r (given : Js.Unsafe.any) =
      List.concat_map
        (fun (name, tys) ->
          let rows : Js.Unsafe.any Js.Optdef.t = Js.Unsafe.get given (Js.string name) in
          match Js.Optdef.to_option rows with
          | None -> []
          | Some rows ->
              let rows = Js.to_array (Js.Unsafe.coerce rows) in
              Array.to_list
                (Array.map
                   (fun row ->
                     let row = Array.to_list (Js.to_array (Js.Unsafe.coerce row)) in
                     if List.length row <> List.length tys then
                       fail (Printf.sprintf "%s takes %d values per row" name (List.length tys));
                     (Olart.intern name, r :: List.map2 of_js tys row))
                   rows))
        a.Olart.inputs
  in
  (* every tick has one id: tick(rid), if the program reads it *)
  let tick_fact r = if List.mem_assoc "tick" a.Olart.inputs then [ (Olart.intern "tick", [ r ]) ] else [] in
  let tick (given : Js.Unsafe.any) =
    let r = next_rid () in
    run (tick_fact r @ inputs_of r given @ copy_facts ())
  in
  let synced r sign vs =
    let entry = Js.Unsafe.obj [| (sign, rows_to_js [ vs ]) |] in
    Js.Unsafe.obj
      [| ("out", Js.Unsafe.inject (Js.Unsafe.obj [||]));
         ("send", Js.Unsafe.inject (Js.array [||]));
         ("synced", Js.Unsafe.inject (Js.Unsafe.obj [| (r, Js.Unsafe.inject entry) |])) |]
  in
  let receive (text : Js.js_string Js.t) (given : Js.Unsafe.any Js.Optdef.t) =
    let text = Js.to_string text in
    let sync =
      List.find_map
        (fun (r, ts, rho) ->
          match C.decode [ (C.add_name r, ts); (C.del_name r, ts) ] text with
          | Some (n, vs) ->
              rho := C.apply_text r ts !rho text;
              Some (synced r (if n = C.add_name r then "add" else "del") vs)
          | None -> None)
        copies
    in
    match sync with
    | Some result -> result
    | None -> (
        let r = next_rid () in
        (* the page's inputs of this moment (its clock, storage) come along *)
        let env = tick_fact r @ (match Js.Optdef.to_option given with Some g -> inputs_of r g | None -> []) in
        match C.decode a.Olart.msgs_in text with
        | Some (name, vs) -> run ((Olart.intern name, r :: vs) :: (env @ copy_facts ()))
        | None -> run (env @ copy_facts ()))
  in
  let reset () = List.iter (fun (_, _, rho) -> rho := []) copies in
  let state_of (name : Js.js_string Js.t) =
    let name = Js.to_string name in
    match List.find_opt (fun (r, _, _) -> r = name) copies with
    | Some (_, _, rho) -> rows_to_js !rho
    | None ->
        rows_to_js
          (List.filter_map
             (fun ((r, vs) : C.fact) -> if r = name then Some vs else None)
             !state)
  in
  Js.Unsafe.obj
    [| ("tick", Js.Unsafe.inject (Js.wrap_callback tick));
       (* by its arguments: a callback of two parameters called with one
          (prog.receive(text)) would return its partial application *)
       ("receive",
         Js.Unsafe.inject
           (Js.Unsafe.callback_with_arguments (fun args ->
                receive (Js.Unsafe.coerce (Js.Unsafe.get args 0)) (Js.Unsafe.get args 1))));
       ("state", Js.Unsafe.inject (Js.wrap_callback state_of));
       ("reset", Js.Unsafe.inject (Js.wrap_callback reset));
       ("inputs",
         Js.Unsafe.inject
           (Js.wrap_callback (fun () ->
                Js.array (Array.of_list (List.map (fun (n, _) -> Js.string n) a.Olart.inputs)))));
       ("report",
         Js.Unsafe.inject
           (Js.wrap_callback (fun () -> Js.array (Array.of_list (List.map Js.string a.Olart.report))))) |]

let load (text : Js.js_string Js.t) =
  match Olart.decode (Js.to_string text) with
  | a -> make a
  | exception Olart.Bad msg -> fail ("not a compiled client program: " ^ msg)

let () = Js.export "OL" (Js.Unsafe.obj [| ("load", Js.Unsafe.inject (Js.wrap_callback load)) |])
