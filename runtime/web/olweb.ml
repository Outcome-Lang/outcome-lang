(* ol.js: the verified core in the browser.

   This is the same extracted Rocq code the server runs (checker, tick,
   property checker, message codec), compiled to JavaScript by js_of_ocaml,
   with the language's parser and elaborator. A page loads a client program,
   which is compiled and checked here exactly as `ol check` does, and then
   drives it:

     const prog = OL.compile(source)       // throws an Error with the message
     prog.report()                         // what was proved, as text lines
     prog.tick({ dig: [[x, y, z]] })       // one tick; returns { out, send }
     prog.receive(text)                    // a message from the server, as one tick
     prog.state("known")                   // the rows of a state relation
     prog.reset()                          // a new connection: forget the copies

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

let to_js (v : C.value) : Js.Unsafe.any =
  match v with
  (* through floats: exact up to 2^53, and ints are only 31 bits here *)
  | C.VInt z -> Js.Unsafe.inject (Js.number_of_float (Z.to_float z))
  | C.VStr s -> Js.Unsafe.inject (Js.string s)
  | C.VBool b -> Js.Unsafe.inject (Js.bool b)
  | v -> Js.Unsafe.inject (Js.string (Zint.show_value v))

let of_js (t : Ast.sty) (x : Js.Unsafe.any) : C.value =
  match t with
  | Ast.TyInt -> C.VInt (Z.of_float (Float.round (Js.float_of_number (Js.Unsafe.coerce x))))
  | Ast.TyStr -> C.VStr (Js.to_string (Js.Unsafe.coerce x))
  | Ast.TyBool -> C.VBool (Js.to_bool (Js.Unsafe.coerce x))
  | _ -> failwith "only int, str and bool values can come from JavaScript"

let rows_to_js (rows : C.value list list) : Js.Unsafe.any =
  Js.Unsafe.inject
    (Js.array (Array.of_list (List.map (fun vs -> Js.array (Array.of_list (List.map to_js vs))) rows)))

let fail msg =
  Js.Js_error.raise_
    (Js.Js_error.of_error (Js.Unsafe.new_obj Js.error_constr [| Js.Unsafe.inject (Js.string msg) |]))

let report (p : Elab.program) : string list =
  [ Printf.sprintf "%d relations, %d rules; verified checker accepted" (List.length p.Elab.rels) p.Elab.nrules ]
  @ List.map
      (fun ((d : Ast.prop_decl), n) ->
        Printf.sprintf "proved: %s (%d rule%s)" d.ptext n (if n = 1 then "" else "s"))
      p.Elab.prop_report
  @ List.map
      (fun ((d : Ast.prop_decl), _) -> "from the server's proved properties (checked by ol check): " ^ d.ptext)
      p.Elab.imports

let make (p : Elab.program) =
  let state = ref (C.add_facts p.Elab.init []) in
  let rid = ref 0 in
  let inputs =
    List.filter
      (fun (n, ri) -> ri.Elab.role = Ast.RInput && not (List.mem_assoc n p.Elab.shared))
      p.Elab.rels
  in
  (* the copies of shared server state *)
  let copies = List.map (fun (r, ts) -> (r, ts, ref [])) p.Elab.shared in
  let copy_facts () =
    List.concat_map (fun (r, _, rho) -> List.map (fun vs -> (Lexer.intern r, vs)) !rho) copies
  in
  (* one tick of the verified core on the given facts *)
  let run (facts : C.db) : Js.Unsafe.any =
    match C.tick fuel p.Elab.prog !state facts with
    | None -> fail "tick did not reach a fixpoint within the fuel bound"
    | Some (st', out) ->
        state := st';
        let by_rel = Hashtbl.create 8 in
        let sends = ref [] in
        List.iter
          (fun ((r, vs) : C.fact) ->
            (* the page's facts (node, text, attr) have no tick id to leave out *)
            let vs = if List.mem_assoc r Elab.dom_rels then vs else match vs with _ :: rest -> rest | [] -> [] in
            if List.mem_assoc r p.Elab.msgs_out then sends := C.encode r vs :: !sends;
            Hashtbl.replace by_rel r (vs :: (try Hashtbl.find by_rel r with Not_found -> [])))
          out;
        let out_obj = Js.Unsafe.obj [||] in
        Hashtbl.iter (fun r rows -> Js.Unsafe.set out_obj (Js.string r) (rows_to_js (List.rev rows))) by_rel;
        Js.Unsafe.obj
          [| ("out", Js.Unsafe.inject out_obj);
             ("send", Js.Unsafe.inject (Js.array (Array.of_list (List.rev_map Js.string !sends)))) |]
  in
  let next_rid () = incr rid; C.VInt (Zint.z_of_int !rid) in
  let tick (given : Js.Unsafe.any) =
    let r = next_rid () in
    let facts =
      List.concat_map
        (fun (name, (ri : Elab.rel_info)) ->
          let rows : Js.Unsafe.any Js.Optdef.t = Js.Unsafe.get given (Js.string name) in
          match Js.Optdef.to_option rows with
          | None -> []
          | Some rows ->
              let rows = Js.to_array (Js.Unsafe.coerce rows) in
              Array.to_list
                (Array.map
                   (fun row ->
                     let row = Array.to_list (Js.to_array (Js.Unsafe.coerce row)) in
                     let tys = List.map snd (List.tl ri.Elab.cols) in
                     if List.length row <> List.length tys then
                       fail (Printf.sprintf "%s takes %d values per row" name (List.length tys));
                     (Lexer.intern name, r :: List.map2 of_js tys row))
                   rows))
        inputs
    in
    run (facts @ copy_facts ())
  in
  let synced r sign vs =
    let entry = Js.Unsafe.obj [| (sign, rows_to_js [ vs ]) |] in
    Js.Unsafe.obj
      [| ("out", Js.Unsafe.inject (Js.Unsafe.obj [||]));
         ("send", Js.Unsafe.inject (Js.array [||]));
         ("synced", Js.Unsafe.inject (Js.Unsafe.obj [| (r, Js.Unsafe.inject entry) |])) |]
  in
  let receive (text : Js.js_string Js.t) =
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
        match C.decode p.Elab.msgs_in text with
        | Some (name, vs) -> run ((Lexer.intern name, r :: vs) :: copy_facts ())
        | None -> run (copy_facts ()))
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
       ("receive", Js.Unsafe.inject (Js.wrap_callback receive));
       ("state", Js.Unsafe.inject (Js.wrap_callback state_of));
       ("reset", Js.Unsafe.inject (Js.wrap_callback reset));
       ("report",
         Js.Unsafe.inject
           (Js.wrap_callback (fun () -> Js.array (Array.of_list (List.map Js.string (report p)))))) |]

let compile (src : Js.js_string Js.t) =
  match Elab.compile (Js.to_string src) with
  | p -> make p
  | exception Ast.Error (pos, msg) -> fail (Printf.sprintf "%s: %s" (Ast.show_pos pos) msg)

let () =
  Js.export "OL" (Js.Unsafe.obj [| ("compile", Js.Unsafe.inject (Js.wrap_callback compile)) |])
