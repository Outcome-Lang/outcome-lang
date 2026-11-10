(* One retained page per window. This is trusted host glue, not a theorem
   about the browser: only pages independent of every Input relation may
   reuse a derivation when the program and state are unchanged. Next-state
   rules are deliberately not dependencies of the current page. *)
module C = Oc_core

let relations = [ "node"; "text"; "attr" ]
let page out = C.norm (List.filter (fun (r, _) -> List.mem r relations) out)

let state_only (p : C.prog) =
  let rules = List.concat p.C.strata in
  let seen = Hashtbl.create 32 in
  let rec visit r =
    if Hashtbl.mem seen r then true
    else begin
      Hashtbl.add seen r ();
      match List.find_opt (fun d -> d.C.rname = r) p.C.decls with
      | None -> false
      | Some d when d.C.rrole = C.Input -> false
      | Some _ -> List.for_all (fun rule ->
          rule.C.head <> r || List.for_all visit (C.body_rels rule.C.body)) rules
    end
  in
  List.for_all visit relations

type t = {
  mutable policy : (C.prog * bool) option;
  mutable saved : (C.prog * C.db * C.db) option;
}

let create () = { policy = None; saved = None }
let clear t = t.policy <- None; t.saved <- None

let resolve ?(check = false) t ~prog ~state ~compute =
  let reusable = match t.policy with
    | Some (p, yes) when p == prog -> yes
    | _ -> let yes = state_only prog in t.policy <- Some (prog, yes); yes in
  match t.saved with
  | Some (p, s, out) when reusable && p == prog && (s == state || C.db_eqb s state) ->
      if check then begin
        match compute () with
        | Some actual when C.db_eqb out (page actual) -> ()
        | _ -> failwith "page cache invariant: unchanged program/state produced a different page"
      end;
      Some out
  | _ ->
      t.saved <- None;
      match compute () with
      | None -> None
      | Some out ->
          let out = page out in
          if reusable then t.saved <- Some (prog, state, out);
          Some out
