module C = Oc_core
type t = Interpreted of C.ist | Generated of Terminal_generated.t
let create fuel prog db = match Terminal_generated.create fuel prog db with
  | Some t -> Generated t
  | None -> Interpreted (C.ist_new fuel prog db)
let generated = function Generated _ -> true | Interpreted _ -> false
let state = function
  | Generated t -> Terminal_generated.state t
  | Interpreted t -> t.C.ist_db
(* Return a new state; a draw/peek can discard it without modifying the
   carried state. Failed ticks leave the previous state available too. *)
let tick t inputs = match t with
  | Generated t -> Option.map (fun (t, changed, out) -> Generated t, changed, out)
      (Terminal_generated.tick t inputs)
  | Interpreted old -> Option.map (fun (((t, _), _), out) ->
      Interpreted t, t.C.ist_db != old.C.ist_db, out) (C.ist_tick old inputs)
