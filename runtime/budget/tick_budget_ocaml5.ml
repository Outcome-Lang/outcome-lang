(* The evaluation budget left on this domain (see ol_budget.ml). *)
let key = Domain.DLS.new_key (fun () -> ref max_int)
let cell () = Domain.DLS.get key
