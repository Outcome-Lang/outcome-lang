
type ('k, 'v) memo_entry = { inputs : 'k; result : 'v }

(** val memo_update :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a1 -> ('a1, 'a2)
    memo_entry option -> ('a3 -> 'a2) -> (unit -> 'a3) -> ('a1, 'a2)
    memo_entry option **)

let memo_update same_key same_result query previous box compute =
  match previous with
  | Some old ->
    if same_key query old.inputs
    then previous
    else let value = box (compute ()) in
         Some { inputs = query; result =
         (if same_result value old.result then old.result else value) }
  | None -> Some { inputs = query; result = (box (compute ())) }
