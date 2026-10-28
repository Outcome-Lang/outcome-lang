
type ('k, 'v) memo_entry = { inputs : 'k; result : 'v }

(** val memo_update :
    ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a1 -> ('a1, 'a2)
    memo_entry option -> ('a3 -> 'a2) -> (unit -> 'a3) -> ('a1, 'a2)
    memo_entry option **)

let memo_update same_key same_result query previous0 box compute =
  match previous0 with
  | Some old ->
    if same_key query old.inputs
    then previous0
    else let value = box (compute ()) in
         Some { inputs = query; result =
         (if same_result value old.result then old.result else value) }
  | None -> Some { inputs = query; result = (box (compute ())) }

(** val memo_projected :
    ('a1 -> 'a2 -> 'a3 -> bool) -> ('a4 -> 'a4 -> bool) -> 'a1 -> 'a2 ->
    ('a3, 'a4) memo_entry option -> ('a1 -> 'a2 -> 'a3) -> ('a5 -> 'a4) ->
    (unit -> 'a5) -> ('a3, 'a4) memo_entry option **)

let memo_projected same_key same_result context query previous0 capture box compute =
  match previous0 with
  | Some old ->
    if same_key context query old.inputs
    then previous0
    else let key = capture context query in
         let value = box (compute ()) in
         Some { inputs = key; result =
         (if same_result value old.result then old.result else value) }
  | None ->
    let key = capture context query in
    Some { inputs = key; result = (box (compute ())) }

type ('k, 'v) memo_bank = { recent : ('k, 'v) memo_entry option;
                            previous : ('k, 'v) memo_entry option }

(** val memo_matches :
    ('a1 -> 'a2 -> 'a3 -> bool) -> 'a1 -> 'a2 -> ('a3, 'a4) memo_entry option
    -> bool **)

let memo_matches same_key context query = function
| Some e0 -> same_key context query e0.inputs
| None -> false

(** val memo_bank_update :
    ('a1 -> 'a2 -> 'a3 -> bool) -> ('a4 -> 'a4 -> bool) -> 'a1 -> 'a2 ->
    ('a3, 'a4) memo_bank -> ('a1 -> 'a2 -> 'a3) -> ('a5 -> 'a4) -> (unit ->
    'a5) -> ('a3, 'a4) memo_bank **)

let memo_bank_update same_key same_result context query old capture box compute =
  if memo_matches same_key context query old.recent
  then old
  else if memo_matches same_key context query old.previous
       then { recent = old.previous; previous = old.recent }
       else { recent =
              (memo_projected (fun _ _ _ -> false) same_result context query
                old.recent capture box compute);
              previous = old.recent }

(** val memo_bank_refresh :
    ('a1 -> 'a2 -> 'a3 -> bool) -> ('a4 -> 'a4 -> bool) -> ('a1 -> 'a2 -> 'a3
    -> bool) -> 'a1 -> 'a2 -> ('a3, 'a4) memo_bank -> ('a1 -> 'a2 -> 'a3) ->
    ('a5 -> 'a4) -> (unit -> 'a5) -> ('a3, 'a4) memo_bank **)

let memo_bank_refresh same_key same_result same_representative context query old capture box compute =
  let next =
    memo_bank_update same_key same_result context query old capture box
      compute
  in
  (match next.recent with
   | Some e ->
     if same_representative context query e.inputs
     then next
     else { recent = (Some { inputs = (capture context query); result =
            e.result }); previous = next.previous }
   | None -> next)
