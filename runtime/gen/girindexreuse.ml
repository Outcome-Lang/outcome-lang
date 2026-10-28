
(** val same_keys :
    ('a1 -> 'a1 -> bool) -> int -> (int -> 'a1) -> (int -> 'a1) -> bool **)

let rec same_keys eqkey n old current =
  (fun[@inline always] fO fS n -> if n=0 then (fO[@inlined always]) () else (fS[@inlined always]) (n-1))
    (fun _ -> true)
    (fun k ->
    if eqkey (old k) (current k) then same_keys eqkey k old current else false)
    n

(** val same_array :
    ('a1 -> int -> 'a2) -> ('a2 -> 'a2 -> bool) -> int -> 'a1 -> 'a1 -> bool **)

let rec same_array get eqkey n old current =
  (fun[@inline always] fO fS n -> if n=0 then (fO[@inlined always]) () else (fS[@inlined always]) (n-1))
    (fun _ -> true)
    (fun k ->
    if eqkey (get old k) (get current k)
    then same_array get eqkey k old current
    else false)
    n
