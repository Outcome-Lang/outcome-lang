
type ('k, 'v) memo_entry = { inputs : 'k; result : 'v }

val memo_update :
  ('a1 -> 'a1 -> bool) -> ('a2 -> 'a2 -> bool) -> 'a1 -> ('a1, 'a2)
  memo_entry option -> ('a3 -> 'a2) -> (unit -> 'a3) -> ('a1, 'a2) memo_entry
  option

val memo_projected :
  ('a1 -> 'a2 -> 'a3 -> bool) -> ('a4 -> 'a4 -> bool) -> 'a1 -> 'a2 -> ('a3,
  'a4) memo_entry option -> ('a1 -> 'a2 -> 'a3) -> ('a5 -> 'a4) -> (unit ->
  'a5) -> ('a3, 'a4) memo_entry option
