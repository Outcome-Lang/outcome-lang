
val same_keys :
  ('a1 -> 'a1 -> bool) -> int -> (int -> 'a1) -> (int -> 'a1) -> bool

val same_array :
  ('a1 -> int -> 'a2) -> ('a2 -> 'a2 -> bool) -> int -> 'a1 -> 'a1 -> bool

val same_selected :
  ('a1 -> int -> 'a3) -> ('a2 -> int -> int) -> ('a3 -> 'a3 -> bool) -> int
  -> 'a1 -> 'a1 -> 'a2 -> bool
