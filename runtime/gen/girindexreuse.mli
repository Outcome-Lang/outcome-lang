
val same_keys :
  ('a1 -> 'a1 -> bool) -> int -> (int -> 'a1) -> (int -> 'a1) -> bool

val same_array :
  ('a1 -> int -> 'a2) -> ('a2 -> 'a2 -> bool) -> int -> 'a1 -> 'a1 -> bool
