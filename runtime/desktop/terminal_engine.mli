type t
val create : int -> Oc_core.prog -> Oc_core.db -> t
val generated : t -> bool
val state : t -> Oc_core.db
val tick : t -> Oc_core.db -> (t * bool * Oc_core.db) option
