type t = unit
let create (_ : int) (_ : Oc_core.prog) (_ : Oc_core.db) : t option = None
let state (_ : t) : Oc_core.db = assert false
let tick (_ : t) (_ : Oc_core.db) : (t * bool * Oc_core.db) option = assert false
