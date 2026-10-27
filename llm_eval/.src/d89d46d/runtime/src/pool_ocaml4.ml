(* The serial fallback of pool_ocaml5.ml, for compilers without domains:
   every call runs on the calling thread, in order. *)

type t = unit

let available = false
let create _ = ()
let size () = 1
let recommended () = 1
let run () n f = for i = 0 to n - 1 do f i done
