(** Untrusted linear integer arithmetic solver (exact rational Simplex with
    Bland's rule + Chvatal-Gomory integer cuts + branch-and-bound).
    Every UNSAT result carries a compact certificate checked in linear time
    by the Rocq-verified [Props.lia_cert_ok]. Soundness does not depend on
    this module. *)

type cert =
  | Farkas of (int * Z.t) list
  | Cut of (int * Z.t) list * Z.t * cert
  | Split of int * Z.t * cert * cert

type result =
  | Unsat of cert
  | Sat
  | Unknown

(** [solve nvars cs] checks whether there exists an integer assignment
    [x_0, ..., x_{nvars-1} in Z] satisfying [0 <= sum (k * x_v) + c] for every
    [(terms, c)] in [cs]. *)
val solve : int -> ((int * Z.t) list * Z.t) list -> result
