(** Extract only the dependency validator. Never regenerates oc_core. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From OC Require Import Gir GirDeps.
Extraction Language OCaml.

(* The constructors and their order are those of Gir.ge in oc_core. The
   generated validator consumes that exact type, without a conversion. *)
Extract Inductive ge => "Oc_core.ge"
  [ "Oc_core.XVar" "Oc_core.XGlob" "Oc_core.XConst"
    "Oc_core.XLet0" "Oc_core.XWith" "Oc_core.XIf0" "Oc_core.XTup"
    "Oc_core.XProj" "Oc_core.XInl" "Oc_core.XInr" "Oc_core.XCase"
    "Oc_core.XNil" "Oc_core.XCons" "Oc_core.XFoldR" "Oc_core.XRange"
    "Oc_core.XWhile" "Oc_core.XGLet" "Oc_core.XMatchL" "Oc_core.XPrim"
    "Oc_core.XBail" ].

Set Extraction Output Directory "runtime/gen".
Extraction "girdeps.ml" covers.
