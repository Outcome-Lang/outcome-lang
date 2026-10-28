From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From OC Require Import GirIndexReuse.
Extraction Language OCaml.
(** Same natural-number realization as ExtrOcamlNatInt. The inline hint
    prevents its eliminator callbacks allocating at each scanned key. *)
Extract Inductive nat => "int" [ "0" "(fun x -> x + 1)" ]
  "(fun[@inline always] fO fS n -> if n=0 then (fO[@inlined always]) () else (fS[@inlined always]) (n-1))".
Set Extraction Output Directory "runtime/gen".
Extraction "girindexreuse.ml" same_keys same_array same_selected.
