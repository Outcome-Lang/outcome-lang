From Stdlib Require Import Extraction ExtrOcamlBasic.
From OC Require Import GirMemo.
Extraction Language OCaml.
Set Extraction Output Directory "runtime/gen".
Extraction "girmemo.ml" memo_update memo_projected memo_bank_update memo_bank_refresh.
