(** * Where the rows of a table come from after an in-place insertion

    [ins_result_copies m m' hp j tys tl ws old ins]: each row of the merged
    table (read through its header in [m']) is a byte copy of an old row
    (at its place in the old buffer of [m]) or of an inserted row (at its
    place in the inserted list or vector [ws] of [m]).
    [WasmInsRowsRun.f_insrows_frame] proves it of [f_insrows], and
    [GirWasmCarriedInsFoot.pinsrows_frameF] asks for it: the region
    footprints there cannot say that no string of the merged table straddles
    global 1 (the keep's [lwf1] when there is no gap), which per-row origins
    carry from the old and the inserted rows. *)
From Stdlib Require Import ZArith NArith List.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmFoldL GirWasmCarried WasmRowOrigin.
Import ListNotations.
Local Open Scope N_scope.

Definition ins_input_address (m : N -> Byte.byte) (tys : list ty)
    (tl : gty) (ws : list val) (i : nat) (src : N) : Prop :=
  match tl, ws with
  | YL _, [V32 p] => src = cptr m (Z.to_N p) i + payload
  | YV _, [V32 p; V32 _] => src = Z.to_N p + msize (tab_ty tys) * N.of_nat i
  | _, _ => False
  end.

Definition ins_origin (m : N -> Byte.byte) (j : nat) (tys : list ty)
    (tl : gty) (ws : list val) (old ins : list gv) (src : N) (v : gv) : Prop :=
  (exists i, nth_error old i = Some v /\
    src = ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat i) \/
  (exists i, nth_error ins i = Some v /\ ins_input_address m tys tl ws i src).

Definition ins_result_copies (m m' : N -> Byte.byte) (hp : N) (j : nat)
    (tys : list ty) (tl : gty) (ws : list val) (old ins : list gv) : Prop :=
  elems (RowOrigin.good (origin := ins_origin m j tys tl ws old ins)
    (tab_ty tys) m hp m') (msize (tab_ty tys)) (ldN m' (tab_hdr j))
    (gmerge row_cmp old ins).
