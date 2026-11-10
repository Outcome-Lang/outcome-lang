(** * Retain the storage of unchanged replacement tables

    A replacement still computes its rows. Before committing it, compare
    with the previous table and, when equal, return an array view of that
    table. [PToList]/[PArr] are identity views in Wasm, so the carried
    epilogue keeps the existing buffer instead of allocating another one.
    This removes carried-arena growth on read and rejected-update ticks.

    Equality uses [PRowEq], which checks that rows decode. Unlike [PTabEq],
    it cannot accept two malformed rows merely because [row_cmp] defaults
    to Eq. The refinement holds for arbitrary GIR inputs, not just typed
    generated programs. The choice of candidate table affects performance
    only: a failed equality test returns the original replacement. *)
From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Gir GirFacts GirGen GirProof GirFuse GirFuseTab.
Import ListNotations.

Definition retain_body : ge :=
  XIf (XVar 1)
    (XPrim PRowEq [XPrim PGet [XVar 2; XVar 0]; XPrim PGet [XVar 3; XVar 0]])
    (XConst (GB false)).

Definition same_table (a b : ge) : ge :=
  XWith [a; b]
    (XIf (XPrim (PBin OEq) [XPrim PLen [XVar 0]; XPrim PLen [XVar 1]])
      (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (XConst (GB true)) retain_body)
      (XConst (GB false))).

Lemma roweq_exact : forall a b, prim_sem PRowEq [a; b] = Some (GB true) -> a = b.
Proof.
  intros a b H. destruct a; destruct b; cbn [prim_sem] in H; try discriminate.
  destruct (decs l) as [x|] eqn:Ex; [| discriminate].
  destruct (decs l0) as [y|] eqn:Ey; [| discriminate].
  injection H as E. apply Safety.vals_eqb_iff in E. subst y. f_equal. eapply decs_inj; eauto.
Qed.

Lemma retain_body_true : forall G a b xs ys j acc,
  tab_rows a = Some xs -> tab_rows b = Some ys ->
  geval G [GI (Z.of_nat j); acc; a; b] retain_body = Some (GB true) ->
  acc = GB true /\ nth_error xs j = nth_error ys j.
Proof.
  intros G a b xs ys j acc A B H. unfold retain_body in H.
  rewrite geval_if in H. cbn [geval nth_error] in H.
  destruct acc as [|[]| | | | | | | | |]; try discriminate.
  split; [reflexivity |].
  rewrite (tab_get a xs j A), (tab_get b ys j B) in H.
  destruct (nth_error xs j) as [x|] eqn:Ex; [| discriminate].
  destruct (nth_error ys j) as [y|] eqn:Ey; [| discriminate].
  apply roweq_exact in H. congruence.
Qed.

Lemma retain_range_true : forall k G a b xs ys n,
  tab_rows a = Some xs -> tab_rows b = Some ys -> k <= n ->
  range_go G [a; b] retain_body (Z.of_nat n) (GB true) k = Some (GB true) ->
  forall j, n - k <= j < n -> nth_error xs j = nth_error ys j.
Proof.
  induction k as [|k IH]; intros G a b xs ys n A B K H j J; [lia |].
  cbn [range_go] in H.
  destruct (range_go G [a; b] retain_body (Z.of_nat n) (GB true) k) as [acc|] eqn:E; [| discriminate].
  replace (Z.of_nat n - Z.of_nat (S k))%Z with (Z.of_nat (n - S k)) in H by lia.
  destruct (retain_body_true G a b xs ys (n - S k) acc A B H) as [-> Eq].
  destruct (Nat.eq_dec j (n - S k)) as [->|N]; [exact Eq |].
  exact (IH G a b xs ys n A B ltac:(lia) E j ltac:(lia)).
Qed.

Theorem same_table_true : forall G rho a b,
  geval G rho (same_table a b) = Some (GB true) ->
  exists av bv rows, geval G rho a = Some av /\ geval G rho b = Some bv /\
    tab_rows av = Some rows /\ tab_rows bv = Some rows.
Proof.
  intros G rho a b H. unfold same_table in H. rewrite geval_with in H. cbn [gevals] in H.
  destruct (geval G rho a) as [av|] eqn:A; [| discriminate].
  destruct (geval G rho b) as [bv|] eqn:B; [| discriminate].
  destruct av as [| | | | | | | |xs| |c xs];
    destruct bv as [| | | | | | | |ys| |d ys];
    cbn [geval nth_error prim_sem dec eval_binop] in H; try discriminate.
  all: destruct (in_range (Z.of_nat (length xs))) eqn:Rx; [| discriminate].
  all: try discriminate.
  all: destruct (in_range (Z.of_nat (length ys))) eqn:Ry; [| discriminate].
  all: cbn [dec value_eqb enc] in H.
  all: destruct (value_eqb (VInt (Z.of_nat (length xs))) (VInt (Z.of_nat (length ys)))) eqn:L; [| discriminate].
  all: apply value_eqb_eq in L; injection L as L; assert (Ln : length xs = length ys) by lia.
  all: cbn [enc] in H; rewrite Z.sub_0_r, Nat2Z.id in H.
  all: assert (Eq : xs = ys) by
    (apply nth_error_ext; intros j; destruct (Nat.lt_ge_cases j (length xs)) as [Lt|Ge];
     [refine (retain_range_true (length xs) G _ _ xs ys (length xs) _ _ ltac:(lia) H j ltac:(lia)); reflexivity |
      rewrite (proj2 (nth_error_None xs j)) by lia; rewrite (proj2 (nth_error_None ys j)) by lia; reflexivity]).
  all: subst ys; eexists; eexists; exists xs; repeat split; eauto.
Qed.

Definition retain_array (old : nat) (rows : ge) : ge :=
  XLet (XPrim PArr [rows])
    (XIf (same_table (XGlob old) (XVar 0))
      (XPrim PArr [XPrim PToList [XGlob old]]) (XVar 0)).

Theorem retain_array_ok : forall old rows G rho v,
  geval G rho (retain_array old rows) = Some v -> geval G rho (XPrim PArr [rows]) = Some v.
Proof.
  intros old rows G rho v H. unfold retain_array in H. cbn [geval] in H.
  destruct (geval G rho rows) as [r|] eqn:E; [| discriminate].
  destruct r as [| | | | | | |xs| | |]; try discriminate.
  change (match geval G (GA xs :: rho) (same_table (XGlob old) (XVar 0)) with
    | Some (GB true) => geval G (GA xs :: rho) (XPrim PArr [XPrim PToList [XGlob old]])
    | Some (GB false) => Some (GA xs) | _ => None end = Some v) in H.
  destruct (geval G (GA xs :: rho) (same_table (XGlob old) (XVar 0))) as [[|[]| | | | | | | | |]|] eqn:C; try discriminate.
  - destruct (same_table_true _ _ _ _ C) as [a [b [ys [A [B [Ta Tb]]]]]].
    cbn [geval nth_error] in A, B. injection B as <-. cbn [tab_rows] in Tb. injection Tb as <-.
    destruct a; cbn [tab_rows] in Ta; try discriminate; injection Ta as <-;
      cbn [geval] in H |- *; rewrite A in H; rewrite E; exact H.
  - cbn [geval]. rewrite E. exact H.
Qed.

(** Recognize the two table globals in a generated delta. No semantic
    assumption about that syntax is used by the correctness theorem. *)
Fixpoint retain_candidate (pos : nat) (e : ge) : option nat :=
  let fix first (es : list ge) := match es with
    | [] => None | x :: r => match retain_candidate pos x with Some c => Some c | None => first r end end in
  match e with
  | XPrim (PMinusRows _) [XPrim PToList [XGlob a]; XPrim PToList [XGlob b]] =>
      if Nat.eqb a pos && Nat.ltb b pos then Some b else None
  | XTup es | XPrim _ es => first es
  | XFoldR l _ _ => retain_candidate pos l
  | _ => None
  end.

Definition retain_def (main : ge) (pos : nat) (d : ge) : ge :=
  match d, retain_candidate pos main with
  | XPrim PArr [rows], Some old => retain_array old rows
  | _, _ => d
  end.

Lemma retain_def_ok : forall main pos d G rho v,
  geval G rho (retain_def main pos d) = Some v -> geval G rho d = Some v.
Proof.
  intros main pos d G rho v H. unfold retain_def in H.
  destruct d as [i|i|c|a b|es b|a b c|es|n i a|a|a|a b c| |a b|a b c|a b c d|a b c d|a b|a b c|pr es| ]; try exact H.
  destruct pr; try exact H.
  destruct es as [|rows [|x xs]]; try exact H.
  destruct (retain_candidate pos main); [eapply retain_array_ok; eauto | exact H].
Qed.

Fixpoint retain_defs (main : ge) (pos : nat) (ds : list ge) : list ge :=
  match ds with [] => [] | d :: ds' => retain_def main pos d :: retain_defs main (S pos) ds' end.

Lemma retain_defs_ok : forall ds main pos G G',
  run_defs G (retain_defs main pos ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros main pos G G' H; [exact H |].
  cbn [retain_defs run_defs] in H |- *.
  destruct (geval G [] (retain_def main pos d)) as [v|] eqn:E; [| discriminate].
  rewrite (retain_def_ok _ _ _ _ _ _ E). eapply IH; exact H.
Qed.

Definition retain_prog (ni : nat) (p : gprog) : gprog :=
  mk_gprog (retain_defs (gp_main p) ni (gp_defs p)) (gp_main p).

Theorem retain_prog_ok : forall ni p inputs v,
  run_prog (retain_prog ni p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros ni p inputs v H. unfold run_prog, retain_prog in *. cbn [gp_defs gp_main] in H.
  destruct (run_defs inputs (retain_defs _ _ _)) as [G|] eqn:E; [| discriminate].
  rewrite (retain_defs_ok _ _ _ _ _ E). exact H.
Qed.

Corollary retain_step_ok : forall ni p ins tabs r,
  ir_step_ref (retain_prog ni p) ins tabs = Some r -> ir_step_ref p ins tabs = Some r.
Proof.
  intros ni p ins tabs r H. unfold ir_step_ref in *.
  destruct (run_prog (retain_prog ni p) _) as [v|] eqn:E; [| discriminate].
  rewrite (retain_prog_ok _ _ _ _ E). exact H.
Qed.

Print Assumptions retain_step_ok.
