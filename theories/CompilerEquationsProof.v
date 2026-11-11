(** Accepted local compiler equations refine the reference compiler. *)
From Stdlib Require Import List Bool Lia.
From OC Require Import Types Expr Rules Plan Gir GirGen WasmSub GirWasm CompilerEquations.
Import ListNotations.

Definition refines {A} (x y : option A) : Prop := forall v, x = Some v -> y = Some v.
Definition expr_refines (f g : expr_oracle) := forall ns pos e, refines (f ns pos e) (g ns pos e).
Definition rule_refines (f g : rule_oracle) := forall C r, refines (f C r) (g C r).
Definition wasm_refines (f g : wasm_oracle) := forall G R e c, refines (f G R e c) (g G R e c).

Lemma refines_refl {A} (x : option A) : refines x x.
Proof. intros v H; exact H. Qed.
Lemma refines_none {A} (x : option A) : refines None x.
Proof. intros v H; discriminate. Qed.
Lemma refines_bind {A B} (a b : option A) (f g : A -> option B) :
  refines a b -> (forall x, refines (f x) (g x)) ->
  refines (GirGen.obind a f) (GirGen.obind b g).
Proof. intros H Hfg v E. destruct a as [x|]; [|discriminate].
  rewrite (H x eq_refl). exact (Hfg x v E). Qed.

Lemma cert_cg_expr_reference ns pos e :
  cert_cg_expr GirGen.cg_expr ns pos e = GirGen.cg_expr ns pos e.
Proof. destruct e; reflexivity. Qed.

Lemma cert_cexp_reference L db G R e c :
  cert_cexp L db (GirWasm.cexp L db) G R e c = GirWasm.cexp L db G R e c.
Proof. destruct e; reflexivity. Qed.

Ltac refinements :=
  first [apply refines_refl | apply refines_none | assumption |
    apply refines_bind; [refinements | intro; refinements] ].

Lemma cert_cg_expr_mono f g : expr_refines f g -> expr_refines (cert_cg_expr f) (cert_cg_expr g).
Proof.
  intros H ns pos e. destruct e; cbn [cert_cg_expr];
    repeat (apply refines_bind; [apply H | intro]); apply refines_refl.
Qed.

Lemma refines_map {A B} (f : A -> B) a b : refines a b ->
  refines (option_map f a) (option_map f b).
Proof. intros H v E. destruct a as [x|]; [|discriminate]. rewrite (H x eq_refl). exact E. Qed.

Lemma acc_fix_mono f g : (forall t, refines (f t) (g t)) ->
  forall n t, refines (acc_fix n f t) (acc_fix n g t).
Proof.
  intros H n; induction n; intros t; cbn [acc_fix]; [apply refines_refl|].
  apply refines_bind; [apply H|]. intro tb.
  destruct (sub tb t); [apply refines_refl|].
  apply refines_bind; [apply refines_refl|]. apply IHn.
Qed.

Ltac rm_pairs := repeat match goal with x : _ * _ |- _ => destruct x end.
Ltac mono H :=
  first [apply refines_refl | apply refines_none | apply H | solve [eauto] |
    apply refines_map; mono H |
    apply acc_fix_mono; intro; mono H |
    apply refines_bind; [mono H | intro; rm_pairs; cbn zeta beta iota; mono H] |
    match goal with
    | |- refines (match ?x with _ => _ end) (match ?x with _ => _ end) =>
        destruct x; cbn zeta beta iota; mono H
    end ].

Lemma cert_cexps_mono f g : wasm_refines f g -> forall G R es c,
  refines (cert_cexps f G R es c) (cert_cexps g G R es c).
Proof. intros H G R es; induction es; intro c; cbn [cert_cexps]; mono H. Qed.

Lemma cert_chain_mono f g : wasm_refines f g -> forall G R e c,
  refines (cert_chain f G R e c) (cert_chain g G R e c).
Proof.
  intros H G R. fix IH 1. intros e c. destruct e; cbn [cert_chain]; mono H.
Qed.

Local Hint Resolve cert_cexps_mono cert_chain_mono : core.

Lemma cert_cexp_mono L db f g : wasm_refines f g ->
  wasm_refines (cert_cexp L db f) (cert_cexp L db g).
Proof.
  intros H G R e c. destruct e; cbn [cert_cexp]; mono H.
Qed.
