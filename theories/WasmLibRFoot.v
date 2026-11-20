(** * The row-relocatable obligation [lib_okR], instance by instance (#257 item c)

    [GirWasmRLibFoot.inst_okR]: [inst_okF] with [fsR] arguments and
    result. Most instances get it from their [inst_okF] proof:
    - a scalar result ([inst_okR_scalar], converted from
      [GirWasmLibFoot]); a result whose [fsR] is just its representation
      ([rflat_only]: arrays of flat rows without strings);
    - arguments where [fsR] and [fsY] agree ([transparent]: no array,
      vector or table of flat rows inside, not a flat row by pointer):
      [inst_okR_of_F];
    - an instance that hands back its argument's words, the state
      untouched ([call_specR_same], as the [fsY] proofs do).
    Here those bridges and the identity-like instances; the copying merges
    follow ([WasmLibStRFoot]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Gir WasmSub GirWasm GirWasmProof GirWasmMem GirWasmSim GirWasmFoot
  GirWasmFootCons GirWasmLibFoot GirWasmRFoot GirWasmRFootCons GirWasmRLibFoot.
Import ListNotations.
Local Open Scope N_scope.

(** ** Where [fsR] is [fsY] *)

Fixpoint tr_in (t : gty) : bool :=
  match t with
  | YT ts => forallb tr_in ts
  | YSum x y => tr_in x && tr_in y
  | YL te => tr_in te
  | YA te | YV te | YRef te => negb (flat_row te) && tr_in te
  | _ => true
  end.

Definition transparent (t : gty) : bool := negb (flat_row t) && tr_in t.

Lemma relt_tr : forall a b m lim te (R : N -> gv -> Prop) q x, flat_row te = false -> relt a b m lim te R q x -> R q x.
Proof. intros a b m lim te R q x Hf H. unfold relt in H. rewrite Hf in H. exact H. Qed.

Lemma rR_rY_tr : forall t a b m lim p v, tr_in t = true -> rR a b m lim t p v -> rY a b m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v Ht H; destruct v; cbn [rR rY tr_in] in *; try contradiction; try exact I; try exact H.
  all: try (eapply flds_impl2; [| exact H]; intros t q x Hin Hx;
            rewrite forallb_forall in Ht; exact (proj1 (Forall_forall _ _) IHts t Hin a b m lim q x (Ht t Hin) Hx); fail).
  all: try (apply andb_true_iff in Ht as [Ha Hb]; destruct H as [[Hi Hs] O]; split; [split; [exact Hi |] | exact O];
            eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs]; fail).
  all: try (destruct H as [[Hi Hc] O]; split; [split; [exact Hi |] | exact O];
            eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc]; fail).
  all: apply andb_true_iff in Ht as [Hf Ht]; apply negb_true_iff in Hf;
       destruct H as [[Hi Hc] O]; split; [split; [exact Hi |] | exact O];
       first [ eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]
             | eapply hdr_mono; [apply mono_refl | | exact Hc] ];
       intros q x Hx; eapply IHe; [exact Ht | exact (relt_tr _ _ _ _ _ _ _ _ Hf Hx)].
Qed.

Lemma fsR_fsY_tr : forall a b m lim t ws v, transparent t = true -> fsR a b m lim t ws v -> fsY a b m lim t ws v.
Proof.
  intros a b m lim t ws v Ht H. unfold transparent in Ht. apply andb_true_iff in Ht as [Hf Ht]. apply negb_true_iff in Hf.
  destruct t; cbn [fsR fsY tr_in] in *;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try exact H.
  all: try (destruct H as [Hp Hrel]; split; [exact Hp |]; pose proof (relt_tr _ _ _ _ _ _ _ _ Hf Hrel) as Hr; cbv beta iota in Hr;
            eapply flds_impl2; [| exact Hr]; intros t q x Hin Hx; cbn [tr_in] in Ht; rewrite forallb_forall in Ht;
            exact (rR_rY_tr _ _ _ _ _ _ _ (Ht t Hin) Hx); fail).
  all: try (apply andb_true_iff in Ht as [Ha Hb]; destruct H as [[Hp Hs] O]; split; [split; [exact Hp |] | exact O];
            eapply sumb_mono; [apply mono_refl | intros; eapply rR_rY_tr; eauto | intros; eapply rR_rY_tr; eauto | exact Hs]; fail).
  all: try (destruct H as [[Hp Hs] O]; split; [split; [exact Hp |] | exact O];
            eapply cells_mono; [apply mono_refl | intros; eapply rR_rY_tr; eauto | exact Hs]; fail).
  all: try (apply andb_true_iff in Ht as [Hf' Ht]; apply negb_true_iff in Hf';
            first [ destruct H as [Hp [Hc Hs]]; split; [exact Hp |]; split; [exact Hc |];
                    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]
                  | destruct H as [Hp Hs]; split; [exact Hp |]; eapply hdr_mono; [apply mono_refl | | exact Hs] ];
            intros q x Hx; eapply rR_rY_tr; [exact Ht | exact (relt_tr _ _ _ _ _ _ _ _ Hf' Hx)]; fail).
  all: destruct H as [Hp Hrel]; split; [exact Hp |]; exact (relt_tr _ _ _ _ _ _ _ _ Hf Hrel).
Qed.

Lemma fsRs_fsYs_tr : forall a b m lim ts ws vs, forallb transparent ts = true ->
  fsRs a b m lim ts ws vs -> fsYs a b m lim ts ws vs.
Proof.
  intros a b m lim ts. induction ts as [|t ts IH]; intros ws [|v vs] Ht H; cbn [fsRs fsYs forallb] in *; try contradiction;
    [exact H |].
  apply andb_true_iff in Ht as [Ht1 Ht2]. destruct H as [H1 H2].
  split; [exact (fsR_fsY_tr _ _ _ _ _ _ _ Ht1 H1) | exact (IH _ _ Ht2 H2)].
Qed.

(** ** The bridges *)

Lemma call_specR_of_F : forall o st a b rt r, call_specF o st a b rt r -> call_specR o st a b rt r.
Proof.
  intros o st a b rt r H. destruct o; cbn [call_specF call_specR] in *; try exact I.
  intros hp' res v Ha Es Er Hr. exact (fsY_fsR _ _ _ _ _ _ _ (H hp' res v Ha Es Er Hr)).
Qed.

Theorem inst_okR_of_F : forall alloc L p ats rt f, forallb transparent ats = true ->
  inst_okF alloc L p ats rt f -> inst_okR alloc L p ats rt f.
Proof.
  intros alloc L p ats rt f Ht H M k s st hp ws vs a b Hp Hk Ha Hb Hf F.
  apply call_specR_of_F. exact (H M k s st hp ws vs a b Hp Hk Ha Hb (fsRs_fsYs_tr _ _ _ _ _ _ _ Ht Hf) F).
Qed.

(** A result whose [fsR] is its representation: any instance meets it. *)
Definition rflat_only (t : gty) : Prop := forall a b m lim ws v, rflat m lim t ws v -> fsR a b m lim t ws v.

Theorem inst_okR_rflat_only : forall alloc L p ats rt f, rflat_only rt -> inst_okR alloc L p ats rt f.
Proof.
  intros alloc L p ats rt f Ho M k s st hp ws vs a b _ _ _ _ _ F.
  destruct (step M (exec F M) (ICall k) s (rev ws ++ st)); cbn [call_specR]; try exact I.
  intros hp' res v _ _ _ Hr. exact (Ho _ _ _ _ _ _ Hr).
Qed.

(** Flat rows without strings: their exempt rows read nothing more. *)
Definition nostr (te : gty) : bool :=
  match te with YT ts => forallb (fun t => match t with YU | YB | YI => true | _ => false end) ts | _ => false end.

Lemma rmem_rrow_nostr : forall a b m lim te q x, nostr te = true -> rmem m lim te q x -> rrow a b m lim te q x.
Proof.
  intros a b m lim te q x Hn H. destruct te; cbn [nostr] in Hn; try discriminate. destruct x; cbn [rrow rmem] in *; try contradiction.
  revert l H Hn. generalize 0 as off. generalize q. induction ts as [|t ts IH]; intros q0 off l0 H Hn; destruct l0;
    cbn [flds forallb] in *; auto.
  apply andb_true_iff in Hn as [Ht Hn]. destruct H as [Hx Hl]. split; [| exact (IH _ _ _ Hl Hn)].
  split; [exact Hx |]. destruct t; try discriminate; destruct g; exact I.
Qed.

Lemma nostr_flat : forall te, nostr te = true -> flat_row te = true.
Proof.
  intros te H. destruct te; cbn [nostr] in H; try discriminate. cbn [flat_row].
  induction ts as [|t ts IH]; [reflexivity |]. cbn [forallb] in *. apply andb_true_iff in H as [H1 H2].
  rewrite (IH H2), andb_true_r. destruct t; try discriminate; reflexivity.
Qed.

Lemma rflat_only_arr : forall te, nostr te = true -> rflat_only (YA te).
Proof.
  intros te Hn a b m lim ws v H. destruct ws as [|[p|p] [|[c|c] [|]]]; destruct v; cbn [rflat fsR] in *; try contradiction;
    (destruct H as [Hp [Hc Ha]]; split; [exact Hp |]; split; [exact Hc |];
     eapply (arr_mono _ _ m m); [apply mono_refl | | exact Ha];
     intros q x Hx; unfold relt; rewrite (nostr_flat _ Hn); exact (rmem_rrow_nostr _ _ _ _ _ _ _ Hn Hx)).
Qed.

(** ** Instances that hand back an argument's words *)

Lemma fsR_nil : forall a b m lim ws v, fsR a b m lim (YL YBot) ws v -> ws = [V32 0%Z] /\ v = GL [].
Proof.
  intros a b m lim ws v H. pose proof (fsR_rflat _ _ _ _ _ _ _ H) as R.
  destruct ws as [|[p|p] [|]]; destruct v; cbn [rflat] in R; try contradiction.
  destruct R as [Hp Hc]. destruct l as [|x l]; cbn [cells] in Hc.
  - rewrite <- (Z2N.id p) by lia. rewrite Hc. auto.
  - destruct Hc as [_ [_ [Hx _]]]. destruct x; cbn [rmem] in Hx; contradiction.
Qed.

Lemma fsR_empty_V : forall a b m lim t, fsR a b m lim (YV t) [V32 0%Z; V32 0%Z] (GL []).
Proof.
  intros a b m lim t. cbn [fsR]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

Lemma fsR_empty_A : forall a b m lim t, fsR a b m lim (YA t) [V32 0%Z; V32 0%Z] (GA []).
Proof.
  intros a b m lim t. cbn [fsR]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

Timeout 300 Print Assumptions fsR_fsY_tr.
Timeout 300 Print Assumptions inst_okR_of_F.
Timeout 300 Print Assumptions inst_okR_rflat_only.
Timeout 300 Print Assumptions rflat_only_arr.
