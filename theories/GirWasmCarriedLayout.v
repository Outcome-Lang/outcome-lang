(** * The carried tables' footprint across the low-water prologue

    [cinv] alone is insufficient (see [cinv_counts_need_layout]). The
    extra predicate here excludes the header region from every row's
    reads, including string payloads. It is the header part of the
    stronger layout invariant needed by step, not a table-ownership
    invariant: disjoint reserved capacities are a separate obligation. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmCarried GirWasmCarriedFoot GirWasmCarriedHdr GirWasmCarriedCounts.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition ctabF (a b : N) (m : N -> byte) (lim : N)
    (j : nat) (tys : list ty) (rows : list gv) : Prop :=
  fsY a b m lim (YRef (tab_ty tys)) [V32 (Z.of_N (tab_hdr j))] (GRef j rows).

Definition cfoot (sts : list (list ty)) (rows : list (list gv))
    (m : N -> byte) (lim : N) : Prop :=
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    ctabF tab_base (heap_base (List.length sts)) m lim j tys l.

Lemma ctabF_ctab : forall a b m lim j tys l,
  ctabF a b m lim j tys l -> ctab m lim j tys l.
Proof. intros. eapply fsY_rflat. exact H. Qed.

Lemma ctabF_mono : forall a b m m' lim lim' j tys l,
  mono m m' lim lim' -> ctabF a b m lim j tys l -> ctabF a b m' lim' j tys l.
Proof. intros. eapply fsY_mono; eauto. Qed.

(** The table header is exempt from [fsY], so preserve its three ordinary
    words explicitly. The fourth word is free to change. *)
Lemma ctabF_write : forall a b m m' lim j tys l,
  forallb flat_col tys = true -> agree_out a b lim m m' ->
  (forall x, tab_hdr j <= x < tab_hdr j + 12 -> m' x = m x) ->
  ctabF a b m lim j tys l -> ctabF a b m' lim j tys l.
Proof.
  intros a b m m' lim j tys l Ft Ag Hd H.
  unfold ctabF, tab_ty, fsY in H |- *. rewrite N2Z.id in H |- *.
  destruct H as [Hp H]. split; [exact Hp |]. cbn [hdr] in H |- *.
  assert (E0 : ldN m' (tab_hdr j) = ldN m (tab_hdr j)).
  { unfold ldN. f_equal. apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E4 : ld m' (tab_hdr j + 4) 4 = ld m (tab_hdr j + 4) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  assert (E8 : ld m' (tab_hdr j + 8) 4 = ld m (tab_hdr j + 8) 4).
  { apply ld_ext. intros x Hx. apply Hd. lia. }
  rewrite E0, E4, E8. destruct H as [E [Hb [Hcap [Hbuf Harr]]]].
  split; [exact E |]. split; [exact Hb |]. split; [exact Hcap |]. split; [exact Hbuf |].
  eapply arr_impl; [| exact Harr]. intros q v Hv.
  eapply rY_agree_row; [apply tab_ty_row; exact Ft | exact Ag | exact Hv].
Qed.

Lemma mark_counts_agree : forall n j lim m,
  agree_out tab_base (heap_base (j + n)) lim m (mark_counts j n m).
Proof.
  intros n j lim m x Hx Ho. apply mark_counts_out.
  unfold tab_base, heap_base, tab_hdr in *. lia.
Qed.

Lemma cfoot_counts : forall sts rows m lim (ks : list nat),
  List.length ks = List.length sts -> forallb (forallb flat_col) sts = true ->
  cfoot sts rows m lim -> cfoot sts rows (mark_counts 0 (List.length ks) m) lim.
Proof.
  intros sts rows m lim ks L Ft H j tys l Et El.
  eapply ctabF_write; [| | | exact (H j tys l Et El)].
  - rewrite forallb_forall in Ft. apply Ft. eapply nth_error_In. exact Et.
  - rewrite <- L. exact (mark_counts_agree (List.length ks) 0 lim m).
  - intros x Hx. apply mark_counts_header with (i := j). exact Hx.
Qed.

(** Static data starts after all headers in a compiled carried module.
    This fact is not part of the old, module-generic [cinv]. *)
Lemma cinv_counts : forall M sts rows hp g1 tail s ks,
  s_globals s = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  cinv M sts rows (s_globals s) (s_mem s) ->
  cfoot sts rows (mem_bytes (s_mem s)) g1 ->
  forallb (forallb flat_col) sts = true ->
  List.length ks = List.length sts ->
  Forall (fun d => heap_base (List.length sts) <= d_offset d) (wm_data M) ->
  cinv M sts rows (s_globals (counts_state 0 ks s)) (s_mem (counts_state 0 ks s)) /\
  cfoot sts rows (mem_bytes (s_mem (counts_state 0 ks s))) g1.
Proof.
  intros M sts rows hp g1 tail s ks Eg Hc Hf Ft L D.
  pose proof (cfoot_counts sts rows _ g1 ks L Ft Hf) as Hf'.
  rewrite counts_state_mem. split; [| exact Hf'].
  destruct Hc as (hp0 & g10 & tail0 & E & A & B & Dat & Lr & Tabs).
  rewrite Eg in E. injection E as Ehp Eg1 Etail.
  apply N2Z.inj in Ehp. apply N2Z.inj in Eg1. subst hp0 g10 tail0.
  exists hp, g1, tail. rewrite counts_state_globals. split; [exact Eg |].
  split.
  { destruct A as (gt & Ea & Hsize & H8 & H32 & Hpg). exists gt.
    split; [exact Ea |]. unfold mem_size in *.
    rewrite counts_state_pages. auto. }
  split; [exact B |]. split.
  { rewrite Forall_forall in Dat, D |- *. intros d Hd.
    destruct (Dat d Hd) as [Hb Hr]. split; [exact Hb |].
    rewrite counts_state_mem. rewrite <- Hr at 2. apply read_bytes_ext. intros x Hx.
    apply mark_counts_out. right. specialize (D d Hd).
    rewrite L. cbn [Nat.add]. unfold heap_base in D. lia. }
  split; [exact Lr |]. intros j tys l Et El.
  rewrite counts_state_mem. apply ctabF_ctab with (a := tab_base) (b := heap_base (List.length sts)).
  exact (Hf' j tys l Et El).
Qed.

(** The host's input writes and reset retain this header footprint too. *)
Lemma cfoot_mono : forall sts rows m m' lim lim',
  mono m m' lim lim' -> cfoot sts rows m lim -> cfoot sts rows m' lim'.
Proof.
  intros sts rows m m' lim lim' Hm H j tys l Et El.
  eapply ctabF_mono; [exact Hm | exact (H j tys l Et El)].
Qed.

Lemma cfoot_reset : forall M sts rows g m F k s st lim,
  nth_error (wm_funcs M) k = Some reset_carried -> cinv M sts rows g m ->
  cfoot sts rows (mem_bytes m) lim -> invoke F M k [] g m = ONormal s st ->
  cinv M sts rows (s_globals s) (s_mem s) /\ cfoot sts rows (mem_bytes (s_mem s)) lim.
Proof.
  intros M sts rows g m F k s st lim Hk Hc Hf Hi.
  destruct (cinv_reset M sts rows g m F k s st Hk Hc Hi)
    as (hp & g1 & tail & Eg & Est & Egl & Em & Hc').
  split; [exact Hc' | rewrite Em; exact Hf].
Qed.

Timeout 300 Print Assumptions ctabF_ctab.
Timeout 300 Print Assumptions ctabF_mono.
Timeout 300 Print Assumptions ctabF_write.
Timeout 300 Print Assumptions mark_counts_agree.
Timeout 300 Print Assumptions cfoot_counts.
Timeout 300 Print Assumptions cinv_counts.
Timeout 300 Print Assumptions cfoot_mono.
Timeout 300 Print Assumptions cfoot_reset.
