(** * Copying rows out of a protected replacement table *)
From Stdlib Require Import List Bool Lia NArith ZArith.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmCons
  WasmLib WasmRowOrigin WasmRowFoot WasmOrigin WasmMerge WasmMergeV WasmPrims GirWasmLoopSim
  GirWasmCarriedLoadOwn GirWasmCarriedLoadCopy GirWasmCarriedStateAlloc GirWasmCarriedStateOrigin.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** The source row may itself be inside the protected buffer. Copying
    it outside is safe when all of its indirect payloads are outside. *)
Definition row_relocatable a b (m : N -> byte) hp t src v : Prop :=
  forall m' hp' dst,
    mono m m' hp hp' -> dst + msize t <= hp' -> outs a b dst (msize t) ->
    (forall j, j < msize t -> src + j < hp -> m' (dst + j) = m (src + j)) ->
    rY a b m' hp' t dst v.

Lemma row_relocatable_from_foot : forall a b m hp t src v,
  inline_tree t = true -> rY a b m hp t src v -> row_relocatable a b m hp t src v.
Proof.
  intros a b m hp t src v Inline Foot m' hp' dst [Same Grow] Bound Outside Copy.
  exact (rY_inline_reloc_out a b m m' hp hp' Same Grow t Inline src dst v Foot Copy Bound Outside).
Qed.

Lemma row_relocatable_frame : forall a b m hp t src v m' hp',
  row_relocatable a b m hp t src v -> src + msize t <= hp ->
  mono m m' hp hp' -> row_relocatable a b m' hp' t src v.
Proof.
  intros a b m hp t src v m' hp' Safe Source [Same Grow] m'' hp'' dst Mo Bound Outside Copy.
  apply (Safe m'' hp'' dst); [eapply mono_trans; [split; eassumption | exact Mo] | exact Bound | exact Outside |].
  intros j Hj Hsrc. rewrite Copy by lia. apply Same. lia.
Qed.

Lemma born_vector_relocatable : forall a b lo m hp t p cnt rows,
  inline_tree t = true -> a = Z.to_N p ->
  born_vector lo m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  rflat m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  elems (row_relocatable a b m hp t) (msize t) (Z.to_N p) rows.
Proof.
  intros a b lo m hp t p cnt rows Inline ->
    (te & p0 & c0 & rows0 & m0 & hp0 & Et & Ew & Ev & Lo & Hi & Fresh & Same & Copies) Value.
  injection Et as <-. injection Ew as <- <-. injection Ev as <-.
  pose proof Value as (_ & _ & Ar).
  apply elems_intro. intros j v E.
  pose proof (elems_nth _ _ _ _ _ _ Copies E) as (src & R & O & Copy0).
  assert (Source : Z.to_N p + N.of_nat j * msize t + msize t <= hp).
  { exact (array_origin_bound _ _ _ _ _ _ Ar _ v (ex_intro _ j (conj E eq_refl))). }
  intros m' hp' dst [Same' Grow] Bound Outside Copy.
  assert (Same0 : same_below hp0 m0 m').
  { intros x Hx. rewrite Same' by lia. exact (Same x Hx). }
  apply (rY_inline_reloc_out (Z.to_N p) b m0 m' hp0 hp' Same0 ltac:(lia) t Inline src dst v).
  - apply rmem_rY_below; [exact Fresh | exact R].
  - intros z Hz Hsrc. rewrite Copy by lia. exact (Copy0 z Hz Hsrc).
  - exact Bound.
  - exact Outside.
Qed.

Lemma safe_array_origin : forall a b m hp t p rows,
  elems (row_relocatable a b m hp t) (msize t) p rows ->
  forall src v, array_origin (msize t) p rows src v -> row_relocatable a b m hp t src v.
Proof. intros a b m hp t p rows Safe src v (j & E & ->). exact (elems_nth _ _ _ _ _ _ Safe E). Qed.

Theorem copied_vector_footprint : forall a b m hp m' hp' t p cnt rows origin,
  mono m m' hp hp' ->
  rflat m' hp' (YV t) [V32 p; V32 cnt] (GL rows) ->
  outs a b (Z.to_N p) (msize t * N.of_nat (List.length rows)) ->
  (forall src v, origin src v -> row_relocatable a b m hp t src v) ->
  elems (RowOrigin.good (origin := origin) t m hp m') (msize t) (Z.to_N p) rows ->
  fsY a b m' hp' (YV t) [V32 p; V32 cnt] (GL rows).
Proof.
  intros a b m hp m' hp' t p cnt rows origin Mo (P & C & Count & Bound & Els) Outside Safe Copies.
  split; [exact P |]. split; [exact C |]. split; [exact Count |]. split; [exact Bound |].
  apply elems_intro. intros j v E.
  destruct (elems_nth _ _ _ _ _ _ Copies E) as (src & R & Origin & Copy).
  assert (Dest : Z.to_N p + N.of_nat j * msize t + msize t <= hp').
  { exact (array_origin_bound _ _ _ _ cnt _ (conj Count (conj Bound Els)) _ v
      (ex_intro _ j (conj E eq_refl))). }
  apply (Safe src v Origin m' hp' _ Mo Dest).
  - eapply outs_sub; [| | exact Outside]; [lia |].
    assert (J : (j < List.length rows)%nat) by (apply nth_error_Some; congruence).
    assert (Mul : N.of_nat j * msize t + msize t <= N.of_nat (List.length rows) * msize t).
    { rewrite <- N.mul_succ_l. apply N.mul_le_mono_r. lia. }
    rewrite N.mul_comm. lia.
  - exact Copy.
Qed.

Timeout 300 Print Assumptions born_vector_relocatable.
Timeout 300 Print Assumptions copied_vector_footprint.

Theorem mergev_normal_footprint : forall M minus ts k s st hp pa ca a pb cb b F sf stf lo hi,
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_mergev minus ts) ->
  forallb WasmRows.flat_col ts = true ->
  0 < msize (YT ts) -> msize (YT ts) < 2 ^ 32 ->
  arena (s_globals s) (s_mem s) hp -> hi <= hp ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pa; V32 ca] (GL a) ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pb; V32 cb] (GL b) ->
  elems (row_relocatable lo hi (mem_bytes (s_mem s)) hp (YT ts)) (msize (YT ts)) (Z.to_N pa) a ->
  elems (row_relocatable lo hi (mem_bytes (s_mem s)) hp (YT ts)) (msize (YT ts)) (Z.to_N pb) b ->
  step M (exec F M) (ICall k) s (rev ([V32 pa; V32 ca] ++ [V32 pb; V32 cb]) ++ st) =
    ONormal sf stf ->
  exists hp' cnt,
    arena (s_globals sf) (s_mem sf) hp' /\
    stf = rev [V32 (Z.of_N hp); V32 cnt] ++ st /\
    fsY lo hi (mem_bytes (s_mem sf)) hp' (YV (YT ts))
      [V32 (Z.of_N hp); V32 cnt] (GL (gm minus a b)).
Proof.
  intros M minus ts k s st hp pa ca a pb cb b F sf stf lo hi Str Alloc Fn Flat Pos Small Ar Bound A B Sa Sb Run.
  destruct (mergev_normal_origin M minus ts k s st hp pa ca a pb cb b F sf stf
    Str Alloc Fn Flat Pos Small Ar A B Run)
    as (hp' & cnt & Locals & Globals & Stack & Ar' & Grow & Same & Value & Cap & Copies).
  exists hp', cnt. split; [exact Ar' |]. split; [exact Stack |].
  eapply copied_vector_footprint with (origin := merge_origin (msize (YT ts)) (Z.to_N pa) a (Z.to_N pb) b);
    [split; eassumption | exact Value | | |].
  - apply outs_above. rewrite N2Z.id. exact Bound.
  - intros src v [Oa | Ob].
    + exact (safe_array_origin _ _ _ _ _ _ _ Sa src v Oa).
    + exact (safe_array_origin _ _ _ _ _ _ _ Sb src v Ob).
  - rewrite N2Z.id. exact Copies.
Qed.

Timeout 300 Print Assumptions mergev_normal_footprint.

Lemma vector_relocatable_from_foot : forall a b m hp t p cnt rows,
  inline_tree t = true -> fsY a b m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  elems (row_relocatable a b m hp t) (msize t) (Z.to_N p) rows.
Proof.
  intros a b m hp t p cnt rows Inline (_ & _ & _ & _ & Rows).
  eapply elems_mono; [| exact Rows]. intros src v R. apply row_relocatable_from_foot; assumption.
Qed.

Lemma vector_relocatable_frame : forall a b m hp t p cnt rows m' hp',
  rflat m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  elems (row_relocatable a b m hp t) (msize t) (Z.to_N p) rows ->
  mono m m' hp hp' ->
  elems (row_relocatable a b m' hp' t) (msize t) (Z.to_N p) rows.
Proof.
  intros a b m hp t p cnt rows m' hp' (_ & _ & Ar) Safe Mo.
  apply elems_intro. intros j v E.
  eapply row_relocatable_frame; [exact (elems_nth _ _ _ _ _ _ Safe E) | | exact Mo].
  exact (array_origin_bound _ _ _ _ _ _ Ar _ v (ex_intro _ j (conj E eq_refl))).
Qed.

(** A later certificate can be transported back to an earlier prefix
    state once the same descriptor is known to fit in that state's heap. *)
Lemma born_vector_back : forall lo m hp t p cnt rows m' hp',
  rflat m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  same_below hp m m' ->
  born_vector lo m' hp' (YV t) [V32 p; V32 cnt] (GL rows) ->
  born_vector lo m hp (YV t) [V32 p; V32 cnt] (GL rows).
Proof.
  intros lo m hp t p cnt rows m' hp' Value Same
    (te & p0 & c0 & rows0 & m0 & hp0 & Et & Ew & Ev & Lo & Hi & Fresh & Same0 & Copies).
  injection Et as <-. injection Ew as <- <-. injection Ev as <-.
  pose proof Value as (_ & _ & Ar).
  assert (Cap : Z.to_N p + msize t * Z.to_N cnt <= hp).
  { destruct Ar as [[Count _] [Bound _]]. rewrite Count, <- nat_N_Z, N2Z.id. exact Bound. }
  exists t, p, cnt, rows, m0, hp0. do 3 (split; [reflexivity |]).
  split; [exact Lo |]. split; [exact Cap |]. split; [exact Fresh |]. split.
  - intros x Hx. rewrite <- Same by lia. exact (Same0 x Hx).
  - apply elems_intro. intros j v E.
    destruct (elems_nth _ _ _ _ _ _ Copies E) as (src & R & O & Copy).
    exists src. split; [exact R |]. split; [exact O |]. intros z Hz Hsrc.
    assert (Bound : Z.to_N p + N.of_nat j * msize t + msize t <= hp)
      by exact (array_origin_bound _ _ _ _ _ _ Ar _ v (ex_intro _ j (conj E eq_refl))).
    rewrite <- Same by lia. exact (Copy z Hz Hsrc).
Qed.

Timeout 300 Print Assumptions born_vector_back.

Lemma fields_foot_back : forall ts a b m hp m' hp',
  Forall (fun t => forall p v, rmem m hp t p v -> rY a b m' hp' t p v -> rY a b m hp t p v) ts ->
  forall p off rows, flds (rmem m hp) ts p off rows -> flds (rY a b m' hp') ts p off rows ->
    flds (rY a b m hp) ts p off rows.
Proof.
  intros ts a b m hp m' hp' IH. induction IH as [|t ts It Its Rest]; intros p off [|v rows] Pre Post;
    cbn [flds] in *; try contradiction; [exact I |].
  destruct Pre as [P Ps], Post as [Q Qs]. split; [eapply It; eassumption | eapply Rest; eassumption].
Qed.

Lemma inline_foot_back : forall t, inline_tree t = true -> forall a b m hp m' hp' p v,
  same_below hp m m' -> rmem m hp t p v -> rY a b m' hp' t p v -> rY a b m hp t p v.
Proof.
  intros t. induction t as [| | | | |ts IHts|ta tb IHa IHb|te IHe|te IHe|te IHe|te IHe|tys] using gty_ind';
    intros Inline a b m hp m' hp' p v Same Pre Post; cbn [inline_tree] in Inline; try discriminate;
    destruct v; cbn [rmem rY] in Pre, Post |- *; try contradiction; try exact I.
  - exact (conj Pre (proj2 Post)).
  - exact (conj Pre (proj2 Post)).
  - destruct Post as [Rpost [Direct Payload]]. split; [exact Pre |]. split; [exact Direct |].
    assert (Eq : ldN m' p = ldN m p).
    { unfold ldN. f_equal. apply ld_ext. intros i Hi. apply Same. destruct Pre as [Bound _]. unfold inb in Bound. lia. }
    rewrite Eq in Payload. exact Payload.
  - eapply fields_foot_back; [| exact Pre | exact Post].
    apply Forall_forall. intros t Int p0 v0.
    exact (proj1 (Forall_forall _ _) IHts t Int
      (proj1 (forallb_forall _ _) Inline t Int) a b m hp m' hp' p0 v0 Same).
Qed.

Lemma vector_foot_back : forall a b m hp m' hp' t p cnt rows,
  inline_tree t = true -> same_below hp m m' ->
  rflat m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  fsY a b m' hp' (YV t) [V32 p; V32 cnt] (GL rows) ->
  fsY a b m hp (YV t) [V32 p; V32 cnt] (GL rows).
Proof.
  intros a b m hp m' hp' t p cnt rows Inline Same (P & C & Count & Bound & Rows) (_ & _ & _ & _ & Foot).
  split; [exact P |]. split; [exact C |]. split; [exact Count |]. split; [exact Bound |].
  apply elems_intro. intros j v E. apply (inline_foot_back t Inline a b m hp m' hp' _ v Same).
  - exact (elems_nth _ _ _ _ _ _ Rows E).
  - exact (elems_nth _ _ _ _ _ _ Foot E).
Qed.

Timeout 300 Print Assumptions vector_foot_back.

Definition table_copy_certificate a b m hp t p cnt rows : Prop :=
  fsY a b m hp (YV t) [V32 p; V32 cnt] (GL rows) \/
  (a = Z.to_N p /\ exists lo, born_vector lo m hp (YV t) [V32 p; V32 cnt] (GL rows)).

Lemma table_copy_certificate_back : forall a b m hp m' hp' t p cnt rows,
  inline_tree t = true -> same_below hp m m' ->
  rflat m hp (YV t) [V32 p; V32 cnt] (GL rows) ->
  table_copy_certificate a b m' hp' t p cnt rows ->
  elems (row_relocatable a b m hp t) (msize t) (Z.to_N p) rows.
Proof.
  intros a b m hp m' hp' t p cnt rows Inline Same Value [Foot | [At [lo Birth]]].
  - apply (vector_relocatable_from_foot _ _ _ _ _ _ cnt _ Inline).
    exact (vector_foot_back _ _ _ _ _ _ _ _ _ _ Inline Same Value Foot).
  - eapply born_vector_relocatable; [exact Inline | exact At | | exact Value].
    exact (born_vector_back _ _ _ _ _ _ _ _ _ Value Same Birth).
Qed.

Timeout 300 Print Assumptions table_copy_certificate_back.
