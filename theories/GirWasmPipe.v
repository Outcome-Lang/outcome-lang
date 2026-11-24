(** * Where a table's descriptor comes from: table pipelines (#257, H2)

    genw's next tables are computed by short pipelines: a state's current
    table is its carried table read as an array, or a fresh merge of it
    with the tick's rows; a stratum's head table is a merge chain from its
    old table; and so on. For such an expression, the descriptor (pointer,
    count) its run leaves is either a fresh array born during the run
    whose rows are byte copies of older rows ([GirWasmCarriedStateAlloc.born_vector]),
    or the descriptor of one of the globals it names, possibly read
    through a carried table's header ([dprov]). Here: the instances'
    normal runs with their copies' origin, and the provenance theorem for
    vector pipelines ([vpipe_prov]) and table pipelines ([tpipe_prov]). *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir GirGen
  WasmSub GirWasm GirWasmProof GirWasmFrag GirWasmMem GirWasmSim GirWasmSimAll GirWasmCons GirWasmFoot GirWasmWrites
  WasmPrims WasmBridge WasmRows WasmMerge WasmMergeV WasmSortCall WasmRowOrigin WasmOrigin WasmRowFoot WasmArrList
  WasmPrimToList WasmPrimNil WasmPrimMergeL WasmPrimMergeLL WasmPrimSortL WasmRowsList WasmLib WasmLibStFoot
  GirWasmCarried GirWasmCarriedLoadClose GirWasmCarriedLoadX GirWasmCarriedStateOrigin GirWasmCarriedStateAlloc
  GirWasmPrimAll GirWasmFootSim.
Import GirWasm GirWasmProof.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** Provenance of a descriptor *)

Definition vrows (v : gv) : list gv := match v with GA l | GRef _ l | GL l => l | _ => [] end.

(** Global [g]'s own words in the locals [ls0]. *)
Definition gslice (ls0 : list val) (Gs : list (gty * nat)) (g : nat) (ws : list val) : Prop :=
  exists t k, nth_error Gs g = Some (t, k) /\ ws = lslice ls0 k (nflat t).

(** A carried table global read through its header (in memory [m0]). *)
Definition hload (m0 : N -> byte) (ls0 : list val) (Gs : list (gty * nat)) (g : nat) (ws : list val) : Prop :=
  exists te k p, nth_error Gs g = Some (YRef te, k) /\ lslice ls0 k 1 = [V32 p] /\
    ws = [V32 (ld m0 (Z.to_N p) 4); V32 (ld m0 (Z.to_N p + 4) 4)].

(** Born during a run that began at [lo], or the words of one of [gs]. *)
Definition dprov (lo : N) (m0 : N -> byte) (ls0 : list val) (Gs : list (gty * nat)) (gs : list nat)
    (m : N -> byte) (hp : N) (te : gty) (ws : list val) (v : gv) : Prop :=
  born_vector lo m hp (YV te) ws (GL (vrows v)) \/
  exists g, In g gs /\ (gslice ls0 Gs g ws \/ hload m0 ls0 Gs g ws).

(** ** The instances' normal runs *)

Lemma tolist_normal : forall M k s p cnt st F sf stf,
  nth_error (wm_funcs M) k = Some f_tolist ->
  step M (exec F M) (ICall k) s (rev [V32 p; V32 cnt] ++ st) = ONormal sf stf ->
  sf = s /\ stf = rev [V32 p; V32 cnt] ++ st.
Proof.
  intros M k s p cnt st F sf stf Fn Run.
  pose proof (tolist_step M k s p cnt st (Nat.max F 1) ltac:(lia) Fn) as E.
  rewrite (step_mono F (Nat.max F 1)) in E by (lia || (rewrite Run; discriminate)).
  rewrite Run in E. injection E as Es Et. destruct s. cbn in Es. auto.
Qed.

Lemma nil_r_normal : forall M k s p cnt st F sf stf,
  nth_error (wm_funcs M) k = Some f_nil_r ->
  step M (exec F M) (ICall k) s (rev ([V32 p; V32 cnt] ++ [V32 0%Z]) ++ st) = ONormal sf stf ->
  sf = s /\ stf = rev [V32 p; V32 cnt] ++ st.
Proof.
  intros M k s p cnt st F sf stf Fn Run.
  pose proof (nil_r_step M k s p cnt st (Nat.max F 1) ltac:(lia) Fn) as E.
  rewrite (step_mono F (Nat.max F 1)) in E by (lia || (rewrite Run; discriminate)).
  rewrite Run in E. injection E as Es Et. destruct s. cbn in Es. auto.
Qed.

Theorem mergevl_normal_origin : forall M minus ts k s st hp pa a pl l F sf stf,
  nth_error (wm_funcs M) 1 = Some f_strcmp ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_mergevl minus ts) ->
  forallb WasmRows.flat_col ts = true ->
  0 < msize (YT ts) -> msize (YT ts) < 2 ^ 31 ->
  arena (s_globals s) (s_mem s) hp ->
  rflat (mem_bytes (s_mem s)) hp (YV (YT ts)) [V32 pa; V32 (Z.of_nat (List.length a))] (GL a) ->
  rflat (mem_bytes (s_mem s)) hp (YL (YT ts)) [V32 pl] (GL l) ->
  step M (exec F M) (ICall k) s (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) = ONormal sf stf ->
  exists hp' p cnt,
    s_locals sf = s_locals s /\
    s_globals sf = V32 (Z.of_N hp') :: tl (s_globals s) /\
    stf = V32 cnt :: V32 p :: st /\
    arena (s_globals sf) (s_mem sf) hp' /\ hp <= hp' /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) /\
    rflat (mem_bytes (s_mem sf)) hp' (YV (YT ts)) [V32 p; V32 cnt] (GL (gm minus a l)) /\
    hp <= Z.to_N p /\ Z.to_N p + msize (YT ts) * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good (origin := fun _ _ => True) (YT ts) (mem_bytes (s_mem s)) hp (mem_bytes (s_mem sf)))
      (msize (YT ts)) (Z.to_N p) (gm minus a l).
Proof.
  intros M minus ts k [locs gs m] st hp pa a pl l F sf stf Str Alloc Fn Flat Pos Small Ar A B Run.
  cbn [s_globals s_locals s_mem] in *.
  pose proof Ar as Ar0. destruct Ar0 as (tail & -> & _).
  destruct A as (Pa & _ & Aa). destruct B as (Pl & Cl).
  set (fuel := Nat.max F (List.length a + List.length l + big + 10)).
  assert (Run' : step M (exec fuel M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: tail) m)
    (V32 pl :: V32 (Z.of_nat (List.length a)) :: V32 pa :: st) = ONormal sf stf).
  { rewrite (step_mono F fuel) by (unfold fuel; lia || (rewrite Run; discriminate)). exact Run. }
  assert (Oa : elems (fun _ _ => True) (msize (YT ts)) (Z.to_N pa) a).
  { apply elems_intro. intros; exact I. }
  assert (Ol : cells (fun _ _ => True) (mem_bytes m) hp (Z.to_N pl) l).
  { eapply cells_mono; [apply mono_refl | intros; exact I | exact Cl]. }
  destruct (vl_run (origin := fun _ _ => True) M ts minus Str Alloc Flat Pos Small k locs tail m hp pa a pl l st fuel
    Fn Ar ltac:(lia) Aa Oa ltac:(lia) Cl Ol ltac:(unfold fuel; lia))
    as [Trap | (m' & hp' & p & cnt & Result & Ar' & Grow & Same & Value & Fresh & Copies)].
  - rewrite Run' in Trap; discriminate.
  - rewrite Run' in Result. injection Result as -> ->.
    exists hp', p, cnt. cbn [s_locals s_globals s_mem tl].
    do 3 (split; [reflexivity |]).
    split; [exact Ar' |]. split; [exact Grow |]. split; [exact Same |].
    split; [exact Value |]. split; [exact Fresh |]. split; [| exact Copies].
    destruct Value as (_ & _ & [Count _] & Bound & _).
    unfold inb in Bound. rewrite Count, GirWasmTick.ZN_nat. exact Bound.
Qed.

Theorem arr_list_normal_origin : forall M te k s st hp pl l F sf stf,
  inline_tree te = true -> 0 < msize te -> msize te < 2 ^ 31 -> msize te mod 8 = 0 ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_arr_list te) ->
  arena (s_globals s) (s_mem s) hp ->
  rflat (mem_bytes (s_mem s)) hp (YL te) [V32 pl] (GL l) ->
  step M (exec F M) (ICall k) s (V32 pl :: st) = ONormal sf stf ->
  exists hp' p cnt,
    s_locals sf = s_locals s /\
    s_globals sf = V32 (Z.of_N hp') :: tl (s_globals s) /\
    stf = V32 cnt :: V32 p :: st /\
    arena (s_globals sf) (s_mem sf) hp' /\ hp <= hp' /\
    same_below hp (mem_bytes (s_mem s)) (mem_bytes (s_mem sf)) /\
    rflat (mem_bytes (s_mem sf)) hp' (YV te) [V32 p; V32 cnt] (GL l) /\
    hp <= Z.to_N p /\ Z.to_N p + msize te * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good (origin := fun _ _ => True) te (mem_bytes (s_mem s)) hp (mem_bytes (s_mem sf)))
      (msize te) (Z.to_N p) l.
Proof.
  intros M te k [locs gs m] st hp pl l F sf stf Inl Pos Small M8 Alloc Fn Ar Rl Run.
  cbn [s_globals s_locals s_mem] in *.
  pose proof Ar as Ar0. destruct Ar0 as (tail & -> & _).
  destruct Rl as (Pl & Cl).
  set (fuel := Nat.max F (2 * List.length l + big + 40)).
  assert (Run' : step M (exec fuel M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: tail) m)
    (V32 pl :: st) = ONormal sf stf).
  { rewrite (step_mono F fuel) by (unfold fuel; lia || (rewrite Run; discriminate)). exact Run. }
  assert (Ol : cells (fun _ _ => True) (mem_bytes m) hp (Z.to_N pl) l).
  { eapply cells_mono; [apply mono_refl | intros; exact I | exact Cl]. }
  destruct (arr_list_run (origin := fun _ _ => True) M te Inl Pos Small M8 k locs tail m hp pl l st fuel
    Alloc Fn Ar ltac:(lia) Cl Ol ltac:(unfold fuel; lia))
    as [Trap | (m' & hp' & p & cnt & Result & Ar' & Grow & Same & Value & Fresh & Copies)].
  - rewrite Run' in Trap; discriminate.
  - rewrite Run' in Result. injection Result as -> ->.
    exists hp', p, cnt. cbn [s_locals s_globals s_mem tl].
    do 3 (split; [reflexivity |]).
    split; [exact Ar' |]. split; [exact Grow |]. split; [exact Same |].
    split; [exact Value |]. split; [exact Fresh |]. split; [| exact Copies].
    destruct Value as (_ & _ & [Count _] & Bound & _).
    unfold inb in Bound. rewrite Count, GirWasmTick.ZN_nat. exact Bound.
Qed.


(** ** Instances of [proved_lib_st] on vectors of flat rows *)

Lemma merge_vec_inst_flat : forall minus ts a tb rt f,
  pl_inst proved_lib_st (mv_prim minus ts) [YV (YT a); tb] = Some (rt, f) ->
  forallb WasmRows.flat_col a = true ->
  rt = YV (YT a) /\
  ((tb = YV (YT a) /\ f = f_mergev minus a /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 32) \/
   (tb = YL (YT a) /\ f = f_mergevl minus a /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 31) \/
   (tb = YL YBot /\ f = f_nil_r)).
Proof.
  intros minus ts a tb rt f H Fl.
  change (proved_inst_st (mv_prim minus ts) [YV (YT a); tb] = Some (rt, f)) in H.
  unfold proved_inst_st in H.
  assert (Fr : forall b, WasmLib.flat_row a b = true -> b = a) by (intros b Hb; exact (proj1 (flat_row_eq _ _ Hb))).
  destruct tb as [| | | | | | |t|t|t|t|]; try (destruct minus; discriminate H).
  - (* a list *)
    destruct minus; cbn [mv_prim proved_inst st_inst] in H;
      destruct t as [| | | | |b| | | | | |]; try discriminate H;
      try (injection H as <- <-; split; [reflexivity | right; right; split; reflexivity]).
    all: destruct (ml_ready a b) eqn:Ml.
    all: try (apply ml_ready_spec in Ml as (-> & _ & Pos & Sm); injection H as <- <-;
              split; [reflexivity | right; left; repeat split; assumption]).
    all: exfalso; destruct (mll_ready a b) eqn:Mll; try discriminate H;
         apply mll_ready_spec in Mll as (-> & _ & Pos & Sm);
         unfold ml_ready in Ml; rewrite GirWasmProof.gty_eqb_refl, Fl in Ml;
         apply N.ltb_lt in Pos, Sm; rewrite Pos, Sm in Ml; discriminate Ml.
  - (* a vector *)
    destruct t as [| | | | |b| | | | | |];
      try (destruct minus; cbn [mv_prim proved_inst st_inst] in H; discriminate H).
    destruct minus; cbn [mv_prim proved_inst st_inst] in H;
      (destruct (WasmLib.flat_row a b && (0 <? msize (YT a))%N && (msize (YT a) <? 2 ^ 32)%N) eqn:R;
       [ injection H as <- <-; repeat rewrite andb_true_iff in R; destruct R as [[Frb Pos] Sm];
         rewrite (Fr _ Frb); apply N.ltb_lt in Pos, Sm; split; [reflexivity | left; repeat split; assumption]
       | exfalso; destruct (mll_ready a b) eqn:Mll; try discriminate H;
         apply mll_ready_spec in Mll as (-> & _ & Pos & Sm);
         unfold WasmLib.flat_row in R; rewrite GirWasmProof.gty_eqb_refl, Fl in R;
         apply N.ltb_lt in Pos; assert (Sm' : (msize (YT a) <? 2 ^ 32)%N = true) by (apply N.ltb_lt; lia);
         rewrite Pos, Sm' in R; discriminate R ]).
Qed.

(** Row types of flat columns, some possibly still bottom (a branch's
    type before it is joined with the other's). *)
Definition is_bot (t : gty) : bool := match t with YBot => true | _ => false end.
Definition flatish (a : list gty) : bool := forallb (fun t => WasmRows.flat_col t || is_bot t) a.

Lemma flat_flatish : forall a, forallb WasmRows.flat_col a = true -> flatish a = true.
Proof.
  intros a H. unfold flatish. rewrite forallb_forall in H |- *. intros t Ht. rewrite (H t Ht). reflexivity.
Qed.

Lemma flatish_cmp_flat : forall a, flatish a = true -> forallb cmp_col a = true -> forallb WasmRows.flat_col a = true.
Proof.
  intros a H C. unfold flatish in H. rewrite forallb_forall in H, C |- *. intros t Ht.
  specialize (H t Ht). specialize (C t Ht). destruct t; cbn in H, C |- *; try reflexivity; discriminate.
Qed.

Lemma merge_vec_inst_flatish : forall minus ts a tb rt f,
  pl_inst proved_lib_st (mv_prim minus ts) [YV (YT a); tb] = Some (rt, f) ->
  flatish a = true ->
  rt = YV (YT a) /\
  ((forallb WasmRows.flat_col a = true /\
      tb = YV (YT a) /\ f = f_mergev minus a /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 32) \/
   (forallb WasmRows.flat_col a = true /\
      tb = YL (YT a) /\ f = f_mergevl minus a /\ 0 < msize (YT a) /\ msize (YT a) < 2 ^ 31) \/
   (tb = YL YBot /\ f = f_nil_r)).
Proof.
  intros minus ts a tb rt f H Fi.
  destruct (forallb WasmRows.flat_col a) eqn:Fl.
  - destruct (merge_vec_inst_flat _ _ _ _ _ _ H Fl) as [Er C]. split; [exact Er |].
    destruct C as [C | [C | C]]; [left | right; left | right; right]; auto.
  - change (proved_inst_st (mv_prim minus ts) [YV (YT a); tb] = Some (rt, f)) in H.
    unfold proved_inst_st in H.
    assert (NoFr : forall b, WasmLib.flat_row a b = false).
    { intros b. unfold WasmLib.flat_row. rewrite Fl, andb_false_r. reflexivity. }
    destruct tb as [| | | | | | |t|t|t|t|]; try (destruct minus; discriminate H).
    + destruct minus; cbn [mv_prim proved_inst st_inst] in H;
        destruct t as [| | | | |b| | | | | |]; try discriminate H;
        try (injection H as <- <-; split; [reflexivity | right; right; split; reflexivity]).
      all: destruct (ml_ready a b) eqn:Ml;
        [ apply ml_ready_spec in Ml as (-> & Fl' & _); rewrite Fl in Fl'; discriminate Fl' |].
      all: destruct (mll_ready a b) eqn:Mll; try discriminate H;
        apply mll_ready_spec in Mll as (-> & Cm & _); rewrite (flatish_cmp_flat _ Fi Cm) in Fl; discriminate Fl.
    + destruct t as [| | | | |b| | | | | |];
        try (destruct minus; cbn [mv_prim proved_inst st_inst] in H; discriminate H).
      destruct minus; cbn [mv_prim proved_inst st_inst] in H; rewrite NoFr in H; cbn [andb] in H;
        (destruct (mll_ready a b) eqn:Mll; [| discriminate H]);
        apply mll_ready_spec in Mll as (-> & Cm & _); rewrite (flatish_cmp_flat _ Fi Cm) in Fl; discriminate Fl.
Qed.

Timeout 300 Print Assumptions merge_vec_inst_flatish.

Lemma ty_gty_flatish : forall ts, flatish (map ty_gty ts) = true -> forallb WasmRows.flat_col (map ty_gty ts) = true.
Proof.
  intros ts H. unfold flatish in H. rewrite forallb_forall in H |- *. intros t Ht.
  pose proof (H t Ht) as Hf. apply in_map_iff in Ht as [u [<- _]].
  destruct u; cbn in Hf |- *; try reflexivity; discriminate.
Qed.

Lemma sort_compile_flat : forall db Gs Rs ts e c a code c',
  cexp proved_lib_st db Gs Rs (XPrim (PSortRows ts) [e]) c = Some (YV (YT a), code, c') ->
  flatish a = true -> forallb WasmRows.flat_col a = true.
Proof.
  intros db Gs Rs ts e c a code c' Comp Fi.
  rewrite cexp_prim_gen in Comp by (intros x y [E _]; discriminate E).
  cbn [cexps] in Comp.
  destruct (cexp proved_lib_st db Gs Rs e c) as [[[t ce] ci]|]; [| discriminate].
  cbn beta iota in Comp. unfold cprim, cprim0 in Comp. cbn [reads_tables andb] in Comp.
  destruct (existsb (gty_eqb YBot) [t]); [injection Comp as Et _ _; discriminate Et |].
  unfold lib_call in Comp.
  destruct (pl_inst proved_lib_st (PSortRows ts) [t]) as [[r f]|] eqn:Inst; [| discriminate].
  injection Comp as -> _ _.
  change (proved_inst_st (PSortRows ts) [t] = Some (YV (YT a), f)) in Inst.
  unfold proved_inst_st in Inst.
  destruct (proved_inst (PSortRows ts) [t]) as [[r0 f0]|] eqn:E.
  - injection Inst as -> ->. unfold proved_inst in E.
    destruct t; try discriminate. destruct t as [| | | | |b| | | | | |]; try discriminate.
    destruct (forallb WasmRows.flat_col b && (0 <? msize (YT b))%N && (msize (YT b) <? 2 ^ 31)%N) eqn:R; [| discriminate].
    injection E as Eb _. subst.
    repeat rewrite andb_true_iff in R. tauto.
  - unfold st_inst in Inst. destruct t; try discriminate.
    destruct t as [| | | | |b| | | | | |]; try discriminate.
    + injection Inst as Ea _. subst. exact (ty_gty_flatish _ Fi).
    + destruct (sortl_ready b) eqn:Ready.
      * injection Inst as Ea _. subst.
        apply sortl_ready_spec in Ready as (Cm & _). exact (flatish_cmp_flat _ Fi Cm).
      * (* rows below the head's schema, sorted at the schema *)
        destruct (WasmPrimSortW.sortw_ready ts b); [| discriminate].
        injection Inst as Ea _. subst. exact (ty_gty_flatish _ Fi).
Qed.

Timeout 300 Print Assumptions sort_compile_flat.

(** ** Instances of [proved_lib_st] on vectors *)

Lemma nil_merge_inst : forall ts tb rt f,
  pl_inst proved_lib_st (PMergeRows ts) [YL YBot; tb] = Some (rt, f) ->
  (exists t, tb = YV t /\ rt = YV t /\ f = f_nil_l false) \/ (exists t, tb = YL t /\ rt = YL t /\ f = f_nil_ll false).
Proof.
  intros ts tb rt f H.
  change (proved_inst_st (PMergeRows ts) [YL YBot; tb] = Some (rt, f)) in H.
  unfold proved_inst_st, proved_inst, st_inst in H.
  destruct tb as [| | | | | | |t|t|t|t|]; try discriminate H.
  - destruct t; injection H as <- <-; right; eauto.
  - injection H as <- <-; left; eauto.
Qed.

Lemma tolist_inst : forall t rt f, pl_inst proved_lib_st PToList [t] = Some (rt, f) ->
  exists x, t = YA x /\ rt = YV x /\ f = f_tolist.
Proof.
  intros t rt f H.
  change (proved_inst_st PToList [t] = Some (rt, f)) in H.
  unfold proved_inst_st, proved_inst, st_inst in H.
  destruct t; try discriminate. injection H as <- <-. eauto.
Qed.

Timeout 300 Print Assumptions merge_vec_inst_flat.

(** ** A carried table's view through its header *)

Lemma view_ref_words : forall M run x c vc c1 s p st cE (P : state -> list val -> Prop),
  view_args [YRef x] c = (vc, c1) -> ext c1 cE -> map typeof (s_locals s) = c_locals cE ->
  (0 <= p < 2 ^ 32)%Z -> Z.to_N p + 8 <= mem_size (s_mem s) ->
  (forall ls', map typeof ls' = map typeof (s_locals s) -> frame (length (c_locals c)) (s_locals s) ls' ->
     P (with_locals s ls')
       (rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p) 4); V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)] ++ st)) ->
  wp M run vc s (V32 p :: st) P.
Proof.
  intros M run x c vc c1 s p st cE P Hv Ext Ty Hp Hb HP.
  unfold view_args in Hv. cbn [fresh_many map as_arr fresh fst snd] in Hv.
  injection Hv as <- <-.
  set (k1 := length (c_locals c)) in *.
  set (k2 := length (c_locals c ++ flat (YRef x))).
  cbn [set_all combine flat_map app coerce].
  assert (Ext1 : ext (mk_cst ((c_locals c ++ flat (YRef x)) ++ flat (YA x)) (c_data c) (c_insts c)) cE) by exact Ext.
  destruct Ext as [[extra Ex] _]. cbn [c_locals] in Ex.
  assert (Len : (k2 + 2 <= length (s_locals s))%nat).
  { rewrite <- (length_map typeof (s_locals s)), Ty, Ex. unfold k2. rewrite !length_app. cbn. lia. }
  assert (T1 : nth_error (map typeof (s_locals s)) k1 = Some I32).
  { rewrite Ty, Ex. rewrite <- !app_assoc. unfold k1. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  assert (T2 : nth_error (map typeof (s_locals s)) k2 = Some I32).
  { rewrite Ty, Ex. unfold k2. rewrite <- app_assoc. rewrite nth_error_app2 by (rewrite ?length_app; cbn [flat List.length]; lia).
    rewrite Nat.sub_diag. reflexivity. }
  rewrite nth_error_map in T1, T2.
  destruct (nth_error (s_locals s) k1) as [w1|] eqn:E1; [| discriminate]. injection T1 as T1.
  destruct (nth_error (s_locals s) k2) as [w2|] eqn:E2; [| discriminate]. injection T2 as T2.
  assert (K12 : k1 <> k2) by (unfold k1, k2; rewrite length_app; cbn; lia).
  unfold set_vars, get_vars. cbn [List.seq map app nflat flat List.length Nat.add].
  rewrite ?Nat.add_0_r.
  apply wp_lset with (w := w1); [exact E1 | rewrite T1; reflexivity |].
  apply wp_lget with (w := V32 p); [cbn [with_locals s_locals]; apply nth_error_lset1_same; (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia) |].
  set (l1 := lset (s_locals s) k1 [V32 p]).
  apply wp_lset with (w := w2).
  { cbn [with_locals s_locals]. unfold l1. rewrite nth_error_lset1_other by (first [(unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia) | unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia]).
    exact E2. }
  { rewrite T2. reflexivity. }
  apply wp_lget with (w := V32 p).
  { cbn [with_locals s_locals]. apply nth_error_lset1_same. unfold l1. rewrite lset1_length by (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia).
    unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia. }
  apply wp_load32; [exact Hp | cbn [with_locals s_mem]; lia |].
  apply wp_lget with (w := V32 p).
  { cbn [with_locals s_locals]. apply nth_error_lset1_same. unfold l1. rewrite lset1_length by (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia).
    unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia. }
  apply wp_load32; [exact Hp | cbn [with_locals s_mem]; lia |].
  apply wp_nil. cbn [with_locals s_mem s_locals].
  rewrite N.add_0_r. cbn [rev app].
  apply HP.
  - unfold l1. rewrite typeof_lset with (w := w2).
    + rewrite typeof_lset with (w := w1); [reflexivity | exact E1 | rewrite T1; reflexivity].
    + rewrite nth_error_lset1_other by (first [(unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia) | unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia]). exact E2.
    + rewrite T2. reflexivity.
  - unfold l1. intros i Hi. rewrite nth_error_lset1_other.
    + rewrite nth_error_lset1_other; [reflexivity | (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia) | unfold k1 in *; lia].
    + rewrite lset1_length by (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia). (unfold k1, k2 in *; rewrite ?length_app in *; cbn [flat List.length] in *; lia).
    + unfold k2. rewrite length_app. unfold k1 in *. lia.
Qed.

Timeout 300 Print Assumptions view_ref_words.

(** ** Vector pipelines *)

(** A vector computed from tables named by globals [gs]: a table's rows as
    a vector, a merge whose first argument is such a pipeline, a merge into
    the empty list, or a sort. *)
Inductive vpipe : list nat -> ge -> Prop :=
| vp_tolist : forall g, vpipe [g] (XPrim PToList [XGlob g])
| vp_merge : forall gs minus ts a b, vpipe gs a -> okA b = true -> vpipe gs (XPrim (mv_prim minus ts) [a; b])
| vp_nilmerge : forall gs ts b, vpipe gs b -> vpipe gs (XPrim (PMergeRows ts) [XNil; b])
| vp_sort : forall ts e, okA e = true -> vpipe [] (XPrim (PSortRows ts) [e]).

Lemma vpipe_okA : forall gs e, vpipe gs e -> okA e = true.
Proof.
  intros gs e P. induction P; cbn [okA prim_okA2 prim_okA forallb]; try reflexivity.
  - destruct minus; cbn [mv_prim prim_okA2 prim_okA]; rewrite IHP, H; reflexivity.
  - rewrite IHP. reflexivity.
  - rewrite H. reflexivity.
Qed.

Lemma dprov_frame : forall lo m0 ls0 Gs gs m hp te ws v m' hp',
  rflat m hp (YV te) ws (GL (vrows v)) -> mono m m' hp hp' ->
  dprov lo m0 ls0 Gs gs m hp te ws v -> dprov lo m0 ls0 Gs gs m' hp' te ws v.
Proof.
  intros lo m0 ls0 Gs gs m hp te ws v m' hp' R Mo [B | S].
  - left. eapply born_vector_frame; eauto.
  - right. exact S.
Qed.

Lemma dprov_lower : forall lo lo' m0 ls0 Gs gs m hp te ws v, lo' <= lo ->
  dprov lo m0 ls0 Gs gs m hp te ws v -> dprov lo' m0 ls0 Gs gs m hp te ws v.
Proof.
  intros lo lo' m0 ls0 Gs gs m hp te ws v Le [B | S].
  - left. exact (born_vector_lower _ _ _ _ _ _ _ Le B).
  - right. exact S.
Qed.

Lemma dprov_incl : forall lo m0 ls0 Gs gs gs' m hp te ws v, incl gs gs' ->
  dprov lo m0 ls0 Gs gs m hp te ws v -> dprov lo m0 ls0 Gs gs' m hp te ws v.
Proof.
  intros lo m0 ls0 Gs gs gs' m hp te ws v I [B | (g & Hg & S)]; [left; exact B |].
  right. exists g. split; [exact (I g Hg) | exact S].
Qed.

(** A vector's rflat as the rows of its value. *)
Lemma rflat_YV_vrows : forall m lim te ws v, rflat m lim (YV te) ws v -> rflat m lim (YV te) ws (GL (vrows v)).
Proof.
  intros m lim te ws v H. destruct (rflat_YV_ws _ _ _ _ _ H) as (p & c & l & -> & ->). exact H.
Qed.

(** A compiled expression's run, by the simulation. *)
Lemma sim_run : forall L, lib_ok alloc L -> forall db e Gs Rs c t code c' M F cE G rho s st hp sf stf,
  okA e = true -> cexp L db Gs Rs e c = Some (t, code, c') -> ext c' cE ->
  minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\ exists hp' v ws, grown (length (c_locals c)) hp s hp' sf /\
    stf = rev ws ++ st /\ geval G rho e = Some v /\ rflat (mem_bytes (s_mem sf)) hp' t ws v.
Proof.
  intros L Lib db e Gs Rs c t code c' M F cE G rho s st hp sf stf Good Comp Ext Inv Run.
  destruct (sim_all_ok L Lib db e Good _ _ _ _ _ _ Comp) as [_ W].
  destruct (cl_wp_run _ _ _ _ _ _ _ _ (W M F G rho s st hp cE Ext Inv) Run)
    as (Ty & hp' & Gr & v & ws & Ev & Stack & Rv).
  split; [exact Ty |]. exists hp', v, ws. auto.
Qed.

Lemma merge_vec_rt : forall minus ts x tb rt f,
  pl_inst proved_lib_st (mv_prim minus ts) [YV x; tb] = Some (rt, f) -> rt = YV x.
Proof.
  intros minus ts x tb rt f H.
  change (proved_inst_st (mv_prim minus ts) [YV x; tb] = Some (rt, f)) in H.
  unfold proved_inst_st in H.
  destruct (proved_inst (mv_prim minus ts) [YV x; tb]) as [[rt0 f0]|] eqn:E0.
  - injection H as <- <-. rename E0 into H.
    destruct minus; cbn [mv_prim proved_inst] in H;
      destruct x as [| | | | |a| | | | | |]; destruct tb as [| | | | | | |t|t|t|t|]; try discriminate H;
      try (destruct t as [| | | | |b| | | | | |]; try discriminate H);
      repeat match type of H with
      | (if ?c then _ else _) = Some _ => let E := fresh "E" in destruct c eqn:E; try discriminate H
      end;
      injection H; intros; subst; reflexivity.
  - clear E0. destruct minus; cbn [mv_prim st_inst] in H;
      destruct x as [| | | | |a| | | | | |]; destruct tb as [| | | | | | |t|t|t|t|]; try discriminate H;
      try (destruct t as [| | | | |b| | | | | |]; try discriminate H);
      repeat match type of H with
      | (if ?c then _ else _) = Some _ => let E := fresh "E" in destruct c eqn:E; try discriminate H
      end;
      injection H; intros; subst; reflexivity.
Qed.

Lemma vpipe_type : forall db gs e, vpipe gs e ->
  forall Gs Rs c t code c', cexp proved_lib_st db Gs Rs e c = Some (t, code, c') ->
  t = YBot \/ exists x, t = YV x.
Proof.
  intros db gs e P. induction P as [g | gs minus ts ea eb Pa IH Gb | gs ts eb Pb IH | ts e Ge];
    intros Gs Rs c t code c' Comp.
  - rewrite cexp_prim_gen in Comp by (intros a b [E _]; discriminate E).
    cbn [cexps cexp] in Comp. destruct (nth_error Gs g) as [[tg kg]|]; [| discriminate]. cbn [obind] in Comp.
    unfold cprim in Comp. cbn [reads_tables andb existsb orb] in Comp.
    destruct (is_ref tg) eqn:Rf.
    + destruct (view_args [tg] c) as [vc c1]. unfold cprim0 in Comp.
      destruct tg; try discriminate Rf. cbn [map as_arr existsb gty_eqb orb] in Comp.
      unfold lib_call in Comp. destruct (pl_inst proved_lib_st PToList [YA tg]) as [[rt f]|] eqn:I; [| discriminate].
      destruct (tolist_inst _ _ _ I) as (x & _ & -> & _). injection Comp as <- _ _. right; eauto.
    + unfold cprim0 in Comp. destruct (existsb (gty_eqb YBot) [tg]) eqn:Bt; [injection Comp as <- _ _; left; reflexivity |].
      destruct tg; try discriminate Bt; unfold lib_call in Comp;
        (destruct (pl_inst proved_lib_st PToList [_]) as [[rt f]|] eqn:I; [| discriminate]);
        destruct (tolist_inst _ _ _ I) as (x & _ & -> & _); injection Comp as <- _ _; right; eauto.
  - destruct (gty_eqb t YBot) eqn:Bt; [left; exact (GirWasmProof.gty_eqb_eq _ _ Bt) |].
    assert (NB : t <> YBot) by (intros ->; discriminate Bt).
    destruct (merge_compile_inv _ _ _ _ _ _ _ _ _ _ _ _ Comp NB)
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & _ & _).
    destruct (IH _ _ _ _ _ _ Ea) as [-> | [x ->]]; [contradiction |].
    right. exists x. exact (merge_vec_rt _ _ _ _ _ _ Inst).
  - destruct (gty_eqb t YBot) eqn:Bt; [left; exact (GirWasmProof.gty_eqb_eq _ _ Bt) |].
    assert (NB : t <> YBot) by (intros ->; discriminate Bt).
    destruct (merge_compile_inv _ _ _ _ false _ _ _ _ _ _ _ Comp NB)
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & _ & _).
    cbn [cexp] in Ea. injection Ea as <- _ _.
    destruct (IH _ _ _ _ _ _ Eb) as [-> | [x ->]]; [contradiction |].
    destruct (nil_merge_inst _ _ _ _ Inst) as [(y & Ey & -> & _) | (y & Ey & _)]; [right; eauto | discriminate Ey].
  - destruct (gty_eqb t YBot) eqn:Bt; [left; exact (GirWasmProof.gty_eqb_eq _ _ Bt) |].
    assert (NB : t <> YBot) by (intros ->; discriminate Bt).
    destruct (sortrows_compile_inv _ _ _ _ _ _ _ _ _ Comp NB) as (a & ti & f & ce & ci & _ & -> & _).
    right; eauto.
Qed.

Timeout 300 Print Assumptions vpipe_type.

Lemma seq1_call : forall M run k s st sf stf,
  seq (step M run) [ICall k] s st = ONormal sf stf -> step M run (ICall k) s st = ONormal sf stf.
Proof.
  intros M run k s st sf stf H. cbn [seq] in H.
  destruct (step M run (ICall k) s st); try discriminate; exact H.
Qed.

Lemma rev_words : forall (ws ws' st : list val), rev ws ++ st = rev ws' ++ st -> ws = ws'.
Proof.
  intros ws ws' st E. apply app_inv_tail in E.
  rewrite <- (rev_involutive ws), <- (rev_involutive ws'), E. reflexivity.
Qed.

Lemma lib_funcs_st : forall M cE, mod_ok proved_lib_st M cE ->
  nth_error (wm_funcs M) 1 = Some f_strcmp /\ nth_error (wm_funcs M) 0 = Some alloc.
Proof.
  intros M cE Mod. split; [| exact (mod_ok_alloc _ _ _ Mod)].
  eapply lib_prefix_funcs; [eapply mod_ok_prefix; exact Mod | reflexivity].
Qed.

Theorem vpipe_prov : forall db gs e, vpipe gs e ->
  forall Gs Rs c a code c' M F cE G rho s st hp sf stf,
  flatish a = true ->
  cexp proved_lib_st db Gs Rs e c = Some (YV (YT a), code, c') -> ext c' cE ->
  minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c)) hp s ->
  seq (step M (exec F M)) code s st = ONormal sf stf ->
  map typeof (s_locals sf) = c_locals cE /\
  exists hp' v ws, grown (length (c_locals c)) hp s hp' sf /\ stf = rev ws ++ st /\ geval G rho e = Some v /\
    rflat (mem_bytes (s_mem sf)) hp' (YV (YT a)) ws v /\
    dprov hp (mem_bytes (s_mem s)) (s_locals s) Gs gs (mem_bytes (s_mem sf)) hp' (YT a) ws v.
Proof.
  intros db gs e P. induction P as [g | gs minus ts ea eb Pa IH Gb | gs ts eb Pb IH | ts e Ge];
    intros Gs Rs c a code c' M F cE G rho s st hp sf stf Fl Comp Ext Inv Run.
  - (* a table's rows *)
    assert (Good : okA (XPrim PToList [XGlob g]) = true) by reflexivity.
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf Good Comp Ext Inv Run)
      as (TyF & hp' & v & ws & Gr & Stack & Ev & Rv).
    split; [exact TyF |]. exists hp', v, ws. do 4 (split; [assumption |]).
    pose proof (proj1 (sim_all_ok _ proved_lib_st_ok db _ Good _ _ _ _ _ _ Comp)) as Xc.
    right. exists g. split; [left; reflexivity |].
    rewrite cexp_prim_gen in Comp by (intros a0 b0 [E _]; discriminate E).
    cbn [cexps cexp] in Comp. destruct (nth_error Gs g) as [[tg kg]|] eqn:Eg; [| discriminate]. cbn [obind] in Comp.
    pose proof Inv as (Mod & Ty & Ar & Dat & Env & _ & BG & _).
    destruct (menv_nth _ _ _ _ _ _ _ Env Eg) as (vg & Evg & Rg). unfold gloc in Rg. cbn [fst snd] in Rg.
    unfold cprim in Comp. cbn [reads_tables andb existsb orb] in Comp.
    assert (Kg : (kg + nflat tg <= length (s_locals s))%nat).
    { unfold mbound in BG. rewrite Forall_forall in BG. pose proof (BG _ (nth_error_In _ _ Eg)) as B0. cbn [fst snd] in B0.
      pose proof (ext_length _ _ (ext_trans _ _ _ Xc Ext)) as Lc.
      rewrite <- (length_map typeof (s_locals s)), Ty. lia. }
    destruct (is_ref tg) eqn:Rf.
    + (* a carried table, read through its header *)
      destruct tg; try discriminate Rf.
      destruct (view_args [YRef tg] c) as [vc c1] eqn:Ev'.
      unfold cprim0 in Comp. cbn [map as_arr existsb gty_eqb orb] in Comp. unfold lib_call in Comp.
      destruct (pl_inst proved_lib_st PToList [YA tg]) as [[rt f]|] eqn:I; [| discriminate].
      destruct (tolist_inst _ _ _ I) as (x & Ex & -> & ->). injection Ex as <-.
      injection Comp as Et <- <-.
      right. unfold hload.
      destruct (lslice (s_locals s) kg (nflat (YRef tg))) as [|[p|p] [|]] eqn:Sl;
        destruct vg; cbn [rflat] in Rg; try contradiction.
      destruct Rg as [Pp Hd]. unfold hdr in Hd. destruct Hd as (_ & Ib & _).
      exists tg, kg, p. split; [exact Eg |]. split; [exact Sl |].
      pose proof (arena_facts _ _ _ Ar) as (Hm & _ & _). unfold inb in Ib.
      assert (Ext1 : ext c1 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
      lazymatch type of Run with seq ?R ?code0 s st = ?o =>
        change (seq R (get_vars kg (nflat (YRef tg)) ++ (vc ++ [ICall (inst_base proved_lib_st + length (c_insts c1))])) s st = o) in Run end.
      destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
      assert (W1 : wp M (exec F M) (get_vars kg (nflat (YRef tg))) s st
        (fun s' st' => s' = s /\ st' = V32 p :: st)).
      { rewrite <- (app_nil_r (get_vars _ _)). apply wp_get_vars; [exact Kg |]. rewrite Sl. apply wp_nil. auto. }
      destruct (cl_wp_run _ _ _ _ _ _ _ _ W1 R1) as [-> ->].
      destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
      pose proof (fun Q => view_ref_words M (exec F M) tg c vc c1 s p st cE Q Ev' Ext1 Ty Pp ltac:(lia)) as VW.
      pose proof (cl_wp_run _ _ _ _ _ _ _ _
        (VW (fun s' st' => st' = rev [V32 (ld (mem_bytes (s_mem s)) (Z.to_N p) 4);
                                     V32 (ld (mem_bytes (s_mem s)) (Z.to_N p + 4) 4)] ++ st)
            (fun ls' _ _ => eq_refl)) R2) as E2. cbv beta in E2. subst st2.
      apply seq1_call in R3.
      destruct (tolist_normal _ _ _ _ _ _ _ _ _ (mod_ok_inst _ _ _ _ _ Mod Ext) R3) as [_ Out].
      rewrite Stack in Out. apply rev_words in Out. exact Out.
    + (* an array: its own words *)
      left. unfold gslice. exists tg, kg. split; [exact Eg |].
      unfold cprim0 in Comp.
      destruct (existsb (gty_eqb YBot) [tg]) eqn:Bt; [injection Comp as Et _ _; discriminate Et |].
      unfold lib_call in Comp.
      destruct (pl_inst proved_lib_st PToList [tg]) as [[rt f]|] eqn:I; [| discriminate].
      destruct (tolist_inst _ _ _ I) as (x & -> & -> & ->).
      injection Comp as Et <- <-.
      lazymatch type of Run with seq ?R ?code0 s st = ?o =>
        change (seq R (get_vars kg (nflat (YA x)) ++ [ICall (inst_base proved_lib_st + length (c_insts c))]) s st = o) in Run end.
      destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R2).
      assert (W1 : wp M (exec F M) (get_vars kg (nflat (YA x))) s st
        (fun s0 st0 => s0 = s /\ st0 = rev (lslice (s_locals s) kg (nflat (YA x))) ++ st))
        by (rewrite <- (app_nil_r (get_vars _ _)); apply wp_get_vars; [exact Kg | apply wp_nil; auto]).
      destruct (cl_wp_run _ _ _ _ _ _ _ _ W1 R1) as [-> ->].
      apply seq1_call in R2.
      destruct (lslice (s_locals s) kg (nflat (YA x))) as [|[p|p] [|[c0|c0] [|]]] eqn:Sl;
        destruct vg; cbn [rflat] in Rg; try contradiction;
        destruct (tolist_normal _ _ _ _ _ _ _ _ _ (mod_ok_inst _ _ _ _ _ Mod Ext) R2) as [_ Out];
        rewrite Stack in Out; apply rev_words in Out; exact Out.
  - (* a merge *)
    pose proof (vpipe_okA _ _ (vp_merge _ minus ts _ _ Pa Gb)) as Good.
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf Good Comp Ext Inv Run)
      as (TyF & hp' & v & ws & Gr & Stack & Ev & Rv).
    split; [exact TyF |]. exists hp', v, ws. do 4 (split; [assumption |]).
    destruct (merge_compile_inv _ _ _ _ _ _ _ _ _ _ _ _ Comp ltac:(discriminate))
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & -> & ->).
    destruct (vpipe_type _ _ _ Pa _ _ _ _ _ _ Ea) as [-> | [x ->]]; [contradiction |].
    pose proof (merge_vec_rt _ _ _ _ _ _ Inst) as Ex. injection Ex as <-.
    destruct (merge_vec_inst_flatish _ _ _ _ _ _ Inst Fl) as [_ Cases].
    pose proof Inv as (Mod & _).
    destruct (lib_funcs_st _ _ Mod) as [Str Alc].
    pose proof (mod_ok_inst _ _ _ _ _ Mod Ext) as Fn.
    assert (Xa : ext c c1) by exact (proj1 (sim_all_ok _ proved_lib_st_ok db ea (vpipe_okA _ _ Pa) _ _ _ _ _ _ Ea)).
    assert (Xb : ext c1 c2) by exact (proj1 (sim_all_ok _ proved_lib_st_ok db eb Gb _ _ _ _ _ _ Eb)).
    assert (Ext2 : ext c2 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
    assert (Ext1 : ext c1 cE) by (eapply ext_trans; eassumption).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
    destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
    apply seq1_call in R3.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl Ea Ext1 Inv R1)
      as (Ty1 & hpa & va & wsa & Gra & St1 & Eva & Rva & Da).
    assert (Inv1 : minv proved_lib_st db M cE Gs Rs G rho (length (c_locals c1)) hpa s1)
      by (eapply minv_after; [exact Inv | exact (ext_length _ _ Xa) | exact Ty1 | exact Gra]).
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s1 st1 hpa s2 st2 Gb Eb Ext2 Inv1 R2)
      as (Ty2 & hpb & vb & wsb & Grb & St2 & Evb & Rvb).
    pose proof (proj2 (proj2 (proj2 Grb))) as Mo12.
    assert (EvE : geval G rho (XPrim (mv_prim minus ts) [ea; eb]) = prim_sem (mv_prim minus ts) [va; vb]).
    { rewrite geval_prim. cbn [gevals]. rewrite Eva, Evb. reflexivity. }
    rewrite EvE in Ev.
    destruct (rflat_YV' _ _ _ _ _ Rva) as (pa & ca0 & la & -> & -> & Pa0 & Aa).
    pose proof Aa as [[Ca _] _]. subst ca0.
    assert (Ar2 : arena (s_globals s2) (s_mem s2) hpb) by exact (proj1 (proj2 (proj2 Grb))).
    assert (Ra2 : rflat (mem_bytes (s_mem s2)) hpb (YV (YT a)) [V32 pa; V32 (Z.of_nat (List.length la))] (GL la))
      by (eapply rflat_mono; [exact Mo12 | exact Rva]).
    destruct Cases as [(Fl1 & -> & -> & Pos & Sm) | [(Fl1 & -> & -> & Pos & Sm) | (-> & ->)]].
    + (* a fresh merge of two vectors *)
      destruct (rflat_YV' _ _ _ _ _ Rvb) as (pb & cb0 & lb & -> & -> & _ & _).
      rewrite St1 in St2. subst st2.
      replace (rev [V32 pb; V32 cb0] ++ rev [V32 pa; V32 (Z.of_nat (List.length la))] ++ st)
        with (rev ([V32 pa; V32 (Z.of_nat (List.length la))] ++ [V32 pb; V32 cb0]) ++ st) in R3
        by (rewrite rev_app_distr, <- app_assoc; reflexivity).
      destruct (mergev_normal_origin M minus a _ s2 st hpb pa _ la pb cb0 lb F sf stf Str Alc Fn Fl1 Pos Sm Ar2 Ra2 Rvb R3)
        as (hp3 & cnt & Loc & Glo & Out & Ar3 & Le3 & Same3 & Res3 & Cap3 & Copies).
      assert (Eh : hp' = hp3) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar3]). subst hp3.
      rewrite Stack in Out. apply rev_words in Out. subst ws.
      cbn [prim_sem] in Ev. rewrite ml_sem in Ev. injection Ev as <-.
      left. exists (YT a), (Z.of_N hpb), cnt, (gm minus la lb), (mem_bytes (s_mem s2)), hpb.
      cbn [vrows]. do 3 (split; [reflexivity |]). rewrite N2Z.id.
      pose proof (proj2 (proj2 (proj2 (proj2 Gra)))) as Le1. pose proof (proj2 (proj2 (proj2 (proj2 Grb)))) as Le2.
      split; [lia |]. split; [exact Cap3 |]. split; [lia |]. split; [exact Same3 |].
      apply elems_intro. intros j x E. eapply row_origin_forget. exact (elems_nth' _ _ _ _ _ _ Copies E).
    + (* a fresh merge of a vector and a list *)
      destruct (rflat_YL_ws _ _ _ _ _ Rvb) as (pl & lb & -> & ->).
      rewrite St1 in St2. subst st2. cbn [rev app] in R3.
      destruct (mergevl_normal_origin M minus a _ s2 st hpb pa la pl lb F sf stf Str Alc Fn Fl1 Pos Sm Ar2 Ra2 Rvb R3)
        as (hp3 & p & cnt & Loc & Glo & Out & Ar3 & Le3 & Same3 & Res3 & Fresh3 & Cap3 & Copies).
      assert (Eh : hp' = hp3) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar3]). subst hp3.
      rewrite Stack in Out. change (V32 cnt :: V32 p :: st) with (rev [V32 p; V32 cnt] ++ st) in Out.
      apply rev_words in Out. subst ws.
      rewrite ml_sem in Ev. injection Ev as <-.
      left. exists (YT a), p, cnt, (gm minus la lb), (mem_bytes (s_mem s2)), hpb.
      cbn [vrows]. do 3 (split; [reflexivity |]).
      pose proof (proj2 (proj2 (proj2 (proj2 Gra)))) as Le1. pose proof (proj2 (proj2 (proj2 (proj2 Grb)))) as Le2.
      split; [lia |]. split; [exact Cap3 |]. split; [exact Fresh3 |]. split; [exact Same3 | exact Copies].
    + (* the empty list: the first argument *)
      destruct (rflat_nil _ _ _ _ Rvb) as [-> ->].
      rewrite St1 in St2. subst st2.
      replace (rev [V32 0%Z] ++ rev [V32 pa; V32 (Z.of_nat (List.length la))] ++ st)
        with (rev ([V32 pa; V32 (Z.of_nat (List.length la))] ++ [V32 0%Z]) ++ st) in R3
        by (rewrite rev_app_distr, <- app_assoc; reflexivity).
      destruct (nil_r_normal _ _ _ _ _ _ _ _ _ Fn R3) as [-> Out].
      assert (Eh : hp' = hpb) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact Ar2]). subst hp'.
      rewrite Stack in Out. apply rev_words in Out. subst ws.
      rewrite nil_r_sem in Ev. injection Ev as <-.
      eapply dprov_frame; [exact (rflat_YV_vrows _ _ _ _ _ Rva) | exact Mo12 | exact Da].
  - (* a merge into the empty list *)
    pose proof (vpipe_okA _ _ (vp_nilmerge _ ts _ Pb)) as Good.
    destruct (sim_run proved_lib_st proved_lib_st_ok db _ _ _ _ _ _ _ M F cE G rho s st hp sf stf Good Comp Ext Inv Run)
      as (TyF & hp' & v & ws & Gr & Stack & Ev & Rv).
    split; [exact TyF |]. exists hp', v, ws. do 4 (split; [assumption |]).
    change (PMergeRows ts) with (mv_prim false ts) in Comp.
    destruct (merge_compile_inv _ _ _ _ _ _ _ _ _ _ _ _ Comp ltac:(discriminate))
      as (ta & tb & ca & cb & c1 & c2 & f & Ea & Eb & Ta & Tb & Inst & -> & ->).
    cbn [cexp] in Ea. injection Ea as <- <- <-.
    destruct (vpipe_type _ _ _ Pb _ _ _ _ _ _ Eb) as [-> | [x ->]]; [contradiction |].
    destruct (nil_merge_inst _ _ _ _ Inst) as [(y & Ey & Er & ->) | (y & Ey & _)]; [| discriminate Ey].
    injection Ey as <-. injection Er as <-.
    pose proof Inv as (Mod & _).
    pose proof (mod_ok_inst _ _ _ _ _ Mod Ext) as Fn.
    assert (Ext2 : ext c2 cE) by (eapply ext_trans; [apply ext_inst | exact Ext]).
    destruct (cl_run_app _ _ _ _ _ _ _ _ Run) as (s1 & st1 & R1 & R').
    cbn [seq step exec_basic] in R1. injection R1 as <- <-.
    destruct (cl_run_app _ _ _ _ _ _ _ _ R') as (s2 & st2 & R2 & R3).
    apply seq1_call in R3.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fl Eb Ext2 Inv R2)
      as (Ty2 & hpb & vb & wsb & Grb & St2 & Evb & Rvb & Db).
    destruct (rflat_YV_ws _ _ _ _ _ Rvb) as (pb & cb0 & lb & -> & ->).
    subst st2.
    change (rev [V32 pb; V32 cb0] ++ V32 (wrap I32 0) :: st) with (rev ([V32 0%Z] ++ [V32 pb; V32 cb0]) ++ st) in R3.
    destruct (nil_l_normal _ _ _ _ _ _ _ _ _ Fn R3) as [-> Out].
    assert (Eh : hp' = hpb) by (eapply GirWasmFootSim.arena_top; [exact (proj1 (proj2 (proj2 Gr))) | exact (proj1 (proj2 (proj2 Grb)))]).
    subst hp'.
    rewrite Stack in Out. apply rev_words in Out. subst ws.
    rewrite geval_prim in Ev. cbn [gevals] in Ev. rewrite Evb in Ev.
    cbn [geval] in Ev. pose proof (nil_l_sem false ts lb) as Nl. cbn [mv_prim] in Nl. rewrite Nl in Ev.
    injection Ev as <-. exact Db.
  - (* a sort *)
    pose proof (vpipe_okA _ _ (vp_sort ts e Ge)) as Good.
    destruct (compiled_sortrows_born db Gs Rs ts e c (YV (YT a)) code c' M F cE G rho s st hp sf stf Ge ltac:(discriminate)
      ltac:(intros a0 E0; injection E0 as <-; exact (sort_compile_flat _ _ _ _ _ _ _ _ _ Comp Fl)) Comp Ext Inv Run)
      as (TyF & hp' & Gr & v & ws & Ev & Stack & Rv & Born).
    split; [exact TyF |]. exists hp', v, ws. do 4 (split; [assumption |]).
    left. destruct (rflat_YV_ws _ _ _ _ _ Rv) as (p & c0 & l & -> & ->). exact Born.
Qed.

Timeout 300 Print Assumptions vpipe_prov.
