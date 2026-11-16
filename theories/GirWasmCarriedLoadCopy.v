(** * Byte provenance through the generated load's list-to-array call

    The host snapshot is older than the list cells consumed by PArr.
    Keep both copy steps: a value/footprint contract alone loses this
    information. These lemmas are executable-call companions, not a
    replacement hypothesis for load_copy_provenance. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFrag GirWasmMem
  GirWasmCarried GirWasmCarriedLoadOwn GirWasmCarriedImg GirWasmPrimFoot
  WasmPrims WasmBridge WasmRows WasmMergeV WasmRowOrigin WasmArrList WasmLib.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

(** PRowEnc is a no-op on the native host layout. Its source row already
    has precisely the header-safe origin needed by load_copies. *)
Lemma load_raw_row_origin : forall tys a b m hp src vs gs,
  rY a b m hp (YRaw tys) src (GL (map GRaw vs)) ->
  row_enc tys vs = Some gs ->
  RowOrigin.good (origin := rY a b m hp (tab_ty tys))
    (tab_ty tys) m hp m src (GT gs).
Proof.
  intros tys a b m hp src vs gs (gs' & [vs' [Raw Enc]] & Fields & Outside) E.
  rewrite GirWasmRow.raws_map_raw in Raw. injection Raw as <-.
  rewrite E in Enc. injection Enc as <-.
  assert (Row : rY a b m hp (tab_ty tys) src (GT gs)).
  { unfold tab_ty. cbn [rY]. apply rY_flds_ty. auto. }
  apply RowOrigin.good_self; [exact (rY_rmem _ _ _ _ _ _ _ Row) | exact Row].
Qed.

(** The intermediate row must fit below the intermediate top. rmem alone
    does not bound the padding at the end of a tuple. *)
Lemma load_origin_compose : forall t (origin : N -> gv -> Prop)
    m0 hp0 m1 hp1 m2 dst v,
  RowOrigin.good
    (origin := fun src x =>
      RowOrigin.good (origin := origin) t m0 hp0 m1 src x /\
      src + msize t <= hp1)
    t m1 hp1 m2 dst v ->
  RowOrigin.good (origin := origin) t m0 hp0 m2 dst v.
Proof.
  intros t origin m0 hp0 m1 hp1 m2 dst v
    (mid & Rmid & [(src & Rsrc & Osrc & Copy1) Bound] & Copy2).
  exists src. split; [exact Rsrc |]. split; [exact Osrc |].
  intros j Hj Hsrc. rewrite Copy2 by lia. exact (Copy1 j Hj Hsrc).
Qed.

Lemma load_origin_frame : forall t (origin : N -> gv -> Prop)
    m0 hp0 m1 m2 hp1 dst v,
  RowOrigin.good (origin := origin) t m0 hp0 m1 dst v ->
  dst + msize t <= hp1 -> same_below hp1 m1 m2 ->
  RowOrigin.good (origin := origin) t m0 hp0 m2 dst v.
Proof.
  intros t origin m0 hp0 m1 m2 hp1 dst v (src & R & O & Copy) B Same.
  exists src. split; [exact R |]. split; [exact O |].
  intros j Hj Hsrc. rewrite Same by lia. exact (Copy j Hj Hsrc).
Qed.

(** The tuple payload store used by mk_cell copies every inline byte,
    including padding. Its origin can therefore be carried through the
    enc_rows fold without reconstructing a source from semantic equality. *)
Theorem store_row_origin_wp : forall M run kp off tys k s st src v hp p lim
    a b m0 hp0,
  nth_error (s_locals s) kp = Some (V32 (Z.of_N p)) ->
  lslice (s_locals s) k (nflat (tab_ty tys)) = [V32 src] ->
  rflat (mem_bytes (s_mem s)) hp (tab_ty tys) [V32 src] v ->
  RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
    (tab_ty tys) m0 hp0 (mem_bytes (s_mem s)) (Z.to_N src) v ->
  p + off + msize (tab_ty tys) <= lim ->
  lim <= mem_size (s_mem s) -> lim < 2 ^ 32 ->
  wp M run (store_at kp off (tab_ty tys) k) s st (fun s' st' =>
    spost s st (p + off) (msize (tab_ty tys))
      (fbytes (mem_bytes (s_mem s)) (tab_ty tys) [V32 src]) s' st' /\
    RowOrigin.good (origin := rY a b m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 (mem_bytes (s_mem s')) (p + off) v).
Proof.
  intros M run kp off tys k s st src v hp p lim a b m0 hp0
    Kp Slice Value Origin Bound Mem U32.
  eapply wp_mono; [| exact (store_at_wp M run kp off (tab_ty tys) k s st
    [V32 src] v hp p lim Kp Slice Value Bound Mem U32)].
  intros s' st' Post. split; [exact Post |].
  destruct Post as (_ & _ & _ & _ & _ & Bytes).
  assert (Src : (0 <= src < 2 ^ 32)%Z).
  { destruct v; cbn [tab_ty rflat] in Value; try contradiction. exact (proj1 Value). }
  cbn [tab_ty fbytes] in Bytes.
  rewrite (WasmPrims.wrap_small src Src) in Bytes.
  eapply RowOrigin.good_copy; [exact Origin |].
  exact (read_sh _ _ _ _ _ Bytes).
Qed.

(** A normal call at any fuel has the same result as the sufficiently
    fueled call used by arr_list_run. No fuel bound is imposed on callers. *)
Theorem arr_list_normal_origin : forall (origin : N -> gv -> Prop)
    M te k locs tail m hp pl rows st F s' st',
  arr_list_ready te = true ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_arr_list te) ->
  arena (V32 (Z.of_N hp) :: tail) m hp -> (0 <= pl < 2 ^ 32)%Z ->
  cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) rows ->
  cells origin (mem_bytes m) hp (Z.to_N pl) rows ->
  step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: tail) m)
    (V32 pl :: st) = ONormal s' st' ->
  exists hp' p cnt,
    s_locals s' = locs /\ s_globals s' = V32 (Z.of_N hp') :: tail /\
    st' = V32 cnt :: V32 p :: st /\
    arena (s_globals s') (s_mem s') hp' /\ hp <= hp' /\
    same_below hp (mem_bytes m) (mem_bytes (s_mem s')) /\
    rflat (mem_bytes (s_mem s')) hp' (YA te) [V32 p; V32 cnt] (GA rows) /\
    hp <= Z.to_N p /\
    Z.to_N p + msize te * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good (origin := origin) te (mem_bytes m) hp
      (mem_bytes (s_mem s'))) (msize te) (Z.to_N p) rows.
Proof.
  intros origin M te k locs tail m hp pl rows st F s' st'
    Ready Alloc Fn A P Cells Origins Run.
  destruct (arr_list_ready_spec te Ready) as (Inline & Pos & Small & Words).
  set (fuel := Nat.max F (2 * List.length rows + WasmSortCall.big + 40)).
  assert (Run' : step M (exec fuel M) (ICall k)
    (mk_state locs (V32 (Z.of_N hp) :: tail) m) (V32 pl :: st) = ONormal s' st').
  { rewrite (step_mono F fuel) by (unfold fuel; lia || (rewrite Run; discriminate)).
    exact Run. }
  destruct (arr_list_run (origin := origin) M te Inline Pos Small Words
    k locs tail m hp pl rows st fuel Alloc Fn A P Cells Origins ltac:(unfold fuel; lia))
    as [Trap | (m' & hp' & p & cnt & Result & Ar & Grow & Same & Values & Fresh & Copies)].
  - rewrite Run' in Trap. discriminate.
  - rewrite Run' in Result. injection Result as -> ->.
    exists hp', p, cnt. cbn [s_locals s_globals s_mem].
    do 3 (split; [reflexivity |]).
    split; [exact Ar |]. split; [exact Grow |]. split; [exact Same |].
    split; [exact Values |]. split; [exact Fresh |]. split; [| exact Copies].
    destruct Values as (_ & _ & [Count _] & Bound & _).
    unfold inb in Bound. rewrite Count, GirWasmTick.ZN_nat. exact Bound.
Qed.

(** The mixed library selects this exact implementation for admitted list
    layouts; this fact needs neither lib_ok mixed_lib nor lib_okF mixed_lib. *)
Lemma mixed_arr_list_instance : forall te,
  arr_list_ready te = true ->
  pl_inst mixed_lib PArr [YL te] = Some (YA te, f_arr_list te).
Proof.
  intros te Ready. cbn [mixed_lib pl_inst proved_inst]. rewrite Ready. reflexivity.
Qed.

(** Subsequent generated definitions only allocate above the current
    top. Preserve the certificate for each already completed table. *)
Lemma load_array_copy_frame : forall t (origin : N -> gv -> Prop)
    m0 hp0 m1 hp1 m2 hp2 p cnt rows,
  rflat m1 hp1 (YA t) [V32 p; V32 cnt] (GA rows) ->
  elems (RowOrigin.good (origin := origin) t m0 hp0 m1)
    (msize t) (Z.to_N p) rows ->
  hp1 <= hp2 -> same_below hp1 m1 m2 ->
  rflat m2 hp2 (YA t) [V32 p; V32 cnt] (GA rows) /\
  elems (RowOrigin.good (origin := origin) t m0 hp0 m2)
    (msize t) (Z.to_N p) rows.
Proof.
  intros t origin m0 hp0 m1 hp1 m2 hp2 p cnt rows Values Copies Grow Same.
  split.
  - exact (rflat_mono (YA t) m1 m2 hp1 hp2 [V32 p; V32 cnt]
      (GA rows) (conj Same Grow) Values).
  - eapply RowOrigin.elems_good_frame; [exact Copies |].
    intros x B. apply Same. destruct Values as (_ & _ & _ & Bound & _).
    unfold inb in Bound. rewrite N.mul_comm in B. lia.
Qed.

(** Host origins carried by list cells survive the concrete PArr call.
    The list-cell production proof must establish CellsOrigin, including
    the full inline extent; the resulting array is fresh and count-sized. *)
Theorem arr_list_host_origin : forall M te k locs tail m hp pl rows st F s' st'
    a b m0 hp0,
  arr_list_ready te = true ->
  nth_error (wm_funcs M) 0 = Some alloc ->
  nth_error (wm_funcs M) k = Some (f_arr_list te) ->
  arena (V32 (Z.of_N hp) :: tail) m hp -> (0 <= pl < 2 ^ 32)%Z ->
  cells (rmem (mem_bytes m) hp te) (mem_bytes m) hp (Z.to_N pl) rows ->
  cells (fun src v =>
    RowOrigin.good (origin := rY a b m0 hp0 te) te m0 hp0 (mem_bytes m) src v /\
    src + msize te <= hp) (mem_bytes m) hp (Z.to_N pl) rows ->
  step M (exec F M) (ICall k) (mk_state locs (V32 (Z.of_N hp) :: tail) m)
    (V32 pl :: st) = ONormal s' st' ->
  exists hp' p cnt,
    s_locals s' = locs /\ s_globals s' = V32 (Z.of_N hp') :: tail /\
    st' = V32 cnt :: V32 p :: st /\
    arena (s_globals s') (s_mem s') hp' /\ hp <= hp' /\
    same_below hp (mem_bytes m) (mem_bytes (s_mem s')) /\
    rflat (mem_bytes (s_mem s')) hp' (YA te) [V32 p; V32 cnt] (GA rows) /\
    hp <= Z.to_N p /\ Z.to_N p + msize te * Z.to_N cnt <= hp' /\
    elems (RowOrigin.good (origin := rY a b m0 hp0 te) te m0 hp0
      (mem_bytes (s_mem s'))) (msize te) (Z.to_N p) rows.
Proof.
  intros M te k locs tail m hp pl rows st F s' st' a b m0 hp0
    Ready Alloc Fn A P Cells CellsOrigin Run.
  destruct (arr_list_normal_origin _ M te k locs tail m hp pl rows st F s' st'
    Ready Alloc Fn A P Cells CellsOrigin Run)
    as (hp' & p & cnt & Locals & Globals & Stack & Ar & Grow & Same & Values & Fresh & Bound & Copies).
  exists hp', p, cnt. do 9 (split; [assumption |]).
  eapply elems_impl'; [| exact Copies]. intros dst v Copy.
  exact (load_origin_compose te (rY a b m0 hp0 te) m0 hp0
    (mem_bytes m) hp (mem_bytes (s_mem s')) dst v Copy).
Qed.

(** Chronological allocation bounds imply pairwise capacity separation.
    The middle tops are the actual per-call tops, not final value bounds. *)
Lemma load_fresh_intervals_separate : forall sts (p c : nat -> Z) (lo hi : nat -> N),
  (forall j tys, nth_error sts j = Some tys ->
    lo j <= Z.to_N (p j) /\ Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) <= hi j) ->
  (forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj ->
    (i < j)%nat -> hi i <= lo j) ->
  load_buffers_separate sts p c.
Proof.
  intros sts p c lo hi Bounds Order i j ti tj Ei Ej Ne.
  destruct (Bounds i ti Ei) as [Li Hi]. destruct (Bounds j tj Ej) as [Lj Hj].
  destruct (Nat.lt_trichotomy i j) as [Lt | [Eq | Gt]]; [| contradiction |].
  - left. pose proof (Order i j ti tj Ei Ej Lt). lia.
  - right. pose proof (Order j i tj ti Ej Ei Gt). lia.
Qed.

Timeout 300 Print Assumptions load_origin_compose.
Timeout 300 Print Assumptions load_raw_row_origin.
Timeout 300 Print Assumptions load_origin_frame.
Timeout 300 Print Assumptions store_row_origin_wp.
Timeout 300 Print Assumptions arr_list_normal_origin.
Timeout 300 Print Assumptions mixed_arr_list_instance.
Timeout 300 Print Assumptions load_array_copy_frame.
Timeout 300 Print Assumptions arr_list_host_origin.
Timeout 300 Print Assumptions load_fresh_intervals_separate.
