(** * The skip path's load (#257 item 5)

    genw's load (GirSkipW) builds the state tables from the host's facts,
    as genh's does, then the cached heads' tables (empty) and the flags row
    (one row of booleans: no tick has run). [load_genw_ready] is
    [GirWasmCarriedLoadReady.load_genh_ready] for it: a normal return of
    the module's [load] (compiled by either compiler variant, here the
    keep-view one) on the image of a state gives tables that stand for the
    state ([GirSkipWTagged.crepwr]: [GirIndex.genwx_load_spec], ref-free)
    and the carried invariant a step starts from ([carried_ready]).

    The ownership certificate: genh's tables are byte copies of the host's
    rows ([load_copies]); here a table is that or of scalar columns only
    ([load_copies_x]: the flags row, whose bytes the load writes itself; an
    empty table is a copy of nothing). A scalar table has no string payload
    to alias, so its rows' footprint is its array's ([scalar_array_fsY]),
    which the allocation order keeps apart from the other tables. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex GirSkipWTagged
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim
  GirWasmFoot GirWasmSimAll GirWasmLibFoot GirWasmFootAll GirWasmFootUnion GirWasmCarried GirWasmCarriedHdr
  GirWasmCarriedImg GirWasmCarriedLoad GirWasmCarriedOwn GirWasmCarriedFoot
  GirWasmCarriedLib GirWasmCarriedIns GirWasmCarriedInsFoot
  GirWasmCarriedLoadOwn GirWasmCarriedLoadTrace GirWasmCarriedLoadCopy
  GirWasmCarriedLoadReady GirWasmCarriedStep GirWasmFrag GirWasmMem GirWasmCons
  GirWasmTick GirWasmTickOut
  WasmRowOrigin WasmArrList WasmLib WasmLibFoot
  GirProof GirWasmCarriedLoadObl
  GirWasmLibCongr GirWasmNoIns GirWasmCarriedLoadClose GirWasmSkipWShape GirWasmCarriedLoadX.
From OC Require GirFacts.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 30.

(** ** Tables of scalar columns *)

Definition scalar_col (t : ty) : bool := match t with TInt | TBool | TUnit => true | _ => false end.
Definition gscalar (t : gty) : bool := match t with YI | YB | YU => true | _ => false end.

Lemma scalar_gscalar : forall tys, forallb scalar_col tys = true -> forallb gscalar (map ty_gty tys) = true.
Proof.
  induction tys as [|t tys IH]; intros H; [reflexivity |].
  cbn [forallb map] in *. apply andb_true_iff in H as [Ht Hr]. rewrite (IH Hr), andb_true_r.
  destruct t; try discriminate; reflexivity.
Qed.

Lemma scalar_repeat_bool : forall n, forallb scalar_col (repeat TBool n) = true.
Proof. induction n as [|n IH]; [reflexivity |]. cbn. exact IH. Qed.

Lemma scalar_no_str : forall tys, forallb scalar_col tys = true -> forall o, ~ In o (str_offs tys).
Proof.
  intros tys Sc o Ho. unfold str_offs in Ho. apply in_map_iff in Ho as [[t q] [_ Hin]].
  apply filter_In in Hin as [Hin Ht]. cbn [fst] in Ht. apply in_combine_l in Hin.
  rewrite forallb_forall in Sc. specialize (Sc t Hin). destruct t; discriminate.
Qed.

(** A row of scalars: its reads are its own bytes. *)
Lemma flds_scalar_rY : forall a b m lim E ts q off l,
  forallb gscalar ts = true -> fend ts off <= E -> outs a b q E ->
  flds (rmem m lim) ts q off l -> flds (rY a b m lim) ts q off l.
Proof.
  intros a b m lim E ts. induction ts as [|t ts IH]; intros q off l Sc Fe O H;
    destruct l as [|v l]; cbn [flds] in *; try contradiction; try exact I.
  cbn [forallb] in Sc. apply andb_true_iff in Sc as [St Sr].
  destruct H as [Hv Hr]. cbn [fend fold_left] in Fe. fold (fend ts (up (galign t) off + msize t)) in Fe.
  pose proof (fend_ge ts (up (galign t) off + msize t)) as End.
  split.
  - destruct t; try discriminate; destruct v; cbn [rmem rY] in *; try contradiction; try exact I.
    all: split; [exact Hv |]; eapply outs_sub; [| | exact O]; cbn [msize] in *; lia.
  - exact (IH q _ l Sr Fe O Hr).
Qed.

Lemma row_scalar_rY : forall a b m lim tys q v,
  forallb scalar_col tys = true -> outs a b q (msize (tab_ty tys)) ->
  rmem m lim (tab_ty tys) q v -> rY a b m lim (tab_ty tys) q v.
Proof.
  intros a b m lim tys q v Sc O H. unfold tab_ty in *.
  destruct v; cbn [rmem rY] in H |- *; try contradiction.
  apply (flds_scalar_rY a b m lim (msize (YT (map ty_gty tys)))); [apply scalar_gscalar; exact Sc | | exact O | exact H].
  change (msize (YT (map ty_gty tys))) with (up 8 (fend (map ty_gty tys) 0)). apply up_ge. lia.
Qed.

Lemma elems_scalar_rY : forall a b m lim tys l q,
  forallb scalar_col tys = true ->
  outs a b q (msize (tab_ty tys) * N.of_nat (List.length l)) ->
  elems (rmem m lim (tab_ty tys)) (msize (tab_ty tys)) q l ->
  elems (rY a b m lim (tab_ty tys)) (msize (tab_ty tys)) q l.
Proof.
  intros a b m lim tys l. induction l as [|v l IH]; intros q Sc Out El; cbn [elems] in *; [exact I |].
  destruct El as [Hv Hr].
  assert (Size : msize (tab_ty tys) * N.of_nat (List.length (v :: l)) =
    msize (tab_ty tys) + msize (tab_ty tys) * N.of_nat (List.length l)).
  { cbn [List.length]. rewrite Nat2N.inj_succ, N.mul_succ_r. lia. }
  rewrite Size in Out.
  split.
  - apply row_scalar_rY; [exact Sc | | exact Hv]. eapply outs_sub; [| | exact Out]; lia.
  - apply IH; [exact Sc | | exact Hr]. eapply outs_sub; [| | exact Out]; lia.
Qed.

(** An array of scalar rows is [fsY] for any interval its bytes avoid. *)
Lemma scalar_array_fsY : forall a b m lim tys p c l,
  forallb scalar_col tys = true ->
  rflat m lim (YA (tab_ty tys)) [V32 p; V32 c] (GA l) ->
  outs a b (Z.to_N p) (msize (tab_ty tys) * N.of_nat (List.length l)) ->
  fsY a b m lim (YA (tab_ty tys)) [V32 p; V32 c] (GA l).
Proof.
  intros a b m lim tys p c l Sc [P [C [Count [Ib El]]]] O.
  split; [exact P |]. split; [exact C |]. split; [exact Count |]. split; [exact Ib |].
  exact (elems_scalar_rY a b m lim tys l (Z.to_N p) Sc O El).
Qed.

(** ** The ownership certificate *)

(** [load_copies], or a table of scalar columns. *)
Definition load_copies_x (sts : list (list ty)) (rows : list (list gv))
    (m0 m : N -> byte) (hp0 hp : N) (p c : nat -> Z) : Prop :=
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    rflat m hp (YA (tab_ty tys)) [V32 (p j); V32 (c j)] (GA l) /\
    hp0 <= Z.to_N (p j) /\
    (elems (RowOrigin.good
      (origin := rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys))
      (tab_ty tys) m0 hp0 m) (msize (tab_ty tys)) (Z.to_N (p j)) l \/
     forallb scalar_col tys = true).

Theorem load_copies_x_cown : forall sts rows m0 m mf hp0 hp p c,
  List.length rows = List.length sts -> forallb (forallb GirWasm.flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  same_below hp0 m0 m -> agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  load_copies_x sts rows m0 m hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts mf p c -> cown sts rows mf hp.
Proof.
  intros sts rows m0 m mf hp0 hp p c Len Flat Hb B U32 Same Ag Copies Separate Headers.
  assert (Types : forall j tys, nth_error sts j = Some tys ->
    forallb GirWasm.flat_col tys = true).
  { intros j tys Ej. exact (proj1 (forallb_forall _ _) Flat tys (nth_error_In _ _ Ej)). }
  assert (Meta : forall j tys, nth_error sts j = Some tys ->
    cbuf mf j = Z.to_N (p j) /\
    cend mf j tys = Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j)).
  { exact (load_headers_meta sts mf p c Headers). }
  assert (Rows : forall j tys, nth_error sts j = Some tys ->
    exists l, nth_error rows j = Some l).
  { intros j tys Ej. destruct (nth_error rows j) as [l|] eqn:El; [eauto |].
    apply nth_error_None in El.
    assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  assert (Bounds : forall j tys, nth_error sts j = Some tys ->
    hp0 <= cbuf mf j /\ cbuf mf j <= cend mf j tys /\ cend mf j tys <= hp).
  { intros j tys Ej. destruct (Rows j tys Ej) as [l El].
    destruct (Copies j tys l Ej El) as [R [Start _]].
    destruct R as [_ [_ [[Count _] [Ib _]]]].
    destruct (Meta j tys Ej) as [E0 E8]. rewrite E0, E8, Count, ZN_nat.
    unfold inb in Ib. lia. }
  assert (Header : forall j tys, nth_error sts j = Some tys -> tab_hdr j + 12 <= hp).
  { intros j tys Ej. assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
    unfold heap_base, tab_hdr, tab_base in *. lia. }
  assert (ArrayF : forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    fsY tab_base (heap_base (List.length sts)) m hp (YA (tab_ty tys))
      [V32 (p j); V32 (c j)] (GA l)).
  { intros j tys l Ej El. destruct (Copies j tys l Ej El) as [R [Start [Origin | Sc]]].
    - eapply copied_array_fsY_out; [apply tab_ty_inline; exact (Types j tys Ej) |
        exact B | exact Same | exact R | | exact Origin].
      apply outs_above. lia.
    - apply (scalar_array_fsY _ _ m hp tys (p j) (c j) l Sc R). apply outs_above. lia. }
  assert (BufferOut : forall i j ti tj, nth_error sts i = Some ti -> nth_error sts j = Some tj -> i <> j ->
    outs (cbuf mf i) (cend mf i ti) (cbuf mf j) (cend mf j tj - cbuf mf j)).
  { intros i j ti tj Ei Ej Ne. destruct (Meta i ti Ei) as [I0 I8].
    destruct (Meta j tj Ej) as [J0 J8]. rewrite I0, I8, J0, J8.
    pose proof (Separate i j ti tj Ei Ej Ne) as Disjoint. unfold outs. intros x Hx. lia. }
  split.
  - intros j tys l Ej El. destruct (Headers j tys Ej) as [E0 [E4 E8]].
    exact (load_array_headerF _ _ m mf hp (List.length sts) j tys (p j) (c j) l
      (Types j tys Ej) (Header j tys Ej) U32 Ag (ArrayF j tys l Ej El)
      (ArrayF j tys l Ej El) E0 E4 E8).
  - split.
    + intros j tys Ej. apply outs_above. pose proof (Bounds j tys Ej). lia.
    + split; [exact BufferOut |]. intros i j ti tj l Ei Ej El Ne.
      destruct (Copies j tj l Ej El) as [R [Start Alt]].
      destruct (Headers j tj Ej) as [E0 [E4 E8]].
      apply (load_array_headerF _ _ m mf hp (List.length sts) j tj (p j) (c j) l
        (Types j tj Ej) (Header j tj Ej) U32 Ag (ArrayF j tj l Ej El)); [| exact E0 | exact E4 | exact E8].
      assert (O : outs (cbuf mf i) (cend mf i ti) (Z.to_N (p j)) (msize (tab_ty tj) * N.of_nat (List.length l))).
      { destruct (Meta j tj Ej) as [J0 J8].
        pose proof (BufferOut i j ti tj Ei Ej Ne) as O.
        rewrite J0, J8 in O.
        destruct R as [_ [_ [[Count _] _]]]. rewrite Count, ZN_nat in O.
        replace (Z.to_N (p j) + msize (tab_ty tj) * N.of_nat (List.length l) - Z.to_N (p j))
          with (msize (tab_ty tj) * N.of_nat (List.length l)) in O by lia. exact O. }
      destruct Alt as [Origin | Sc].
      * eapply copied_array_fsY_out; [apply tab_ty_inline; exact (Types j tj Ej) |
          exact B | exact Same | exact R | exact O |].
        eapply elems_impl; [| exact Origin]. intros dst v [src [Rs [_ Copy]]].
        exists src. split; [exact Rs |]. split; [| exact Copy].
        apply rmem_rY_below; [pose proof (Bounds i ti Ei); lia | exact Rs].
      * exact (scalar_array_fsY _ _ m hp tj (p j) (c j) l Sc R O).
Qed.

Theorem load_copies_x_payloads : forall sts rows m0 m mf hp0 hp p c,
  heap_base (List.length sts) <= hp0 ->
  agree_out tab_base (heap_base (List.length sts)) hp m mf ->
  load_copies_x sts rows m0 m hp0 hp p c -> load_headers sts mf p c ->
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    ins_payloads_out mf j tys (List.length l).
Proof.
  intros sts rows m0 m mf hp0 hp p c Hb Ag Copies Headers j tys l Ej El.
  destruct (Copies j tys l Ej El) as [R [Start [Origin | Sc]]].
  2: { intros i o x Hi Ho. exfalso. exact (scalar_no_str tys Sc o Ho). }
  destruct R as [_ [_ [_ [Ib _]]]]. unfold inb in Ib.
  destruct (Headers j tys Ej) as [E0 [E4 E8]].
  assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence).
  intros i o x Hi Ho. cbv zeta.
  destruct (nth_error l i) as [v|] eqn:Ei; [| apply nth_error_None in Ei; lia].
  pose proof (WasmMergeV.elems_nth' _ _ _ _ _ _ Origin Ei) as Row.
  replace (N.of_nat i * msize (tab_ty tys)) with (msize (tab_ty tys) * N.of_nat i) in Row by apply N.mul_comm.
  assert (Mul : msize (tab_ty tys) * N.of_nat i + msize (tab_ty tys) <=
    msize (tab_ty tys) * N.of_nat (List.length l)).
  { rewrite <- N.mul_succ_r. apply N.mul_le_mono_l. lia. }
  destruct (copied_row_payloads sts tys m0 m mf hp0 hp
    (Z.to_N (p j) + msize (tab_ty tys) * N.of_nat i) v Row ltac:(lia) ltac:(lia) Ag o Ho) as [Payload O].
  rewrite E0. intros Hx. unfold ins_write. rewrite E0.
  intros [Wh|Wb].
  - specialize (O x ltac:(lia)). unfold heap_base, tab_hdr, tab_base in *. lia.
  - lia.
Qed.

Lemma load_caps_apart_x : forall M sts rows m0 m3 mf hp0 hp p c,
  List.length rows = List.length sts ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= hp0) (wm_data M) ->
  load_copies_x sts rows m0 m3 hp0 hp p c -> load_headers sts mf p c ->
  caps_apart M sts mf.
Proof.
  intros M sts rows m0 m3 mf hp0 hp p c Len Data Copies Headers j tys d Ej Hin.
  destruct (nth_error rows j) as [l|] eqn:El.
  2: { apply nth_error_None in El.
       assert (J : (j < List.length sts)%nat) by (apply nth_error_Some; congruence). lia. }
  destruct (Copies j tys l Ej El) as [_ [Start _]].
  destruct (load_headers_meta sts mf p c Headers j tys Ej) as [E0 _].
  pose proof (proj1 (Forall_forall _ _) Data d Hin) as Hd. cbv beta in Hd.
  unfold outs. intros x Lo Hi. left. rewrite E0. lia.
Qed.

(** [GirWasmCarriedLoadReady.load_ready_certificate] for [load_copies_x]. *)
Theorem load_ready_certificate_x : forall M sts rows g mf m0 m3 hp0 hp p c,
  cinv M sts rows g mf -> nth_error g 1 = Some (V32 (Z.of_N hp)) ->
  forallb (forallb flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= hp0) (wm_data M) ->
  same_below hp0 m0 m3 ->
  agree_out tab_base (heap_base (List.length sts)) hp m3 (mem_bytes mf) ->
  load_copies_x sts rows m0 m3 hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts (mem_bytes mf) p c ->
  carried_ready M sts rows g mf.
Proof.
  intros M sts rows g mf m0 m3 hp0 hp p c C Top Flat Base Le U32 Data Same Ag Copies Separate Headers.
  pose proof C as (hc & gc & tc & _ & _ & _ & _ & Len & _).
  split; [| split].
  - split; [exact C |]. exists hp. split; [exact Top |].
    exact (load_copies_x_cown sts rows m0 m3 (mem_bytes mf) hp0 hp p c Len Flat Base Le U32
      Same Ag Copies Separate Headers).
  - exact (load_copies_x_payloads sts rows m0 m3 (mem_bytes mf) hp0 hp p c Base Ag Copies Headers).
  - exact (load_caps_apart_x M sts rows m0 m3 (mem_bytes mf) hp0 hp p c Len Data Copies Headers).
Qed.

Timeout 300 Print Assumptions scalar_array_fsY.
Timeout 300 Print Assumptions load_copies_x_cown.
Timeout 300 Print Assumptions load_copies_x_payloads.
Timeout 300 Print Assumptions load_ready_certificate_x.

(** ** GIR: the rows of a load with built tables *)

Lemma load_prog_rows_x : forall (stys : list (list ty)) xs pld FACTS tabs,
  gp_defs pld = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 (List.length stys)) stys) ++ map xdef_expr xs ->
  gp_main pld = XTup (map XGlob (List.seq (List.length stys + List.length xs) (List.length stys + List.length xs))) ->
  List.length FACTS = (List.length stys + List.length xs)%nat ->
  ir_load pld FACTS = Some tabs ->
  (forall j tys fs v, nth_error stys j = Some tys -> nth_error FACTS j = Some fs -> nth_error tabs j = Some v ->
    exists l, v = GA l /\ Forall2 (fun vs w => exists gs, row_enc tys vs = Some gs /\ w = GT gs) fs l) /\
  (forall i x v, nth_error xs i = Some x -> nth_error tabs (List.length stys + i) = Some v -> v = GA (xdef_rows x)).
Proof.
  intros stys xs pld FACTS tabs Hdefs Hmain LF Hl.
  set (k := List.length stys) in *. set (n := (k + List.length xs)%nat) in *.
  unfold ir_load, ir_load_ref, run_prog in Hl. rewrite Hdefs, Hmain in Hl.
  set (Gin := map raw_rows FACTS) in *.
  assert (LGin : List.length Gin = n) by (unfold Gin; rewrite length_map; exact LF).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  rewrite geval_tup in Hl.
  destruct (gevals (Gin ++ vs) [] (map XGlob (List.seq n n))) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (LA : List.length (map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
    (combine (List.seq 0 k) stys)) = k) by (rewrite length_map, length_combine, length_seq; lia).
  split.
  - intros j tys fs v Hj Hf Hv.
    assert (Hjk : (j < k)%nat) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hvs j (XPrim PArr [GirGen.enc_rows j tys])) as [v' [Hv' Gv]].
    { rewrite nth_error_app1 by (rewrite LA; exact Hjk).
      rewrite nth_error_map, (nth_error_combine' (List.seq 0 k) stys j j tys (nth_error_seq' 0 k j Hjk) Hj).
      reflexivity. }
    assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows fs)).
    { rewrite nth_error_app1 by lia. unfold Gin. rewrite nth_error_map, Hf. reflexivity. }
    destruct (enc_def_enc _ j tys fs v' HGi Gv) as [gs [-> Hgs]].
    destruct (GirProof.gevals_nth _ [] _ tv j (XGlob (n + j)) Hev) as [w [Hw Gw]].
    { rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
    rewrite Hv in Hw. injection Hw as <-. cbn [geval] in Gw.
    rewrite nth_error_app2 in Gw by lia. replace (n + j - List.length Gin)%nat with j in Gw by lia.
    rewrite Hv' in Gw. injection Gw as <-. exists gs. auto.
  - intros i x v Hx Hv.
    assert (Hix : (i < List.length xs)%nat) by (apply nth_error_Some_length' in Hx; exact Hx).
    destruct (Hvs (k + i)%nat (xdef_expr x)) as [v' [Hv' Gv]].
    { rewrite nth_error_app2 by (rewrite LA; lia). rewrite LA.
      replace (k + i - k)%nat with i by lia. rewrite nth_error_map, Hx. reflexivity. }
    rewrite geval_xdef in Gv. injection Gv as <-.
    destruct (GirProof.gevals_nth _ [] _ tv (k + i) (XGlob (n + (k + i))) Hev) as [w [Hw Gw]].
    { rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
    rewrite Hv in Hw. injection Hw as <-. cbn [geval] in Gw.
    rewrite nth_error_app2 in Gw by lia. replace (n + (k + i) - List.length Gin)%nat with (k + i)%nat in Gw by lia.
    rewrite Hv' in Gw. injection Gw as <-. reflexivity.
Qed.

Timeout 300 Print Assumptions load_prog_rows_x.

(** ** genw's load is such a load *)

Definition genw_xdefs (p : prog) (htys : list (list ty)) : list xdef :=
  map XDHead htys ++ [XDRow (map (fun _ => true) (rsort (map rname (decls p))) ++ [false])].

Lemma all_some_pairs_fst : forall D Rs tys,
  all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs) = Some tys -> map fst tys = Rs.
Proof.
  intros D Rs. induction Rs as [|r Rs IH]; intros tys H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (cols D r) as [ts|]; [| discriminate]. cbn in H.
    destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) Rs)) as [tys'|] eqn:E; [| discriminate].
    injection H as <-. cbn. rewrite (IH tys' eq_refl). reflexivity.
Qed.

Lemma genw_load_x : forall fuel p g sts, genw fuel p = Some g -> genw_sts p = Some sts ->
  exists stys htys,
    gp_defs (gk_load g) = map (fun jt => XPrim PArr [GirGen.enc_rows (fst jt) (snd jt)])
      (combine (List.seq 0 (List.length stys)) stys) ++ map xdef_expr (genw_xdefs p htys) /\
    gp_main (gk_load g) = XTup (map XGlob (List.seq (List.length stys + List.length (genw_xdefs p htys))
                                                    (List.length stys + List.length (genw_xdefs p htys)))) /\
    sts = stys ++ map xdef_tys (genw_xdefs p htys) /\
    List.length (gk_states g) = (List.length stys + List.length (genw_xdefs p htys))%nat.
Proof.
  intros fuel p g sts Hg Hs.
  destruct (genw_shape fuel p g Hg) as [tys [stys [htys [Htys [Hstys [Hhtys [Hst [HK [Hrs Hload]]]]]]]]].
  exists stys, htys.
  assert (Lst : List.length stys = List.length (states_of p)) by exact (all_some_length' _ _ _ Hstys).
  assert (Lht : List.length htys = List.length (wheads p)) by exact (all_some_length' _ _ _ Hhtys).
  assert (Lx : List.length (genw_xdefs p htys) = (List.length (wheads p) + 1)%nat).
  { unfold genw_xdefs. rewrite length_app, length_map, Lht. reflexivity. }
  assert (Xd : map xdef_expr (genw_xdefs p htys) =
    map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys ++
    [one_row (map (fun _ => gtrue) (rsort (map rname (decls p))) ++ [gfalse])]).
  { unfold genw_xdefs. rewrite map_app, map_map. cbn [map xdef_expr]. unfold one_row, xrow_arg.
    rewrite map_app, map_map. reflexivity. }
  split; [rewrite Hload; cbn [gp_defs]; rewrite Xd, Lst; reflexivity |].
  split.
  { rewrite Hload. cbn [gp_main]. rewrite Lst, Lx.
    replace (List.length (states_of p) + (List.length (wheads p) + 1))%nat
      with (List.length (states_of p) + List.length (wheads p) + 1)%nat by lia.
    reflexivity. }
  split.
  - unfold genw_sts in Hs. cbv zeta in Hs.
    assert (Cs : map (cols (decls p)) (states_of p ++ wheads p) = map (lookup tys) (states_of p) ++ map (lookup tys) (wheads p)).
    { rewrite map_app. f_equal.
      - apply map_ext_in. intros r Hr. symmetry. apply (lookup_tys _ _ tys Htys r).
        unfold states_of in Hr. apply filter_In in Hr as [Hr _]. exact Hr.
      - apply map_ext_in. intros h Hh. symmetry. apply (lookup_tys _ _ tys Htys h).
        apply In_nth_error in Hh as [i Ei].
        destruct (all_some_nth_error _ _ _ i h Hhtys Ei) as [ts [Et _]].
        rewrite <- (all_some_pairs_fst _ _ _ Htys). exact (lookup_some_in _ _ _ Et). }
    rewrite Cs, GirFacts.all_some_app, Hstys, Hhtys in Hs. injection Hs as <-.
    unfold genw_xdefs. rewrite map_app, map_map. cbn [map xdef_tys].
    rewrite map_id, length_app, length_map. cbn [List.length]. rewrite <- app_assoc.
    replace (List.length (rsort (map rname (decls p))) + 1)%nat with (S (List.length (rsort (map rname (decls p))))) by lia.
    reflexivity.
  - rewrite Hst, length_app, wnames_length, Lst, Lx. lia.
Qed.

Timeout 300 Print Assumptions genw_load_x.

(** ** Ref-free rows *)

Lemma refree_GA : forall l, refree (GA l) = forallb refree l.
Proof. intros l. cbn [refree]. apply refree_es. Qed.

Lemma refree_enc_rows : forall tys fs l,
  Forall2 (fun vs w => exists gs, row_enc tys vs = Some gs /\ w = GT gs) fs l -> forallb refree l = true.
Proof.
  intros tys fs l H. induction H as [|vs w fs l [gs [Eg ->]] _ IH]; [reflexivity |].
  cbn [forallb]. rewrite IH, andb_true_r. cbn [refree]. rewrite refree_es. exact (row_enc_refree _ _ _ Eg).
Qed.

Lemma refree_xdef_rows : forall x, forallb refree (xdef_rows x) = true.
Proof.
  intros [ts | bs]; [reflexivity |]. cbn [xdef_rows forallb]. rewrite andb_true_r.
  cbn [refree]. rewrite refree_es. induction bs as [|b bs IH]; [reflexivity |]. cbn. exact IH.
Qed.

Lemma map_GA_rows_of : forall l, Forall (fun v => exists r, v = GA r) l -> map GA (map rows_of l) = l.
Proof.
  intros l H. induction H as [|v l [r ->] _ IH]; [reflexivity |]. cbn [map rows_of]. rewrite IH. reflexivity.
Qed.

(** ** The load, ready for a step *)

Section GenwLoad.
Variable Lb : prim_lib.
Variable schema_ok : list ty -> Prop.
Hypothesis L_values : lib_ok_ni alloc Lb.
Hypothesis L_footprints : lib_okF_ni alloc Lb.
Hypothesis L_arr_list : arr_list_instances Lb schema_ok.
Hypothesis schema_ok_flat : forall its, forallb GirWasm.flat_col its = true -> schema_ok its.
Hypothesis L_heads : forall ts, xdef_inst Lb (XDHead ts).

Theorem load_genw_ready : forall q F s st,
  load_pre_by genwx_checked true Lb q ->
  genwx_sts (li_prog q) = Some (li_sts q) ->
  invoke F (li_module q) (li_entry q) [V32 (Z.of_nat (li_base q))]
    (li_globals q) (li_mem q) = ONormal s st ->
  exists rows top, genc_load (li_gc q) (li_state q) = Some (map GA rows) /\
    crepwr (li_fuel q) (li_prog q) (map GA rows) (li_state q) /\ st = [V32 0] /\
    carried_ready (li_module q) (li_sts q) rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)).
Proof.
  intros q F s st Pre Sts Run.
  pose proof Pre as (Gen & Sorted & State & Hd & Hm & Hdd & Hmd & Comp & Export & A & Data & Enc & Agree & Bound & Base & Flat).
  destruct (genwx_checked_genwx _ _ _ Gen) as [Gx _].
  assert (Gw : genw (li_fuel q) (ix_prog (li_prog q)) = Some (li_gc q)).
  { unfold genwx, genwx_by in Gx. destruct (ix_hyg (li_prog q)); [exact Gx | discriminate]. }
  destruct (genw_okA_no_ins _ _ _ Gw) as (_ & _ & _ & _ & _ & _ & _ & _ & NL & ND).
  pose proof NL as NL'. unfold prog_no_ins in NL'. apply andb_true_iff in NL' as [NLd NLm].
  pose proof ND as ND'. unfold prog_no_ins in ND'. apply andb_true_iff in ND' as [NDd NDm].
  destruct (genw_load_x _ _ _ _ Gw Sts) as (stys & htys & Hdefs & Hmain & Ests & Lstates).
  set (xs := genw_xdefs (ix_prog (li_prog q)) htys) in *.
  assert (Xinst : Forall (xdef_inst Lb) xs).
  { apply Forall_forall. intros [ts | bs] _; [exact (L_heads ts) | exact I]. }
  assert (Xsts : forall i x, nth_error xs i = Some x -> nth_error (li_sts q) ((List.length stys) + i) = Some (xdef_tys x)).
  { intros i x Ex. rewrite Ests, nth_error_app2 by lia. replace ((List.length stys) + i - (List.length stys))%nat with i by lia.
    rewrite nth_error_map, Ex. reflexivity. }
  set (facts := split_rels (gk_states (li_gc q)) (li_state q)).
  (* the value boundary *)
  destruct (load_sound_boundary_sh Lb okN (fun e db He => sime_f_ni Lb db e L_values L_footprints He)
    (gk_load (li_gc q)) (gk_dump (li_gc q)) (li_sts q) (li_module q) facts (li_base q) (li_image q) F
    (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st
    (forallb_okN _ Hd NLd) (okN_intro _ Hm NLm) (forallb_okN _ Hdd NDd) (okN_intro _ Hmd NDm)
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (tabs & Eval & Stack & Len & C & top & Top & Foot & Trace).
  (* GIR: the tables stand for the state, each an array of ref-free rows *)
  assert (Load : genc_load (li_gc q) (li_state q) = Some tabs).
  { unfold genc_load, ir_load, ir_load_ref. fold facts.
    change (map raw_rows facts) with (map raw_rel facts). rewrite Eval. reflexivity. }
  pose proof (genwx_load_spec _ _ _ _ _ Gx Sorted State Load) as Repw.
  assert (LF : List.length facts = ((List.length stys) + List.length xs)%nat) by (unfold facts; rewrite split_rels_length; exact Lstates).
  assert (Lir : ir_load (gk_load (li_gc q)) facts = Some tabs) by exact Load.
  destruct (load_prog_rows_x stys xs (gk_load (li_gc q)) facts tabs Hdefs Hmain LF Lir) as [SemE SemX].
  assert (Lsts : List.length (li_sts q) = ((List.length stys) + List.length xs)%nat)
    by (rewrite Ests, length_app, length_map; reflexivity).
  assert (Tabs : forall j v, nth_error tabs j = Some v ->
    exists l, v = GA l /\ forallb refree l = true).
  { intros j v Ev.
    assert (Hj : (j < (List.length stys) + List.length xs)%nat) by (rewrite <- Lsts, <- Len; apply nth_error_Some; congruence).
    destruct (Nat.lt_ge_cases j (List.length stys)) as [Hjk | Hjk].
    - destruct (nth_error stys j) as [tys|] eqn:Esj; [| apply nth_error_None in Esj; lia].
      destruct (nth_error facts j) as [fs|] eqn:Efs; [| apply nth_error_None in Efs; lia].
      destruct (SemE j tys fs v Esj Efs Ev) as (l & -> & Enc').
      exists l. split; [reflexivity | exact (refree_enc_rows _ _ _ Enc')].
    - destruct (nth_error xs (j - (List.length stys))) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
      pose proof (SemX (j - (List.length stys))%nat x v Ex ltac:(replace ((List.length stys) + (j - (List.length stys)))%nat with j by lia; exact Ev)) as ->.
      exists (xdef_rows x). split; [reflexivity | apply refree_xdef_rows]. }
  set (rows := map rows_of tabs) in *.
  assert (Etabs : map GA rows = tabs).
  { unfold rows. apply map_GA_rows_of. apply Forall_forall. intros v Hv.
    apply In_nth_error in Hv as [j Ej]. destruct (Tabs j v Ej) as [l [-> _]]. eauto. }
  assert (Refree : forallb refree tabs = true).
  { apply forallb_forall. intros v Hv. apply In_nth_error in Hv as [j Ej].
    destruct (Tabs j v Ej) as [l [-> R]]. rewrite refree_GA. exact R. }
  (* Wasm: the executed load's descriptors *)
  assert (SOk : forall j its, nth_error (li_sts q) j = Some its -> schema_ok its).
  { intros j its Ej. apply schema_ok_flat.
    exact (proj1 (forallb_forall _ _) Flat its (nth_error_In _ _ Ej)). }
  destruct (load_exec_x Lb schema_ok L_values L_footprints L_arr_list schema_ok_flat
    (gk_load (li_gc q)) (gk_dump (li_gc q)) (li_sts q) (li_module q) facts (li_base q) (li_image q) F
    (li_hp q) (li_z1 q) (li_tail q) (li_mem q) (li_entry q) s st stys xs
    SOk Xinst Xsts Hdefs Hmain NL Hd Hm Hdd Hmd (or_introl ND)
    (compile_var_load_shape _ _ _ _ _ _ _ _ _ Comp) Export A Data Enc Agree Bound Base Run)
    as (top' & ptr & cnt & rws & Top' & PerJ & Order).
  assert (Etop : top' = top).
  { rewrite Top in Top'. injection Top' as E. apply N2Z.inj. symmetry. exact E. }
  subst top'.
  rewrite <- Etabs in Trace.
  destruct (load_boundary_arrays (li_sts q) rows _ _ _ _ Trace)
    as (m3 & p & c & Le & Same & Ag & Arrays & Headers).
  assert (Desc : forall j tys, nth_error (li_sts q) j = Some tys ->
    Z.to_N (p j) = Z.to_N (ptr j) /\ c j = cnt j).
  { intros j tys Ej. destruct (PerJ j tys Ej) as (H0 & H4 & _).
    destruct (Headers j tys Ej) as (G0 & G4 & _). split; congruence. }
  assert (Hb : heap_base (List.length (li_sts q)) <= li_hp q).
  { rewrite Nat2N.inj_add in Bound. lia. }
  (* the ownership certificate *)
  assert (Copies : load_copies_x (li_sts q) rows (mem_bytes (li_mem q)) m3 (li_hp q) top p c).
  { intros j tys l Ej El.
    destruct (PerJ j tys Ej) as (_ & _ & Tab). destruct (Desc j tys Ej) as [Ep Ec].
    assert (R : rflat m3 top (YA (tab_ty tys)) [V32 (p j); V32 (c j)] (GA l))
      by exact (fsY_rflat _ _ _ _ _ _ _ (Arrays j tys l Ej El)).
    assert (Ev : nth_error tabs j = Some (GA l)) by (rewrite <- Etabs, nth_error_map, El; reflexivity).
    destruct Tab as [(Hjk & Esj & fs & Efs & Fin) | (Hjk & x & Ex & Etys & Lo & Hi & Cnt)].
    - destruct (SemE j tys fs (GA l) Esj Efs Ev) as (l' & El' & Enc'). injection El' as <-.
      destruct Fin as (Lo & Hi & Cnt & CopiesW & Enc2).
      assert (Eu : rws j = l) by exact (eq_sym (row_enc_rows_unique tys fs l (rws j) Enc' Enc2)).
      rewrite Eu in CopiesW, Cnt.
      split; [exact R |]. split; [rewrite Ep; exact Lo |]. left.
      eapply RowOrigin.elems_good_frame; [rewrite Ep; exact CopiesW |].
      intros y Hy. symmetry. apply Ag.
      + rewrite Cnt, <- nat_N_Z, N2Z.id in Hi. rewrite Ep in Hy. lia.
      + right. rewrite Ep in Hy. lia.
    - pose proof (SemX (j - (List.length stys))%nat x (GA l) Ex ltac:(replace ((List.length stys) + (j - (List.length stys)))%nat with j by lia; exact Ev)) as El'.
      injection El' as El'.
      split; [exact R |]. split; [rewrite Ep; exact Lo |].
      destruct x as [ts | bs].
      + left. cbn [xdef_rows] in El'. subst l. exact I.
      + right. rewrite Etys. cbn [xdef_tys]. apply scalar_repeat_bool. }
  assert (Separate : load_buffers_separate (li_sts q) p c).
  { apply (load_fresh_intervals_separate (li_sts q) p c (fun j => Z.to_N (p j))
      (fun j => match nth_error (li_sts q) j with
                | Some tys => Z.to_N (p j) + msize (tab_ty tys) * Z.to_N (c j) | None => 0 end)).
    - intros j tys Ej. rewrite Ej. lia.
    - intros i j ti tj Ei Ej Lt. rewrite Ei.
      destruct (Desc i ti Ei) as [Epi Eci]. destruct (Desc j tj Ej) as [Epj _].
      rewrite Epi, Eci, Epj. exact (Order i j ti Lt (nth_error_Some_length' _ _ _ Ej) Ei). }
  assert (U32 : top < 2 ^ 32).
  { destruct C as (hp' & g1 & tail & Globals & Arena & Bounds & Rest).
    rewrite Globals in Top. cbn in Top. injection Top as Et. apply N2Z.inj in Et. subst g1.
    destruct Arena as (gt & Eg & Size & H8 & H32 & Pg). lia. }
  assert (DataBelow : Forall (fun d => d_offset d + N.of_nat (List.length (d_bytes d)) <= li_hp q)
    (wm_data (li_module q))).
  { eapply Forall_impl; [| exact Data]. intros d [Hdo _]. exact Hdo. }
  pose proof (load_ready_certificate_x (li_module q) (li_sts q) rows (s_globals s) (s_mem s)
    (mem_bytes (li_mem q)) m3 (li_hp q) top p c C Top Flat Hb Le U32 DataBelow Same Ag Copies Separate Headers)
    as Ready.
  exists rows, top. rewrite Etabs.
  split; [exact Load |]. split; [split; [exact Repw | exact Refree] |].
  split; [exact Stack |]. split; [exact Ready | exact Top].
Qed.

End GenwLoad.

Timeout 300 Print Assumptions load_genw_ready.
