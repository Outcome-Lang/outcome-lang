(** * Generated code in the server's carried state

    [Carried.cst] is what the server carries from one tick to the next.
    [gst] adds what generated code carries: the program's carried-state
    code ([GirGen.genc], or [GirGen.genh_checked], whose step updates the
    tables in place in the printed code) and the carried tables, standing
    for the state. [gst_tick] runs a tick through that code when it can, and
    otherwise (no code, no tables that stand for the state, a bail) through
    [Carried.cst_tick], so it is always [tick] ([gst_tick_spec]), and every
    step it builds is right ([Carried.step_ok]), as [cst_tick]'s are. So the
    dispatch between generated code and the proved interpreter is proved.

    Updating in place. With [genh_checked], the printed step inserts rows
    into the carried tables themselves. The model's values are immutable;
    what the printed code mutates is told by [GirFrame]: on tables tagged
    with their slots ([retag]: each table [GRef j] of its rows), every next
    table is a new table or its own slot's carried table ([gst_tick_frame]),
    and no output or delta holds a carried table. So after a tick, only the
    tick's own new state reads the tables; the state it started from does
    not, and must not read them again (the tables are no longer its). The
    caller says whether a state still owns its tables ([own] in
    [gst_tick]); a state that does not reloads them from its facts
    ([genc_load], proved), and both are [tick] ([gst_tick_spec] holds for
    either value of [own]). A tick that is rolled back thus costs one reload
    on the next tick, and changes nothing. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Outcomes IncrProof IncrState Carried.
From OC Require Import Gir GirFacts GirGen GirProof GirCarried GirInPlace GirFrame GirSkip GirSkipW GirIndex GirOrder GirDeltaSub GirDelta GirDeltaOrder.
From OC Require Import GirDeltaPage GirDeltaPageTick GirDeltaAgg GirDeltaAggTick.
Import ListNotations.

(** ** A tick's new carried state, from its delta *)

(** The state after a tick that gained [adds] and lost [dels]; it carries
    an index of each relation's facts ([CIx], [Carried.ix_next]), kept from
    the delta, so reading a relation does not scan the state. *)
Definition ist_after (i : ist) (adds dels : db) : ist :=
  mk_ist (ist_cplan i) (ist_icp i) (ist_fuel i) (ist_wf i) (ist_ids i) (ist_sbudget i) [] [] (ist_topk i) (ready_rows (apply_delta (ist_db i) adds dels)) (CIx (ix_next i adds dels))
    (ist_aconf i) AggTick.acache_empty.

Lemma ist_after_spec : forall i adds dels, ist_ok i -> StronglySorted flt (ist_db i) ->
  StronglySorted flt adds -> StronglySorted flt dels ->
  ist_ok (ist_after i adds dels) /\ ist_prog (ist_after i adds dels) = ist_prog i /\
  ist_fuel (ist_after i adds dels) = ist_fuel i /\ ist_db (ist_after i adds dels) = apply_delta (ist_db i) adds dels.
Proof.
  intros i adds dels [Hp [Hi [Hw Hc]]] Ss Sa Sd. unfold ist_ok, ist_after, ist_prog, ist_plan in *. cbn [ist_cplan ist_icp ist_wf ist_c ist_db ist_fuel].
  split; [| auto]. split; [exact Hp |]. split; [exact Hi |]. split; [exact Hw |].
  cbn [carry_ok ist_db]. split; [apply apply_delta_sorted; assumption |].
  apply ix_upd_ag; [| exact Ss | exact Sa | exact Sd].
  destruct (ist_c i) eqn:E; try exact (ix_build_ag _ Ss).
  destruct Hc as [_ Hm]. exact Hm.
Qed.

Definition cst_after (c : cst) (adds dels : db) : cst :=
  let i' := ist_after (cs_ist c) adds dels in
  mk_cst i' (cs_viewers c) (tick_views c i' adds dels) (cs_keys c) (tick_kok c i' adds).

Lemma cst_after_spec : forall c inputs s' outs adds dels, cst_ok c -> kinv c ->
  tick (cst_fuel c) (cst_prog c) (cst_db c) inputs = Some (s', outs) ->
  StronglySorted flt (cst_db c) -> adds = fresh s' (cst_db c) -> dels = fresh (cst_db c) s' ->
  cst_db (cst_after c adds dels) = s' /\ step_ok (mk_step c (cst_after c adds dels) adds dels) /\
  kinv (cst_after c adds dels) /\ cst_prog (cst_after c adds dels) = cst_prog c /\
  cst_fuel (cst_after c adds dels) = cst_fuel c.
Proof.
  intros c inputs s' outs adds dels Hc Hk Ht So Ha Hd.
  set (i' := ist_after (cs_ist c) adds dels).
  pose proof (tick_sorted' _ _ _ _ _ _ Ht) as Sn.
  destruct (ist_after_spec (cs_ist c) adds dels (proj1 Hc) So ltac:(rewrite Ha; apply fresh_sorted, Sn)
              ltac:(rewrite Hd; apply fresh_sorted, So)) as [O [P [F D]]].
  fold i' in O, P, F, D.
  assert (D' : ist_db i' = s').
  { rewrite D, Ha, Hd. apply apply_delta_spec; assumption. }
  unfold cst_db in Ht, So, Ha, Hd. unfold cst_prog, cst_fuel in Ht.
  assert (Hkey : forall k, In k (cs_kok c) ->
             key_inc adds (ist_rows i' (fst k)) (fst k) (snd k) = key_check (ist_db i') (fst k) (snd k)).
  { intros k Hin. rewrite ist_rows_spec by exact O. unfold key_inc. rewrite rows_rows_of. fold (key_inc adds (ist_db i') (fst k) (snd k)).
    apply eq_iff_eq_true. apply (key_inc_iff (ist_db (cs_ist c))).
    - apply (Hk k Hin).
    - intros f Hf. destruct (in_dec fact_eq_dec f (ist_db (cs_ist c))) as [Hi|Hi]; [left; exact Hi |].
      right. rewrite Ha, <- D'. apply fresh_complete; [exact Hf | exact Hi].
    - intros f Hf. rewrite Ha, <- D' in Hf. eapply fresh_incl. exact Hf. }
  unfold cst_after. fold i'. unfold cst_db, cst_prog, cst_fuel. cbn [cs_ist]. rewrite D', P, F.
  split; [reflexivity |]. split; [| split; [| auto]].
  - unfold step_ok, cst_ok, cst_db. cbn [sp_new sp_old sp_adds sp_dels cs_ist cs_vs cs_kok].
    split; [exact Hc |]. rewrite D'. split; [| split; [exact Ha | split; [exact Hd |]]].
    + split; [exact O |].
      unfold tick_views. rewrite ?D'. destruct Hc as [_ Hv]. destruct (cs_vs c) as [vs|]; [| apply views_of_ok].
      destruct Hv as [So' Hv]. rewrite ?D'.
      split; [exact Sn |]. intros vw' Hin. apply in_map_iff in Hin as [vw [<- Hin]].
      rewrite Ha, Hd. apply vw_update_ok; auto.
    + intros k Hin. unfold tick_kok. rewrite kmem_filter by exact Hin. rewrite key_inc_x_eq, Hkey, D' by first [exact O | exact Hin]. reflexivity.
  - unfold kinv, cst_db. cbn [cs_ist cs_kok cs_keys]. intros k Hin.
    unfold tick_kok in Hin. apply filter_In in Hin as [Hin Hi]. rewrite key_inc_x_eq in Hi by exact O. split; [apply (Hk k Hin) |].
    rewrite ?D' in Hi |- *. rewrite <- ?D', <- (Hkey k Hin). exact Hi.
Qed.

(** ** The carried state with generated code *)

(** The code a server runs ticks through: [genc] ([KC]), [genh_checked]
    (in place, [KH]), [GirSkip.genm] (strata skipped when what they
    depend on did not change, [KM]), or [GirOrder.genwo] ([GirSkipW.genw]:
    genm's skipping with only tables carried, the shape the Wasm backend
    compiles, on the program with its rule bodies in static order and
    equality indexes, [KW]), or [GirDeltaOrder.gendo] ([GirDelta.gendx]:
    genwx's frame with each delta state carried as a base and two overlays,
    on genwo's program with next rules that read this tick's inputs first,
    [KD]), or [GirDeltaPage.gendko] (gendo's, with a kept ordered list for
    each page of a collected list, [KK]), or [GirDeltaAgg.gendak] (gendko's
    code, or gendo's when gendko does not cover it, for the program without
    its served aggregates, with flat stores for them patched from the
    state's delta, [KAK], or [KA] with page lists disabled). *)
Inductive gkind : Type := KC | KH | KM | KW | KD | KK | KA | KAK.

Definition gmode (fuel : nat) (p : prog) (kd : gkind) : option (gcodec * gkind) :=
  match kd with
  | KC => option_map (fun g => (g, KC)) (genc fuel p)
  | KH => option_map (fun g => (g, KH)) (genh_checked fuel p)
  | KM => option_map (fun g => (g, KM)) (genm fuel p)
  | KW => option_map (fun g => (g, KW)) (genwo fuel p)
  | KD => option_map (fun g => (g, KD)) (gendo fuel p)
  | KK => option_map (fun g => (g, KK)) (gendko fuel p)
  | KA => option_map (fun g => (g, KA)) (genda fuel p)
  | KAK => option_map (fun g => (g, KAK)) (gendak fuel p)
  end.

Record gst : Type := mk_gst {
  gs_c : cst;
  gs_mode : option (gcodec * gkind);  (* the code, and which *)
  gs_tabs : option ctabs              (* the carried tables, when known *)
}.

Record gstep : Type := mk_gstep {
  gp_old : gst;
  gp_new : gst;
  gp_step : cstep   (* the step of the [cst]s *)
}.

(** A new carried state; [mode]: the code to run ticks through, if any. *)
Definition gst_new_with (ids : bool) (fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) (mode : option gkind) : gst :=
  mk_gst (cst_new_with ids fuel p viewers keys s) (match mode with Some kd => gmode fuel p kd | None => None end) None.

Definition gst_new_config (ids : bool) (budget fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) (mode : option gkind) : gst :=
  mk_gst (cst_new_config ids budget fuel p viewers keys s) (match mode with Some kd => gmode fuel p kd | None => None end) None.

Definition gst_new (fuel : nat) (p : prog) (viewers : list rel) (keys : list key) (s : db) (mode : option gkind) : gst :=
  gst_new_with true fuel p viewers keys s mode.

(** Any new state: no tables until the next tick loads them. *)
Definition gst_set (c : gst) (s : db) : gstep :=
  let sp := cst_set (gs_c c) s in mk_gstep c (mk_gst (sp_new sp) (gs_mode c) None) sp.

(** A state that only has facts of state relations, sorted: what the
    tables can stand for. *)
Definition loadable (p : prog) (s : db) : bool :=
  let st := states_of p in sorted_b s && forallb (fun f => existsb (String.eqb (fst f)) st) s.

(** The tables a tick starts from: the state's own if it still owns them
    ([own]), else loaded from its facts. *)
Definition gst_tabs (c : gst) (g : gcodec) (own : bool) : option ctabs :=
  match (if own then gs_tabs c else None) with
  | Some t => Some t
  | None => if loadable (cst_prog (gs_c c)) (cst_db (gs_c c)) then genc_load g (cst_db (gs_c c)) else None
  end.

(** Each table tagged as its slot's carried table ([GirFrame.tagged]). The
    printed code's tables are the same either way (docs/archive/research/codegen.md:
    [GA] and [GRef] tables are both the slot's vector); extraction keeps
    printed tables as they are. *)
Definition retag_ref (t : ctabs) : ctabs :=
  tagged (map (fun x => match erase x with GA l => l | _ => [] end) t).
Definition retag (t : ctabs) : ctabs := retag_ref t.

(** The tables a step runs on. *)
Definition pre (kd : gkind) (t : ctabs) : ctabs := match kd with KH => retag t | _ => t end.

(** The inputs a step reads: for [KW] (the rewritten program of
    [GirOrder.genwo], and [KD]'s, [KK]'s and [KA]'s), without facts named like its index relations. *)
Definition pre_in (kd : gkind) (inputs : db) : db := match kd with KW | KD | KK | KA | KAK => ix_strip inputs | _ => inputs end.

(** One tick: through the generated code when it has tables and does not
    bail, else [cst_tick]. *)
Definition gst_tick (c : gst) (own : bool) (inputs : db) : option (gstep * db) :=
  let fallback (u : unit) :=
    match cst_tick (gs_c c) inputs with
    | Some (sp, outs) => Some (mk_gstep c (mk_gst (sp_new sp) (gs_mode c) None) sp, outs)
    | None => None
    end in
  match gs_mode c with
  | Some (g, kd) =>
      match gst_tabs c g own with
      | Some t =>
          match genc_tick g (pre kd t) (pre_in kd inputs) with
          | Some (t', adds, dels, outs) =>
              let c' := cst_after (gs_c c) adds dels in
              Some (mk_gstep c (mk_gst c' (gs_mode c) (Some t')) (mk_step (gs_c c) c' adds dels), outs)
          | None => fallback tt
          end
      | None => fallback tt
      end
  | None => fallback tt
  end.

(** A compiled-only tick. A missing module, failed load, or trapped step
    returns [None]; it never invokes [cst_tick]. Hosts must also disable the
    reference implementations of [ir_load] and [ir_step] at extraction's
    compiled-code boundary. Successful ticks are exactly [gst_tick]'s. *)
Definition gst_tick_compiled (c : gst) (own : bool) (inputs : db) : option (gstep * db) :=
  match gs_mode c with
  | Some (g, kd) =>
      match gst_tabs c g own with
      | Some t =>
          match genc_tick g (pre kd t) (pre_in kd inputs) with
          | Some (t', adds, dels, outs) =>
              let c' := cst_after (gs_c c) adds dels in
              Some (mk_gstep c (mk_gst c' (gs_mode c) (Some t')) (mk_step (gs_c c) c' adds dels), outs)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Lemma gst_tick_compiled_agrees : forall c own inputs result,
  gst_tick_compiled c own inputs = Some result -> gst_tick c own inputs = Some result.
Proof.
  intros c own inputs result. unfold gst_tick_compiled, gst_tick.
  destruct (gs_mode c) as [[g kd]|]; [| discriminate].
  destruct (gst_tabs c g own) as [t|]; [| discriminate].
  destruct (genc_tick g (pre kd t) (pre_in kd inputs)) as [[[[t' adds] dels] outs]|];
    [auto | discriminate].
Qed.

(** What the tables stand for. *)
Definition gtabs_ok (fuel : nat) (p : prog) (kd : gkind) (t : ctabs) (s : db) : Prop :=
  match kd with
  | KC => crep p t s
  | KH => crep p (map erase t) s
  | KM => crepm fuel p t s
  | KW => crepw fuel (ix_prog (ord_prog p)) t s
  | KD => crepd fuel (gendo_prog p) t s
  | KK => crepdk fuel (gendo_prog p) t s
  | KA => crepa brep_o fuel p t s
  | KAK => crepa brep_kb fuel p t s
  end.

Definition gst_ok (c : gst) : Prop :=
  cst_ok (gs_c c) /\ kinv (gs_c c) /\
  match gs_mode c with
  | Some (g, kd) => gmode (cst_fuel (gs_c c)) (cst_prog (gs_c c)) kd = Some (g, kd) /\
      forall t, gs_tabs c = Some t -> gtabs_ok (cst_fuel (gs_c c)) (cst_prog (gs_c c)) kd t (cst_db (gs_c c))
  | None => gs_tabs c = None
  end.

Lemma gmode_kind : forall fuel p kd g kd', gmode fuel p kd = Some (g, kd') -> kd' = kd.
Proof.
  intros fuel p kd g kd' E. destruct kd; cbn in E;
    [destruct (genc fuel p) | destruct (genh_checked fuel p) | destruct (genm fuel p) | destruct (genwo fuel p) | destruct (gendo fuel p) | destruct (gendko fuel p) | destruct (genda fuel p) | destruct (gendak fuel p)];
    cbn in E; try discriminate; injection E as _ <-; reflexivity.
Qed.

Theorem gst_new_with_spec : forall ids fuel p vs keys s mode,
  gst_ok (gst_new_with ids fuel p vs keys s mode) /\ cst_db (gs_c (gst_new_with ids fuel p vs keys s mode)) = s /\
  cst_prog (gs_c (gst_new_with ids fuel p vs keys s mode)) = p /\ cst_fuel (gs_c (gst_new_with ids fuel p vs keys s mode)) = fuel.
Proof.
  intros ids fuel p vs keys s mode. destruct (cst_new_with_spec ids fuel p vs keys s) as [O [K [D [P F]]]].
  unfold gst_new_with, gst_ok. cbn [gs_c gs_mode gs_tabs]. rewrite P, F.
  split; [| auto]. split; [exact O |]. split; [exact K |].
  destruct mode as [b|]; [| reflexivity].
  destruct (gmode fuel p b) as [[g kd]|] eqn:E; [| reflexivity].
  pose proof (gmode_kind _ _ _ _ _ E). subst kd. split; [exact E | discriminate].
Qed.

Theorem gst_new_config_spec : forall ids budget fuel p vs keys s mode,
  gst_ok (gst_new_config ids budget fuel p vs keys s mode) /\ cst_db (gs_c (gst_new_config ids budget fuel p vs keys s mode)) = s /\
  cst_prog (gs_c (gst_new_config ids budget fuel p vs keys s mode)) = p /\ cst_fuel (gs_c (gst_new_config ids budget fuel p vs keys s mode)) = fuel.
Proof.
  intros ids budget fuel p vs keys s mode. destruct (cst_new_config_spec ids budget fuel p vs keys s) as [O [K [D [P F]]]].
  unfold gst_new_config, gst_ok. cbn [gs_c gs_mode gs_tabs]. rewrite P, F.
  split; [| auto]. split; [exact O |]. split; [exact K |].
  destruct mode as [b|]; [| reflexivity].
  destruct (gmode fuel p b) as [[g kd]|] eqn:E; [| reflexivity].
  pose proof (gmode_kind _ _ _ _ _ E). subst kd. split; [exact E | discriminate].
Qed.

Theorem gst_set_spec : forall c s, gst_ok c ->
  step_ok (gp_step (gst_set c s)) /\ gst_ok (gp_new (gst_set c s)) /\ gp_old (gst_set c s) = c /\
  sp_old (gp_step (gst_set c s)) = gs_c c /\ sp_new (gp_step (gst_set c s)) = gs_c (gp_new (gst_set c s)) /\
  cst_db (gs_c (gp_new (gst_set c s))) = s.
Proof.
  intros c s [Hc [Hk Hm]]. destruct (cst_set_spec (gs_c c) s Hc Hk) as [So [K [Eo [D [P F]]]]].
  unfold gst_set. cbn [gp_step gp_new gp_old gs_c gs_mode gs_tabs].
  split; [exact So |]. split; [| auto].
  split; [exact (proj1 (proj2 So)) |]. split; [exact K |].
  unfold gst_ok in Hm |- *. cbn [gs_c gs_mode gs_tabs] in *. destruct (gs_mode c) as [[g kd]|]; [| reflexivity]. rewrite P, F. split; [exact (proj1 Hm) | discriminate].
Qed.

Lemma loadable_spec : forall p s, loadable p s = true ->
  StronglySorted flt s /\ forall f, In f s -> In (fst f) (states_of p).
Proof.
  intros p s H. unfold loadable in H. cbv zeta in H. apply andb_true_iff in H as [Hs Hf].
  split; [apply sorted_b_sorted, Hs |]. intros f Hin. rewrite forallb_forall in Hf. specialize (Hf f Hin).
  apply existsb_exists in Hf as [r [Hr Heq]]. apply String.eqb_eq in Heq. subst. exact Hr.
Qed.

(** Tables that stand for a state hold rows, and no carried table. *)
Lemma crep_erase : forall p t s, crep p t s -> map erase t = t.
Proof.
  intros p t s [Lt [_ [_ Hst]]]. apply nth_error_ext. intros j. rewrite nth_error_map.
  destruct (nth_error t j) as [x|] eqn:Hj; [| reflexivity]. cbn [option_map].
  assert (Hjk : j < length (states_of p)) by (rewrite <- Lt; eapply nth_error_Some_length'; eauto).
  destruct (nth_error (states_of p) j) as [r|] eqn:Hr; [| apply nth_error_None in Hr; lia].
  destruct (Hst j r Hr) as [gs [ts [Hgs [_ [Hrows _]]]]]. rewrite Hj in Hgs. injection Hgs as ->.
  rewrite erase_GA, (map_erase_refree gs (rows_refree gs _ Hrows)). reflexivity.
Qed.

(** Each kind of code: loaded tables stand for the state. *)
Lemma kind_load : forall fuel p kd g s t, gmode fuel p kd = Some (g, kd) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> gtabs_ok fuel p kd t s.
Proof.
  intros fuel p kd g s t Hg So Sr H. destruct kd; cbn in Hg.
  - destruct (genc fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (genc_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (genh_checked fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-. unfold genh_checked in Eh.
    destruct (genh fuel p) as [g''|] eqn:Eh'; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Eh as <-.
    pose proof (genh_load_spec _ _ _ _ _ Eh' So Sr H) as Hc. cbn. rewrite (crep_erase _ _ _ Hc). exact Hc.
  - destruct (genm fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (genm_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (genwo fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (genwo_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (gendo fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (gendo_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (gendko fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (gendko_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (genda fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (genda_load_spec _ _ _ _ _ Eh So Sr H).
  - destruct (gendak fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as <-.
    exact (gendak_load_spec _ _ _ _ _ Eh So Sr H).
Qed.

(** What the tables stand for is sorted. *)
Lemma kind_sorted : forall fuel p kd t s, gtabs_ok fuel p kd t s -> StronglySorted flt s.
Proof. intros fuel p [] t s H; cbn in H; [apply H | apply H | exact (crepm_sorted _ _ _ _ H) | exact (crepw_sorted _ _ _ _ H) | exact (crepd_sorted _ _ _ _ H) | exact (crepdk_sorted _ _ _ _ H) | exact (crepa_o_sorted _ _ _ _ H) | exact (crepak_sorted _ _ _ _ H)]. Qed.

(** The tables a tick starts from stand for the state. *)
Lemma gst_tabs_ok : forall c g kd own t, gst_ok c -> gs_mode c = Some (g, kd) -> gst_tabs c g own = Some t ->
  gtabs_ok (cst_fuel (gs_c c)) (cst_prog (gs_c c)) kd t (cst_db (gs_c c)).
Proof.
  intros c g kd own t [_ [_ Hm]] Hmode H. rewrite Hmode in Hm. destruct Hm as [Hg Ht].
  unfold gst_tabs in H. destruct (if own then gs_tabs c else None) as [t0|] eqn:E.
  - injection H as <-. destruct own; [exact (Ht t0 E) | discriminate].
  - destruct (loadable (cst_prog (gs_c c)) (cst_db (gs_c c))) eqn:L; [| discriminate].
    destruct (loadable_spec _ _ L) as [So Sr]. exact (kind_load _ _ _ _ _ _ Hg So Sr H).
Qed.

(** Retagging keeps the rows. *)
Lemma retag_rows : forall p t s, crep p (map erase t) s ->
  map GA (map (fun x => match erase x with GA l => l | _ => [] end) t) = map erase t.
Proof.
  intros p t s [Lt [_ [_ Hst]]]. rewrite map_map. apply nth_error_ext. intros j. rewrite !nth_error_map.
  destruct (nth_error t j) as [x|] eqn:Hj; [| reflexivity]. cbn [option_map]. f_equal.
  rewrite length_map in Lt.
  assert (Hjk : j < length (states_of p)) by (rewrite <- Lt; eapply nth_error_Some_length'; eauto).
  destruct (nth_error (states_of p) j) as [r|] eqn:Hr; [| apply nth_error_None in Hr; lia].
  destruct (Hst j r Hr) as [gs [ts [Hgs _]]]. rewrite nth_error_map, Hj in Hgs. injection Hgs as Hgs.
  rewrite Hgs. reflexivity.
Qed.

(** The generated tick, of each kind: [tick], and tables that stand for
    the next state. *)
Lemma gen_tick_ok : forall fuel p g kd t s inputs t' adds dels outs,
  gmode fuel p kd = Some (g, kd) -> gtabs_ok fuel p kd t s ->
  genc_tick g (pre kd t) (pre_in kd inputs) = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ gtabs_ok fuel p kd t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g kd t s inputs t' adds dels outs Hg Ht Hr. destruct kd; cbn in Hg, Ht, Hr |- *.
  - destruct (genc fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (genc_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
  - destruct (genh_checked fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    unfold retag, retag_ref in Hr.
    rewrite <- (retag_rows _ _ _ Ht) in Ht.
    destruct (genh_inplace_spec fuel p g _ s inputs t' adds dels outs Eh Ht Hr) as [s' [Htk [Hc [Ea [Ed _]]]]].
    eauto.
  - destruct (genm fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (genm_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
  - destruct (genwo fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (genwo_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
  - destruct (gendo fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (gendo_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
  - destruct (gendko fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (gendko_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
  - destruct (genda fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (genda_tick_spec _ _ _ _ _ _ _ _ _ _ Eh Ht Hr).
  - destruct (gendak fuel p) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
    exact (gendak_tick_spec fuel p g t s inputs t' adds dels outs Eh Ht Hr).
Qed.

Theorem gst_tick_spec : forall c own inputs, gst_ok c ->
  match gst_tick c own inputs with
  | Some (sp, outs) =>
      tick (cst_fuel (gs_c c)) (cst_prog (gs_c c)) (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outs) /\
      step_ok (gp_step sp) /\ gst_ok (gp_new sp) /\ gp_old sp = c /\
      sp_old (gp_step sp) = gs_c c /\ sp_new (gp_step sp) = gs_c (gp_new sp) /\
      cst_prog (gs_c (gp_new sp)) = cst_prog (gs_c c) /\ cst_fuel (gs_c (gp_new sp)) = cst_fuel (gs_c c)
  | None => tick (cst_fuel (gs_c c)) (cst_prog (gs_c c)) (cst_db (gs_c c)) inputs = None
  end.
Proof.
  intros c own inputs Hok. pose proof Hok as [Hc [Hk Hm]].
  (* the fallback *)
  assert (Hfb : match (match cst_tick (gs_c c) inputs with
                       | Some (sp, outs) => Some (mk_gstep c (mk_gst (sp_new sp) (gs_mode c) None) sp, outs)
                       | None => None end) with
                | Some (sp, outs) =>
                    tick (cst_fuel (gs_c c)) (cst_prog (gs_c c)) (cst_db (gs_c c)) inputs = Some (cst_db (gs_c (gp_new sp)), outs) /\
                    step_ok (gp_step sp) /\ gst_ok (gp_new sp) /\ gp_old sp = c /\
                    sp_old (gp_step sp) = gs_c c /\ sp_new (gp_step sp) = gs_c (gp_new sp) /\
                    cst_prog (gs_c (gp_new sp)) = cst_prog (gs_c c) /\ cst_fuel (gs_c (gp_new sp)) = cst_fuel (gs_c c)
                | None => tick (cst_fuel (gs_c c)) (cst_prog (gs_c c)) (cst_db (gs_c c)) inputs = None
                end).
  { pose proof (cst_tick_spec (gs_c c) inputs Hc Hk) as H.
    destruct (cst_tick (gs_c c) inputs) as [[sp outs]|]; [| exact H].
    destruct H as [Ht [So [K [Eo [P F]]]]]. cbn [gp_new gp_step gp_old gs_c gs_mode gs_tabs].
    split; [exact Ht |]. split; [exact So |]. split; [| auto].
    split; [exact (proj1 (proj2 So)) |]. split; [exact K |]. cbn [gs_c gs_mode gs_tabs].
    destruct (gs_mode c) as [[g kd]|]; [| reflexivity]. rewrite P, F. split; [exact (proj1 Hm) | discriminate]. }
  unfold gst_tick. destruct (gs_mode c) as [[g kd]|] eqn:Hmode; [| exact Hfb].
  destruct (gst_tabs c g own) as [t|] eqn:Ht; [| exact Hfb].
  destruct (genc_tick g (pre kd t) (pre_in kd inputs)) as [[[[t' adds] dels] outs]|] eqn:Hr; [| exact Hfb].
  pose proof (gst_tabs_ok c g kd own t Hok Hmode Ht) as Htok.
  destruct Hm as [Hg _].
  destruct (gen_tick_ok _ _ _ _ _ _ _ _ _ _ _ Hg Htok Hr) as [s' [Htk [Hc' [Ea Ed]]]].
  pose proof (kind_sorted _ _ _ _ _ Htok) as So.
  destruct (cst_after_spec (gs_c c) inputs s' outs adds dels Hc Hk Htk So Ea Ed) as [D [Sk [K [P F]]]].
  cbn [gp_new gp_step gp_old gs_c gs_mode gs_tabs sp_old sp_new]. rewrite D.
  split; [exact Htk |]. split; [exact Sk |]. split; [| auto].
  split; [exact (proj1 (proj2 Sk)) |]. split; [exact K |]. cbn [gs_c gs_mode gs_tabs]. rewrite P, F, D.
  split; [exact Hg |]. intros t0 E. injection E as <-. exact Hc'.
Qed.

(** In place: the tables a tick starts from are each its slot's carried
    table, and each next table is a new table or its own slot's carried
    table (the printed step inserts into a slot's table only, and the
    tables it returns are fresh or that one). *)
Theorem gst_tick_frame : forall c own inputs g t t' adds dels outs, gst_ok c ->
  gs_mode c = Some (g, KH) -> gst_tabs c g own = Some t ->
  genc_tick g (retag t) inputs = Some (t', adds, dels, outs) ->
  (forall j x, nth_error (retag t) j = Some x -> exists l, x = GRef j l) /\
  (forall j x, nth_error t' j = Some x -> (exists l, x = GA l) \/ (exists l, x = GRef j l)).
Proof.
  intros c own inputs g t t' adds dels outs Hok Hmode Ht Hr.
  pose proof (gst_tabs_ok c g KH own t Hok Hmode Ht) as Htok. cbn in Htok.
  destruct Hok as [_ [_ Hm]]. rewrite Hmode in Hm. destruct Hm as [Hg _].
  cbn in Hg. destruct (genh_checked _ _) as [g'|] eqn:Eh; [| discriminate]. injection Hg as ->.
  split.
  - intros j x Hj. unfold retag, retag_ref in Hj.
    set (rows := map (fun x => match erase x with GA l => l | _ => [] end) t) in *.
    destruct (nth_error rows j) as [l|] eqn:E.
    + rewrite (nth_tagged rows j l E) in Hj. injection Hj as <-. eauto.
    + exfalso. apply nth_error_None in E. apply nth_error_Some_length' in Hj. rewrite length_tagged in Hj. lia.
  - unfold retag, retag_ref in Hr. rewrite <- (retag_rows _ _ _ Htok) in Htok.
    destruct (genh_inplace_spec _ _ g _ _ inputs t' adds dels outs Eh Htok Hr) as [_ [_ [_ [_ [_ Hf]]]]]. exact Hf.
Qed.

(** Every carried state these functions build satisfies the invariant,
    whatever the caller says of ownership. *)
Inductive gst_built : gst -> Prop :=
| gb_new : forall ids fuel p vs keys s mode, gst_built (gst_new_with ids fuel p vs keys s mode)
| gb_config : forall ids budget fuel p vs keys s mode, gst_built (gst_new_config ids budget fuel p vs keys s mode)
| gb_set : forall c s, gst_built c -> gst_built (gp_new (gst_set c s))
| gb_tick : forall c own inputs sp outs, gst_built c -> gst_tick c own inputs = Some (sp, outs) -> gst_built (gp_new sp).

Theorem gst_built_ok : forall c, gst_built c -> gst_ok c.
Proof.
  induction 1 as [ids fuel p vs keys s mode | ids budget fuel p vs keys s mode | c s _ IH | c own inputs sp outs _ IH Ht].
  - apply gst_new_with_spec.
  - apply gst_new_config_spec.
  - apply (gst_set_spec c s IH).
  - pose proof (gst_tick_spec c own inputs IH) as H. rewrite Ht in H. apply H.
Qed.

(** And every step they build is right. *)
Theorem gstep_built_ok : forall c s own inputs sp outs, gst_built c ->
  step_ok (gp_step (gst_set c s)) /\ (gst_tick c own inputs = Some (sp, outs) -> step_ok (gp_step sp)).
Proof.
  intros c s own inputs sp outs Hb. pose proof (gst_built_ok c Hb) as Hok.
  split; [apply (gst_set_spec c s Hok) |].
  intros Ht. pose proof (gst_tick_spec c own inputs Hok) as H. rewrite Ht in H. apply H.
Qed.
