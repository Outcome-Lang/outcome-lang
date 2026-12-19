(** * The carried Wasm backend with the in-module reclaim, end to end

    [wasm_compile_r] is [GirWasmEntry.wasm_compile] with
    [GirWasmReclaim.add_reclaim] applied to its module (when that accepts
    it: carried schemas of flat columns, strings included; otherwise the
    module as it was). This is what the runtime runs for the proved profile
    with OL_WASM_RECLAIM_MODE=module (runtime/wasmrt/girwasm.ml,
    [theorem_module]).

    [GirWasmEndToEnd]'s theorems hold for it as they are ([wasm_load_sound_r],
    [wasm_step_sound_r]): the appended function changes no other function's
    invocations (GirWasmReclaimFuncs.invoke_add_func), and [holds] reads a
    module only through its data segments, which [add_func] keeps.

    [wasm_reclaim_sound]: on an instance that holds a state, after any host
    writes ([host_writes]: in particular the arena top raised over the free
    memory copy 1 moves into), a normal return of the "reclaim" export
    leaves an instance that holds the same state, with both globals at the
    carried region's new top ([GirWasmReclaimSound.add_reclaim_sound]).

    [wasm_run_sound_r]: any run of ticks with reclaims between them
    observes exactly [tick]'s outputs and gained and lost facts, tick by
    tick ([ticks_agree]), and ends holding the last state. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  WasmSub WasmCodec GirWasm GirWasmTick GirWasmCarried GirWasmCarriedStep Carried GirServer CompilerCertificate
  GirWasmEntry GirWasmEndToEnd GirWasmReclaim GirWasmReclaimFuncs GirWasmReclaimSound.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

Definition with_reclaim (W : wasm_program) : wasm_program :=
  match add_reclaim (wp_module W) (wp_sts W) with
  | Some M' => mk_wasm_program (wp_fuel W) (wp_prog W) (wp_code W) (wp_ins W) (wp_sts W) (wp_outs W) M'
  | None => W
  end.

Definition wasm_compile_r_b (use_ins : bool) (fuel : nat) (p : prog) : option wasm_program :=
  option_map with_reclaim (wasm_compile_b use_ins fuel p).

Definition wasm_compile_r : nat -> prog -> option wasm_program := wasm_compile_r_b true.
Definition wasm_compile_st_r : nat -> prog -> option wasm_program := wasm_compile_r_b false.

Lemma wasm_compile_r_b_inv : forall use_ins fuel p W, wasm_compile_r_b use_ins fuel p = Some W ->
  exists W0, wasm_compile_b use_ins fuel p = Some W0 /\ W = with_reclaim W0.
Proof.
  intros use_ins fuel p W H. unfold wasm_compile_r_b in H.
  destruct (wasm_compile_b use_ins fuel p) as [W0|]; [| discriminate].
  injection H as <-. exists W0. auto.
Qed.

Lemma wasm_compile_r_inv : forall fuel p W, wasm_compile_r fuel p = Some W ->
  exists W0, wasm_compile fuel p = Some W0 /\ W = with_reclaim W0.
Proof. exact (wasm_compile_r_b_inv true). Qed.

Lemma wasm_compile_st_r_inv : forall fuel p W, wasm_compile_st_r fuel p = Some W ->
  exists W0, wasm_compile_st fuel p = Some W0 /\ W = with_reclaim W0.
Proof. exact (wasm_compile_r_b_inv false). Qed.

(** What [with_reclaim] keeps. *)
Lemma with_reclaim_fields : forall W,
  wp_fuel (with_reclaim W) = wp_fuel W /\ wp_prog (with_reclaim W) = wp_prog W /\
  wp_code (with_reclaim W) = wp_code W /\ wp_ins (with_reclaim W) = wp_ins W /\
  wp_sts (with_reclaim W) = wp_sts W /\ wp_outs (with_reclaim W) = wp_outs W /\
  wm_data (wp_module (with_reclaim W)) = wm_data (wp_module W).
Proof.
  intros W. unfold with_reclaim. destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A;
    [| repeat split].
  unfold add_reclaim in A. destruct (wm_globals (wp_module W)); [discriminate |].
  destruct (_ && _); [| discriminate]. injection A as <-. cbn. repeat split.
Qed.

Lemma wp_rows_r : forall W, wp_rows (with_reclaim W) = wp_rows W.
Proof. intros W. unfold wp_rows. destruct (with_reclaim_fields W) as (_ & _ & _ & _ & -> & -> & _). reflexivity. Qed.

(** [holds] reads the module only through its data segments. *)
Lemma holds_r : forall W s g m, holds (with_reclaim W) s g m <-> holds W s g m.
Proof.
  intros W s g m. unfold with_reclaim.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A; [| reflexivity].
  unfold add_reclaim in A. destruct (wm_globals (wp_module W)); [discriminate |].
  destruct (_ && _); [| discriminate]. injection A as <-. reflexivity.
Qed.

(** Every function the compiler's module exports by name is one of its
    own: its invocations in [with_reclaim]'s module are the same. *)
Lemma export_below_b : forall use_ins fuel p W name k, wasm_compile_b use_ins fuel p = Some W ->
  find_export name (wm_exports (wp_module W)) = Some (EFunc k) ->
  (k < List.length (wm_funcs (wp_module W)))%nat.
Proof.
  intros use_ins fuel p W name k Comp Ex.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (_ & _ & _ & _ & Module).
  unfold compile_carried in Module.
  destruct (GirWasm.cstep _ _ _ _ _ _ _) as [[fs c1]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cload _ _ _ _ _) as [[fl c2]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd c3]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  injection Module as Module. rewrite <- Module in Ex |- *. cbn [wm_exports wm_funcs] in Ex |- *.
  cbn [Datatypes.length]. rewrite !length_app. cbn [Datatypes.length]. unfold inst_base in Ex.
  cbn [find_export] in Ex.
  repeat match type of Ex with context [String.eqb ?a ?b] => destruct (String.eqb a b) end;
    try (injection Ex as <-); try discriminate; lia.
Qed.

Lemma export_below : forall fuel p W name k, wasm_compile fuel p = Some W ->
  find_export name (wm_exports (wp_module W)) = Some (EFunc k) ->
  (k < List.length (wm_funcs (wp_module W)))%nat.
Proof. exact (export_below_b true). Qed.

Lemma no_reclaim_export_b : forall use_ins fuel p W, wasm_compile_b use_ins fuel p = Some W ->
  find_export reclaim_name (wm_exports (wp_module W)) = None.
Proof.
  intros use_ins fuel p W Comp.
  destruct (wasm_compile_b_inv _ _ _ _ Comp) as (_ & _ & _ & _ & Module).
  unfold compile_carried in Module.
  destruct (GirWasm.cstep _ _ _ _ _ _ _) as [[fs c1]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cload _ _ _ _ _) as [[fl c2]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd c3]|]; [| discriminate]. cbn [GirGen.obind] in Module.
  injection Module as Module. rewrite <- Module. reflexivity.
Qed.

Lemma no_reclaim_export : forall fuel p W, wasm_compile fuel p = Some W ->
  find_export reclaim_name (wm_exports (wp_module W)) = None.
Proof. exact (no_reclaim_export_b true). Qed.

(** An export of the compiler's module, in [with_reclaim]'s module: the
    same function, with the same invocations. *)
Lemma invoke_r_b : forall use_ins fuel p W name k F args g m,
  wasm_compile_b use_ins fuel p = Some W ->
  find_export name (wm_exports (wp_module W)) = Some (EFunc k) ->
  find_export name (wm_exports (wp_module (with_reclaim W))) = Some (EFunc k) /\
  invoke F (wp_module (with_reclaim W)) k args g m = invoke F (wp_module W) k args g m.
Proof.
  intros use_ins fuel p W name k F args g m Comp Ex. unfold with_reclaim.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A; [| auto].
  unfold add_reclaim in A. destruct (wm_globals (wp_module W)); [discriminate |].
  destruct (_ && _) eqn:C; [| discriminate]. injection A as <-. cbn [wp_module].
  assert (Calls : calls_ok (wp_module W) = true) by (repeat rewrite andb_true_iff in C; tauto).
  split; [exact (find_export_add_func _ _ _ name (EFunc k) Ex) |].
  apply (invoke_add_func _ _ _ Calls). exact (export_below_b use_ins fuel p W name k Comp Ex).
Qed.

Lemma invoke_r : forall fuel p W name k F args g m,
  wasm_compile fuel p = Some W ->
  find_export name (wm_exports (wp_module W)) = Some (EFunc k) ->
  find_export name (wm_exports (wp_module (with_reclaim W))) = Some (EFunc k) /\
  invoke F (wp_module (with_reclaim W)) k args g m = invoke F (wp_module W) k args g m.
Proof. exact (invoke_r_b true). Qed.


Lemma find_export_app_back : forall name n es es' d,
  String.eqb name n = false ->
  find_export name (es ++ [(n, es')]) = Some d -> find_export name es = Some d.
Proof.
  intros name n es es' d Ne. induction es as [|[n0 d0] es IH]; cbn [find_export app].
  - rewrite String.eqb_sym, Ne. discriminate.
  - destruct (String.eqb n0 name); [tauto | exact IH].
Qed.

(** An export other than "reclaim" of [with_reclaim]'s module is the
    compiler module's. *)
Lemma export_r_back : forall W name d, String.eqb name reclaim_name = false ->
  find_export name (wm_exports (wp_module (with_reclaim W))) = Some d ->
  find_export name (wm_exports (wp_module W)) = Some d.
Proof.
  intros W name d Ne Ex. unfold with_reclaim in Ex.
  destruct (add_reclaim (wp_module W) (wp_sts W)) as [M'|] eqn:A; [| exact Ex].
  unfold add_reclaim in A. destruct (wm_globals (wp_module W)); [discriminate |].
  destruct (_ && _); [| discriminate]. injection A as <-. cbn [wp_module add_func wm_exports] in Ex.
  exact (find_export_app_back _ _ _ _ _ Ne Ex).
Qed.

(** ** Load and step, as in GirWasmEndToEnd *)

Theorem wasm_load_sound_r_b : forall use_ins fuel p W s g m lim hp base img k F sf st,
  wasm_compile_r_b use_ins fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof.
  intros use_ins fuel p W s g m lim hp base img k F sf st Comp Sorted States Loadable G0 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_r_b_inv _ _ _ _ Comp) as (W0 & Comp0 & ->).
  destruct (with_reclaim_fields W0) as (_ & _ & Ec & _ & Es & _ & Ed).
  assert (Load0 : loadable_at W0 g m lim).
  { destruct Loadable as (hp0 & z1 & tail & Eg & A & Le & Hb & Data).
    exists hp0, z1, tail. rewrite Es in Hb. rewrite Ed in Data. auto. }
  pose proof (export_r_back W0 load_name _ eq_refl Export) as Ex0.
  destruct (invoke_r_b use_ins fuel p W0 load_name k F [V32 (Z.of_nat base)] g m Comp0 Ex0) as [_ Inv].
  rewrite Inv in Run. rewrite Es, Ec in Enc.
  destruct (wasm_load_sound_b use_ins fuel p W0 s g m lim hp base img k F sf st Comp0 Sorted States Load0 G0 Ex0 Enc Agree Gap Bound Run)
    as [Stack H]. split; [exact Stack | apply (proj2 (holds_r W0 _ _ _)); exact H].
Qed.

Theorem wasm_load_sound_r : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_r fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof. exact (wasm_load_sound_r_b true). Qed.

Theorem wasm_load_sound_st_r : forall fuel p W s g m lim hp base img k F sf st,
  wasm_compile_st_r fuel p = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds W s (s_globals sf) (s_mem sf).
Proof. exact (wasm_load_sound_r_b false). Qed.

Theorem wasm_step_sound_r_b : forall use_ins fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_r_b use_ins fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof.
  intros use_ins fuel p W s g m g' m' inputs base img k F sf st hp' top
    Comp Holds Host G0 G1 Export Enc Agree Gap Bound Run.
  destruct (wasm_compile_r_b_inv _ _ _ _ Comp) as (W0 & Comp0 & ->).
  destruct (with_reclaim_fields W0) as (_ & _ & Ec & Ei & _ & _ & _).
  pose proof (export_r_back W0 step_name _ eq_refl Export) as Ex0.
  destruct (invoke_r_b use_ins fuel p W0 step_name k F [V32 (Z.of_nat base)] g' m' Comp0 Ex0) as [_ Inv].
  rewrite Inv in Run. rewrite Ei, Ec in Enc.
  apply (proj1 (holds_r W0 s g m)) in Holds.
  destruct (wasm_step_sound_b use_ins fuel p W0 s g m g' m' inputs base img k F sf st hp' top
    Comp0 Holds Host G0 G1 Ex0 Enc Agree Gap Bound Run) as (s' & outputs & h & Tick & Stack & Holds' & Rows).
  exists s', outputs, h. split; [exact Tick |]. split; [exact Stack |]. split; [apply (proj2 (holds_r W0 _ _ _)); exact Holds' |].
  rewrite wp_rows_r, Ec. exact Rows.
Qed.

Theorem wasm_step_sound_r : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_r fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof. exact (wasm_step_sound_r_b true). Qed.

Theorem wasm_step_sound_st_r : forall fuel p W s g m g' m' inputs base img k F sf st hp' top,
  wasm_compile_st_r fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel p s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).
Proof. exact (wasm_step_sound_r_b false). Qed.

(** ** Reclaim *)

Theorem wasm_reclaim_sound_b : forall use_ins fuel p W s g m g' m' k F sf st,
  wasm_compile_r_b use_ins fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  invoke F (wp_module W) k [] g' m' = ONormal sf st ->
  holds W s (s_globals sf) (s_mem sf) /\
  exists t r tail, st = [V32 r] /\ s_globals sf = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail.
Proof.
  intros use_ins fuel p W s g m g' m' k F sf st Comp Holds Host Ex Run.
  pose proof (holds_host W s g m g' m' Holds Host) as (rows & Rep & Ready).
  destruct (wasm_compile_r_b_inv _ _ _ _ Comp) as (W0 & Comp0 & EW).
  unfold with_reclaim in EW.
  destruct (add_reclaim (wp_module W0) (wp_sts W0)) as [M'|] eqn:A.
  - subst W. cbn [wp_module wp_sts wp_prog] in *.
    destruct (add_reclaim_sound _ _ M' rows F k g' m' sf st A Ex Ready Run)
      as (t & r & tail & Est & _ & Gl & Ready').
    split; [exists rows; split; [exact Rep | exact Ready'] |].
    exists t, r, tail. auto.
  - subst W. rewrite (no_reclaim_export_b use_ins fuel p W0 Comp0) in Ex. discriminate.
Qed.

Theorem wasm_reclaim_sound : forall fuel p W s g m g' m' k F sf st,
  wasm_compile_r fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  invoke F (wp_module W) k [] g' m' = ONormal sf st ->
  holds W s (s_globals sf) (s_mem sf) /\
  exists t r tail, st = [V32 r] /\ s_globals sf = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail.
Proof. exact (wasm_reclaim_sound_b true). Qed.

Theorem wasm_reclaim_sound_st : forall fuel p W s g m g' m' k F sf st,
  wasm_compile_st_r fuel p = Some W ->
  holds W s g m -> host_writes g m g' m' ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  invoke F (wp_module W) k [] g' m' = ONormal sf st ->
  holds W s (s_globals sf) (s_mem sf) /\
  exists t r tail, st = [V32 r] /\ s_globals sf = V32 (Z.of_N t) :: V32 (Z.of_N t) :: tail.
Proof. exact (wasm_reclaim_sound_b false). Qed.

(** ** Any number of ticks, with reclaims between them *)

Inductive wasm_run_r (W : wasm_program) (k kr : nat) : list val -> mem ->
    list (db * list (list (list value))) -> list val -> mem -> Prop :=
| rr_done : forall g m, wasm_run_r W k kr g m [] g m
| rr_tick : forall g m g1 m1 hp1 top inputs base img F sf h rd rest g' m',
    host_writes g m g1 m1 ->
    nth_error g1 0 = Some (V32 (Z.of_N hp1)) -> nth_error g1 1 = Some (V32 (Z.of_N top)) ->
    encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm inputs)) base = Some img ->
    wc_agrees (getm m1) base img ->
    top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp1 ->
    invoke F (wp_module W) k [V32 (Z.of_nat base)] g1 m1 = ONormal sf [V32 (Z.of_N h)] ->
    decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
    wasm_run_r W k kr (s_globals sf) (s_mem sf) rest g' m' ->
    wasm_run_r W k kr g m ((inputs, rd) :: rest) g' m'
| rr_reclaim : forall g m g1 m1 F sf st evs g' m',
    host_writes g m g1 m1 ->
    invoke F (wp_module W) kr [] g1 m1 = ONormal sf st ->
    wasm_run_r W k kr (s_globals sf) (s_mem sf) evs g' m' ->
    wasm_run_r W k kr g m evs g' m'.

Theorem wasm_run_sound_r_b : forall use_ins fuel p W k kr,
  wasm_compile_r_b use_ins fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds W s g m -> wasm_run_r W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof.
  intros use_ins fuel p W k kr Comp Export ExR evs s g m g' m' Holds Run. revert s Holds.
  induction Run as [g m | g m g1 m1 hp1 top inputs base img F sf h rd rest g' m'
      Host G0 G1 Enc Agree Gap Bound Call Dec Rest IH
    | g m g1 m1 F sf st evs g' m' Host Call Rest IH]; intros s Holds.
  - exists s. split; [reflexivity | exact Holds].
  - destruct (wasm_step_sound_r_b use_ins fuel p W s g m g1 m1 inputs base img k F sf _ hp1 top
      Comp Holds Host G0 G1 Export Enc Agree Gap Bound Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' Holds') as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
  - destruct (wasm_reclaim_sound_b use_ins fuel p W s g m g1 m1 kr F sf st Comp Holds Host ExR Call) as [Holds' _].
    exact (IH s Holds').
Qed.

Theorem wasm_run_sound_r : forall fuel p W k kr,
  wasm_compile_r fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds W s g m -> wasm_run_r W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof. exact (wasm_run_sound_r_b true). Qed.

Theorem wasm_run_sound_st_r : forall fuel p W k kr,
  wasm_compile_st_r fuel p = Some W ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  find_export reclaim_name (wm_exports (wp_module W)) = Some (EFunc kr) ->
  forall evs s g m g' m', holds W s g m -> wasm_run_r W k kr g m evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds W s_end g' m'.
Proof. exact (wasm_run_sound_r_b false). Qed.

Timeout 300 Print Assumptions wasm_load_sound_r.
Timeout 300 Print Assumptions wasm_load_sound_st_r.
Timeout 300 Print Assumptions wasm_step_sound_r.
Timeout 300 Print Assumptions wasm_step_sound_st_r.
Timeout 300 Print Assumptions wasm_reclaim_sound.
Timeout 300 Print Assumptions wasm_reclaim_sound_st.
Timeout 300 Print Assumptions wasm_run_sound_r.
Timeout 300 Print Assumptions wasm_run_sound_st_r.
