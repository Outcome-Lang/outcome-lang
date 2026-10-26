(** * The state a server carries between incremental ticks

    [IncrProof.itick_spec] says an incremental tick computes [tick] from a
    [pstate] that stands for the current state ([pst_ok]), for a well-formed
    program and a well-typed state. This file packs everything that claim
    needs into one value, [ist]: the program's plan, the fuel, the state, and
    (once an incremental tick has run) the [pstate] standing for that state.
    An [ist] is only built by three functions:

    - [ist_new fuel p s]: the state [s] of program [p], with no [pstate] yet;
    - [ist_with i s]: the state [s] instead of [i]'s (a parallel commit, a
      restored state), same program and fuel, with no [pstate] yet;
    - [ist_tick i inputs]: one reaction; its result carries the next state
      and the [pstate] standing for it.

    Every [ist] they build satisfies [ist_ok] ([ist_built_ok]), and from one
    that does, [ist_tick] gives exactly [tick]'s next state and outputs
    ([ist_tick_spec]). So a server that keeps an [ist] as its current state,
    and builds it only with these functions, never needs to know which state
    a [pstate] was made for: the [ist] says. A missing [pstate] is built (by
    [pst_init]) when an incremental tick needs one, after checking at run
    time what [itick_spec] assumes of the state: sorted and well-typed.
    Inputs are checked to be well-typed on every tick ([tick] keeps a
    well-typed state well-typed only for well-typed inputs); a tick that
    fails a check is a full [tick]. *)

From Stdlib Require Import String List Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Props Incr IncrProof Plan IvmTick.
Import ListNotations.

Record ist : Type := mk_ist {
  ist_cplan : cplan;           (* the incremental plan, strata compiled ([Plan.v]) *)
  ist_fuel : nat;
  ist_wf : bool;               (* [wf_prog] of the plan's program *)
  ist_db : db;                 (* the state *)
  ist_ps : option pstate;      (* standing for [ist_db], once there is one *)
  ist_prev : option rmap       (* the final map of the tick that left [ist_ps] ([IvmTick]) *)
}.

Definition ist_plan (i : ist) : iplan := cp_ip (ist_cplan i).
Definition ist_prog (i : ist) : prog := ip_prog (ist_plan i).

Definition ist_new (fuel : nat) (p : prog) (s : db) : ist :=
  mk_ist (cplan_of p) fuel (wf_prog p) s None None.

Definition ist_with (i : ist) (s : db) : ist :=
  mk_ist (ist_cplan i) (ist_fuel i) (ist_wf i) s None None.

(** The [pstate] an incremental tick starts from, if one applies. *)
Definition ist_start (i : ist) : option pstate :=
  match ist_ps i with
  | Some ps => Some ps
  | None =>
      if ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)
      then Some (pst_init (ist_db i)) else None
  end.

(** A full [tick], when an incremental one does not apply. (A definition of
    its own, not a [let] in [ist_tick]: extracted OCaml is strict, and would
    compute it on every tick.) *)
Definition ist_full (i : ist) (inputs : db) : option (ist * db * db * db) :=
  match tick (ist_fuel i) (ist_prog i) (ist_db i) inputs with
  | Some (s', outs) => Some (ist_with i s', fresh s' (ist_db i), fresh (ist_db i) s', outs)
  | None => None
  end.

(** The state [s] with the facts [adds] added and [dels] removed. On sorted
    lists it walks [s] only up to the last fact that changes and shares the
    rest: a tick that changes nothing (most clock ticks) costs nothing here,
    where listing the state from the [pstate] ([pst_db]) costs the whole
    state. *)
Definition apply_delta (s adds dels : db) : db := fst (merge adds (fresh s dels)).

Lemma apply_delta_spec : forall s s', StronglySorted flt s -> StronglySorted flt s' ->
  apply_delta s (fresh s' s) (fresh s s') = s'.
Proof.
  intros s s' Ss Ss'. unfold apply_delta.
  assert (Sd : StronglySorted flt (fresh s s')) by (apply fresh_sorted, Ss).
  apply fsorted_unique; [apply merge_sorted; apply fresh_sorted; assumption | exact Ss' |].
  intros z. rewrite (proj1 (merge_spec _ _)), (fresh_iff _ _ _ Ss' Ss), (fresh_iff _ _ _ Ss Sd), (fresh_iff _ _ _ Ss Ss').
  destruct (in_dec fact_eq_dec z s); destruct (in_dec fact_eq_dec z s'); tauto.
Qed.

(** The previous final map, when the carried [pstate] came from a tick. *)
Definition ist_po (i : ist) : option rmap := match ist_ps i with Some _ => ist_prev i | None => None end.

(** One reaction: the next carried state, the facts the state gained and
    lost, and the outputs. Re-evaluated non-recursive strata are maintained
    from the previous final map when there is one ([IvmTick.citick_ivm]). *)
Definition ist_tick (i : ist) (inputs : db) : option (ist * db * db * db) :=
  if db_okb (decls (ist_prog i)) inputs then
    match ist_start i with
    | Some ps =>
        match citick_ivm (ist_cplan i) (ist_po i) (ist_fuel i) ps inputs with
        | Some (ps', adds, dels, outs, P') =>
            Some (mk_ist (ist_cplan i) (ist_fuel i) (ist_wf i) (apply_delta (ist_db i) adds dels) (Some ps') P', adds, dels, outs)
        | None => None
        end
    | None => ist_full i inputs
    end
  else ist_full i inputs.

(** ** The invariant *)

Definition ist_ok (i : ist) : Prop :=
  ist_cplan i = cplan_of (ist_prog i) /\ ist_wf i = wf_prog (ist_prog i) /\
  match ist_ps i with
  | Some ps => wf_prog (ist_prog i) = true /\ db_ok (decls (ist_prog i)) (ist_db i) /\
               pst_ok (ist_fuel i) (ist_prog i) ps (ist_db i)
  | None => True
  end /\
  match ist_ps i with
  | Some ps => keyed (ps_map ps) /\ match ist_prev i with Some P => cinv (ist_prog i) P ps | None => True end
  | None => True
  end.

Theorem ist_new_spec : forall fuel p s,
  ist_ok (ist_new fuel p s) /\ ist_prog (ist_new fuel p s) = p /\
  ist_fuel (ist_new fuel p s) = fuel /\ ist_db (ist_new fuel p s) = s.
Proof. intros fuel p s. repeat split. Qed.

Theorem ist_with_spec : forall i s, ist_ok i ->
  ist_ok (ist_with i s) /\ ist_prog (ist_with i s) = ist_prog i /\
  ist_fuel (ist_with i s) = ist_fuel i /\ ist_db (ist_with i s) = s.
Proof. intros i s [Hp [Hw _]]. unfold ist_ok, ist_with, ist_prog in *. cbn. repeat split; assumption. Qed.

Lemma ist_start_ok : forall i ps, ist_ok i -> ist_start i = Some ps ->
  wf_prog (ist_prog i) = true /\ db_ok (decls (ist_prog i)) (ist_db i) /\
  pst_ok (ist_fuel i) (ist_prog i) ps (ist_db i) /\ keyed (ps_map ps) /\
  match ist_po i with Some P => cinv (ist_prog i) P ps | None => True end.
Proof.
  intros i ps [Hp [Hw [Hc Hx]]] Hs. unfold ist_start, ist_po in *. destruct (ist_ps i) as [ps0|].
  - injection Hs as <-. destruct Hc as [H1 [H2 H3]]. destruct Hx as [K Hx].
    split; [exact H1 |]. split; [exact H2 |]. split; [exact H3 |]. split; [exact K | exact Hx].
  - destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)) eqn:E; [| discriminate].
    injection Hs as <-. apply andb_true_iff in E as [E Hdb]. apply andb_true_iff in E as [Hwf Hso].
    split; [rewrite <- Hw; exact Hwf |]. split; [apply db_okb_ok, Hdb |].
    split; [apply pst_init_ok, sorted_b_sorted, Hso |]. split; [apply keyed_build_rmap | exact I].
Qed.

(** [ist_tick] computes [tick]: the same next state and outputs, the facts
    the state gained and lost, and a carried state that again satisfies the
    invariant, for the same program and fuel. *)
Theorem ist_tick_spec : forall i inputs, ist_ok i ->
  match ist_tick i inputs with
  | Some (i', adds, dels, outs) =>
      tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = Some (ist_db i', outs) /\
      ist_ok i' /\ ist_prog i' = ist_prog i /\ ist_fuel i' = ist_fuel i /\
      adds = fresh (ist_db i') (ist_db i) /\ dels = fresh (ist_db i) (ist_db i')
  | None => tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = None
  end.
Proof.
  intros i inputs Hok.
  assert (Hfull : match ist_full i inputs with
                  | Some (i', adds, dels, outs) =>
                      tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = Some (ist_db i', outs) /\
                      ist_ok i' /\ ist_prog i' = ist_prog i /\ ist_fuel i' = ist_fuel i /\
                      adds = fresh (ist_db i') (ist_db i) /\ dels = fresh (ist_db i) (ist_db i')
                  | None => tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = None
                  end).
  { unfold ist_full. destruct (tick (ist_fuel i) (ist_prog i) (ist_db i) inputs) as [[s' outs]|] eqn:Ht; [| reflexivity].
    destruct (ist_with_spec i s' Hok) as [W [Wp [Wf Wd]]]. rewrite Wd.
    split; [reflexivity |]. split; [exact W |]. split; [exact Wp |]. split; [exact Wf |]. split; reflexivity. }
  unfold ist_tick. destruct (db_okb (decls (ist_prog i)) inputs) eqn:Hin; [| exact Hfull].
  destruct (ist_start i) as [ps|] eqn:Hs; [| exact Hfull].
  destruct (ist_start_ok i ps Hok Hs) as [Hwf [Hdb [Hps [Kps HPo]]]].
  pose proof (itick_spec (ist_fuel i) (ist_prog i) ps (ist_db i) inputs Hwf Hdb Hps) as Hi.
  destruct Hok as [Hp [Hw _]]. rewrite <- citick_eq in Hi.
  rewrite <- (citick_ivm_eq (ist_prog i) (ist_po i) (ist_fuel i) ps inputs HPo) in Hi.
  pose proof (citick_ivm_keyed (ist_prog i) (ist_po i) (ist_fuel i) ps inputs) as HK.
  pose proof (citick_ivm_next (ist_prog i) (ist_po i) (ist_fuel i) ps inputs) as HN.
  rewrite <- Hp in Hi, HK, HN.
  destruct (citick_ivm (ist_cplan i) (ist_po i) (ist_fuel i) ps inputs) as [[[[[ps' adds] dels] outs] P']|]; [| exact Hi].
  cbn [drop5] in Hi.
  destruct Hi as [s' [Ht [Hps' [Ha Hd]]]].
  assert (Wps : rm_wf (ps_map ps)) by exact (proj1 (proj2 Hps)).
  specialize (HK ps' adds dels outs P' Wps Kps HPo eq_refl).
  assert (Hdb' : apply_delta (ist_db i) adds dels = s').
  { rewrite Ha, Hd. apply apply_delta_spec; [exact (proj1 Hps) | eapply tick_sorted'; exact Ht]. }
  cbn [ist_db]. rewrite Hdb'.
  split; [exact Ht |]. refine (conj _ (conj eq_refl (conj eq_refl (conj Ha Hd)))).
  unfold ist_ok, ist_prog, ist_plan in *. cbn [ist_cplan ist_wf ist_ps ist_db ist_fuel ist_prev].
  split; [exact Hp |]. split; [exact Hw |]. split.
  - split; [exact Hwf |]. split; [| exact Hps'].
    destruct (tick_sound _ _ _ _ _ _ Hwf Hdb (db_okb_ok _ _ Hin) Ht) as [H _]. exact H.
  - split; [exact HK |]. destruct P' as [P'|]; [| exact I].
    exact (HN ps' adds dels outs P' Wps Kps HPo eq_refl).
Qed.

(** ** Every carried state the three functions build satisfies the invariant *)

Inductive ist_built : ist -> Prop :=
| ib_new : forall fuel p s, ist_built (ist_new fuel p s)
| ib_with : forall i s, ist_built i -> ist_built (ist_with i s)
| ib_tick : forall i inputs i' adds dels outs,
    ist_built i -> ist_tick i inputs = Some (i', adds, dels, outs) -> ist_built i'.

Theorem ist_built_ok : forall i, ist_built i -> ist_ok i.
Proof.
  induction 1 as [fuel p s | i s _ IH | i inputs i' adds dels outs _ IH Ht].
  - apply ist_new_spec.
  - apply ist_with_spec, IH.
  - pose proof (ist_tick_spec i inputs IH) as H. rewrite Ht in H. apply H.
Qed.

(** The theorem the server relies on: from any carried state it built,
    [ist_tick] is [tick] on that state, with that program and fuel. *)
Corollary ist_tick_built : forall i inputs, ist_built i ->
  match ist_tick i inputs with
  | Some (i', adds, dels, outs) =>
      tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = Some (ist_db i', outs) /\
      ist_prog i' = ist_prog i /\ ist_fuel i' = ist_fuel i /\
      adds = fresh (ist_db i') (ist_db i) /\ dels = fresh (ist_db i) (ist_db i')
  | None => tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = None
  end.
Proof.
  intros i inputs Hb. pose proof (ist_tick_spec i inputs (ist_built_ok i Hb)) as H.
  destruct (ist_tick i inputs) as [[[[i' a] d] o]|]; [| exact H].
  destruct H as [Ht [_ R]]. split; [exact Ht | exact R].
Qed.
