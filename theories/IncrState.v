(** * The state a server carries between incremental ticks

    [IncrProof.itick_spec] says an incremental tick computes [tick] from a
    [pstate] that stands for the current state ([pst_ok]), for a well-formed
    program and a well-typed state. This file packs everything that claim
    needs into one value, [ist]: the program's plan, the fuel, the state, and
    (once an incremental tick has run) the carried state standing for that
    state ([carry]). An [ist] is only built by three functions:

    - [ist_new fuel p s]: the state [s] of program [p], with nothing carried;
    - [ist_with i s]: the state [s] instead of [i]'s (a parallel commit, a
      restored state), same program and fuel, with nothing carried;
    - [ist_tick i inputs]: one reaction; its result carries the next state
      and what stands for it.

    Every [ist] they build satisfies [ist_ok] ([ist_built_ok]), and from one
    that does, [ist_tick] gives exactly [tick]'s next state and outputs
    ([ist_tick_spec]). So a server that keeps an [ist] as its current state,
    and builds it only with these functions, never needs to know which state
    a carried value was made for: the [ist] says. A missing [pstate] is built
    (by [pst_init]) when an incremental tick needs one, after checking at
    run time what [itick_spec] assumes of the state: sorted and well-typed.
    Inputs are checked to be well-typed on every tick ([tick] keeps a
    well-typed state well-typed only for well-typed inputs); a tick that
    fails a check is a full [tick].

    What is carried after a tick is either a [pstate] and the tick's final
    map ([COld], as [IvmTick.citick_ivm] computes them), or, when strata are
    re-evaluated rather than maintained ([ivm_enabled] off), the same maps
    keyed by relation ids ([CId], [IdMap]): the next tick then runs on ids
    ([IncrMemo.citick_go_memo]), reusing exactly equal recursive indexes;
    [citick_go_memo_spec] reduces it to [IdMap.citick_go_id], whose results agree with what [citick_ivm]
    would compute from the [pstate] the id maps stand for
    ([IdMap.citick_go_id_ag]); [ist_ok] keeps that [pstate] as a witness. *)

From Stdlib Require Import String List Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Props Incr IncrProof Plan IvmTick IdMap IncrMemo SparseIndex SecondaryIndex RecIndex SecondaryTick SecondaryPatch AggMaint AggRows AggTick TopK.
Import ListNotations.

(** Relations whose server keys start in column zero, and their buckets.
    Each bucket key includes the relation name ([first_key]). *)
Definition first_buckets := (list rel * VMap.t db)%type.
Definition buckets_ag (bs : first_buckets) (P : fact -> Prop) : Prop :=
  forall f k, In (fst f) (fst bs) ->
    (In f (getl (VMap.find k (snd bs))) <-> P f /\ first_key f = k).

(** What stands for the state between ticks. *)
Inductive carry : Type :=
| CNone
| COld (ps : pstate) (P : option rmap)
| CId (T : itab) (M : imap) (chd : list rel) (P : option imap) (K : rcache)
| CIx (m : rmap) (bs : first_buckets).  (* relation rows and server key buckets after a compiled tick *)

Record ist : Type := mk_ist {
  ist_cplan : cplan;           (* the incremental plan, strata compiled ([Plan.v]) *)
  ist_icp : icplan;            (* the same on relation ids ([IdMap.v]) *)
  ist_fuel : nat;
  ist_wf : bool;               (* [wf_prog] of the plan's program *)
  ist_ids : bool;              (* whether a tick may carry the state on ids ([ist_carry]) *)
  ist_sbudget : nat;           (* maximum row references in secondary indexes; zero disables *)
  ist_secondary : secondary_cache;
  ist_rec : rec_cache;         (* retained parts of the relations recursive strata read ([RecIndex]) *)
  ist_topk : tk_cache;         (* collected lists of enumerated relations, and their facts ([TopK]) *)
  ist_store : drows;           (* on-demand view of the current table roots *)
  ist_c : carry;               (* roots whose snapshot is [ist_db] *)
  ist_aconf : aconf;           (* the aggregate strata the plan offers, and their row budget ([AggTick]) *)
  ist_agg : acache             (* their group stores, counting the state when carried on ids *)
}.

Definition ist_db (i : ist) : db := rows_force (ist_store i).

Definition ist_plan (i : ist) : iplan := cp_ip (ist_cplan i).
Definition ist_prog (i : ist) : prog := ip_prog (ist_plan i).

(** [ids]: whether ticks may carry the state on relation ids; off, every
    tick runs on names, the evaluator a sandbox's tick bound covers
    ([CostCheck.sandbox_tick]). *)
Definition ist_new_config (ids : bool) (budget fuel : nat) (p : prog) (s : db) : ist :=
  let cp := cplan_of p in let ic := icplan_of cp in
  mk_ist cp ic fuel (wf_prog p) ids (if ids && (secondary_wanted ic || rec_wanted ic) then budget else 0) [] [] (tk_init ic) (Rows s) CNone
    (aconf_of ic (if ids then 16 * budget else 0)) acache_empty.

Definition ist_new_with (ids : bool) (fuel : nat) (p : prog) (s : db) : ist :=
  ist_new_config ids 65536 fuel p s.

Definition ist_new_secondary (budget fuel : nat) (p : prog) (s : db) : ist :=
  ist_new_config true budget fuel p s.

Definition ist_new (fuel : nat) (p : prog) (s : db) : ist := ist_new_with true fuel p s.

Definition ist_with (i : ist) (s : db) : ist :=
  mk_ist (ist_cplan i) (ist_icp i) (ist_fuel i) (ist_wf i) (ist_ids i) (ist_sbudget i) [] [] (tk_reset (ist_topk i)) (Rows s) CNone
    (ist_aconf i) acache_empty.

(** Whether something is carried. *)
Definition ist_carried (i : ist) : bool := match ist_c i with CNone => false | _ => true end.

(** The [pstate] (and previous final map) an incremental tick on names
    starts from, if one applies. *)
Definition ist_start (i : ist) : option (pstate * option rmap) :=
  match ist_c i with
  | COld ps Po => Some (ps, Po)
  | CId _ _ _ _ _ => None
  | _ =>
      if ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)
      then Some (pst_init (ist_db i), None) else None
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

Definition state_view (old next : drows) (adds dels : db) : drows :=
  match adds, dels with [], [] => old | _, _ => next end.

Lemma state_view_eq : forall old adds dels,
  state_view old (Rows (apply_delta (rows_force old) adds dels)) adds dels =
  Rows (apply_delta (rows_force old) adds dels).
Proof. intros [fs] [|a adds] [|d dels]; try reflexivity. destruct fs; reflexivity. Qed.

Lemma apply_delta_spec : forall s s', StronglySorted flt s -> StronglySorted flt s' ->
  apply_delta s (fresh s' s) (fresh s s') = s'.
Proof.
  intros s s' Ss Ss'. unfold apply_delta.
  assert (Sd : StronglySorted flt (fresh s s')) by (apply fresh_sorted, Ss).
  apply fsorted_unique; [apply merge_sorted; apply fresh_sorted; assumption | exact Ss' |].
  intros z. rewrite (proj1 (merge_spec _ _)), (fresh_iff _ _ _ Ss' Ss), (fresh_iff _ _ _ Ss Sd), (fresh_iff _ _ _ Ss Ss').
  destruct (in_dec fact_eq_dec z s); destruct (in_dec fact_eq_dec z s'); tauto.
Qed.

(** What to carry after a tick on names: the same maps on ids when the next
    tick can run on them, else the [pstate] itself. *)
Definition ist_carry (ids : bool) (ic : icplan) (ps' : pstate) (P' : option rmap) : carry :=
  match ps_dirty ps' with
  | Some d =>
      if negb ivm_enabled && ids && ic_ok ic then
        let (T1, M1) := iconv (ic_T0 ic) (NMap.empty rentry) (ps_map ps') in
        match P' with
        | Some P => let (T2, P2) := iconv T1 (NMap.empty rentry) P in CId T2 M1 d (Some P2) rcache_empty
        | None => CId T1 M1 d None rcache_empty
        end
      else COld ps' P'
  | None => COld ps' P'
  end.

(** [itick_ok_c] for a carried state that came from a tick. *)
Definition itick_ok_ci (cp : cplan) (inputs : db) : bool :=
  ip_ok (cp_ip cp) && negb (existsb (fun r => rs_mem r (cp_hset cp)) (fact_rels inputs)).

Lemma itick_ok_ci_eq : forall cp ps inputs ch, ps_dirty ps = Some ch -> itick_ok_ci cp inputs = itick_ok_c cp ps inputs.
Proof. intros cp ps inputs ch H. unfold itick_ok_ci, itick_ok_c. rewrite H, andb_true_r. reflexivity. Qed.

(** The relations that keep a strict row list beside their first-key index
    after a write ([SparseIndex.repair_entry]): none. A written relation's
    rows are listed from its patched index when a rule first reads them, so
    a write of a few rows costs the index's patch, not a pass over the
    relation: merging a write into a strict list, kept for the relations a
    rule scans ([SparseIndex.scan_rows]), walked the whole list on every
    write tick (#235). Both choices are proved ([repair_maps_ag], [repair_ps_ok]
    take any). *)
Definition strict_rows (_ : rel) : bool := false.

(** One reaction: the next carried state, the facts the state gained and
    lost, and the outputs. *)
Definition ist_tick (i : ist) (inputs : db) : option (ist * db * db * db) :=
  if db_okb (decls (ist_prog i)) inputs then
    match ist_c i with
    | CId T M chd Po K =>
        if negb ivm_enabled && ic_ok (ist_icp i) && itick_ok_ci (ist_cplan i) inputs then
          let '(result, K', topk', secondary', rec', ac') :=
            citick_go_pages (ist_aconf i) (ist_sbudget i) (ist_icp i) Po (ist_fuel i) T M chd inputs K (ist_topk i) (ist_secondary i) (ist_rec i) (ist_agg i) in
          match result with
          | Some (T', M', d', adds, dels, outs, Mf) =>
              let Mr := repair_maps strict_rows (ip_nh (ist_plan i)) T M adds dels T' M' in
              let (Ms, secondary2) := spatch (ip_nh (ist_plan i)) (ist_sbudget i) T M T' adds dels Mr secondary' in
              Some (mk_ist (ist_cplan i) (ist_icp i) (ist_fuel i) (ist_wf i) (ist_ids i)
                      (ist_sbudget i) secondary2 rec' (tk_patch adds dels topk')
                      (state_view (ist_store i) (snapshot_rows (ip_nh (ist_plan i)) T' Ms) adds dels)
                      (CId T' Ms d'
                        (match Po with Some _ => Some Mf | None => None end) K')
                      (ist_aconf i) (apatch (ist_aconf i) T' Ms adds dels ac'), adds, dels, outs)
          | None => None
          end
        else ist_full i inputs
    | _ =>
        match ist_start i with
        | Some (ps, Po) =>
            match citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs with
            | Some (ps', adds, dels, outs, P') =>
                Some (mk_ist (ist_cplan i) (ist_icp i) (ist_fuel i) (ist_wf i) (ist_ids i) (ist_sbudget i) [] [] (tk_reset (ist_topk i)) (ready_rows (apply_delta (ist_db i) adds dels))
                        (ist_carry (ist_ids i) (ist_icp i) ps' P') (ist_aconf i) acache_empty, adds, dels, outs)
            | None => None
            end
        | None => ist_full i inputs
        end
    end
  else ist_full i inputs.

(** ** The invariant *)

(** A [pstate] (and previous final map) standing for [i]'s state. *)
Definition ghost_ok (i : ist) (ps : pstate) (Po : option rmap) : Prop :=
  wf_prog (ist_prog i) = true /\ db_ok (decls (ist_prog i)) (ist_db i) /\
  pst_ok (ist_fuel i) (ist_prog i) ps (ist_db i) /\ keyed (ps_map ps) /\
  match Po with Some P => cinv (ist_prog i) P ps | None => True end.

(** Id maps standing for a [pstate] and previous final map; the aggregate
    stores and the kept lists of pages ([TopK.tk_ok]) stand for the state. *)
Definition id_ok (ic : icplan) (T : itab) (M : imap) (ps : pstate) (Po : option imap) (Pg : option rmap)
    (ac : acache) (s : db) (tk : tk_cache) : Prop :=
  ivm_enabled = false /\ icplan_ok ic /\ tab_ok T /\ tab_ext (ic_T0 ic) T /\ iag T M (ps_map ps) /\ ibnd T M /\
  pag T Po Pg /\ agg_ok ic ac s /\ sync_all M ac /\ tk_ok tk s.

Definition carry_ok (i : ist) (c : carry) : Prop :=
  match c with
  | CNone => True
  | COld ps Po => ghost_ok i ps Po
  | CId T M chd Po K => rcache_ok K /\ exists ps Pg, ghost_ok i ps Pg /\ ps_dirty ps = Some chd /\
      id_ok (ist_icp i) T M ps Po Pg (ist_agg i) (ist_db i) (ist_topk i)
  | CIx m bs => StronglySorted flt (ist_db i) /\
      (forall r, StronglySorted flt (rfacts m r) /\ forall f, In f (rfacts m r) <-> In f (ist_db i) /\ fst f = r) /\
      buckets_ag bs (fun f => In f (ist_db i))
  end.

Definition ist_ok (i : ist) : Prop :=
  ist_cplan i = cplan_of (ist_prog i) /\ ist_icp i = icplan_of (ist_cplan i) /\
  ist_wf i = wf_prog (ist_prog i) /\ carry_ok i (ist_c i).

Theorem ist_new_with_spec : forall ids fuel p s,
  ist_ok (ist_new_with ids fuel p s) /\ ist_prog (ist_new_with ids fuel p s) = p /\
  ist_fuel (ist_new_with ids fuel p s) = fuel /\ ist_db (ist_new_with ids fuel p s) = s /\
  ist_ids (ist_new_with ids fuel p s) = ids.
Proof. intros ids fuel p s. repeat split. Qed.

Theorem ist_new_config_spec : forall ids budget fuel p s,
  ist_ok (ist_new_config ids budget fuel p s) /\ ist_prog (ist_new_config ids budget fuel p s) = p /\
  ist_fuel (ist_new_config ids budget fuel p s) = fuel /\ ist_db (ist_new_config ids budget fuel p s) = s.
Proof. intros. repeat split. Qed.

Theorem ist_new_spec : forall fuel p s,
  ist_ok (ist_new fuel p s) /\ ist_prog (ist_new fuel p s) = p /\
  ist_fuel (ist_new fuel p s) = fuel /\ ist_db (ist_new fuel p s) = s.
Proof. intros fuel p s. repeat split. Qed.

Theorem ist_with_spec : forall i s, ist_ok i ->
  ist_ok (ist_with i s) /\ ist_prog (ist_with i s) = ist_prog i /\
  ist_fuel (ist_with i s) = ist_fuel i /\ ist_db (ist_with i s) = s.
Proof. intros i s [Hp [Hi [Hw _]]]. unfold ist_ok, ist_with, ist_prog in *. cbn. repeat split; assumption. Qed.

Lemma ist_start_ok : forall i ps Po, ist_ok i -> ist_start i = Some (ps, Po) -> ghost_ok i ps Po.
Proof.
  intros i ps Po [Hp [Hi [Hw Hc]]] Hs. unfold ist_start in Hs. destruct (ist_c i) as [| ps0 Po0 | T M chd P0 K | m bs] eqn:Ec.
  1, 4: destruct (ist_wf i && sorted_b (ist_db i) && db_okb (decls (ist_prog i)) (ist_db i)) eqn:E; [| discriminate];
    injection Hs as <- <-; apply andb_true_iff in E as [E Hdb]; apply andb_true_iff in E as [Hwf Hso];
    split; [rewrite <- Hw; exact Hwf |]; split; [apply db_okb_ok, Hdb |];
    split; [apply pst_init_ok, sorted_b_sorted, Hso |]; split; [apply keyed_build_rmap | exact I].
  - injection Hs as <- <-. exact Hc.
  - discriminate.
Qed.

(** A tick on names from a [pstate] that stands for the state. *)
Lemma old_step : forall i ps Po inputs, ist_ok i -> ghost_ok i ps Po -> db_okb (decls (ist_prog i)) inputs = true ->
  match citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs with
  | Some (ps', adds, dels, outs, P') =>
      tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = Some (apply_delta (ist_db i) adds dels, outs) /\
      db_ok (decls (ist_prog i)) (apply_delta (ist_db i) adds dels) /\
      pst_ok (ist_fuel i) (ist_prog i) ps' (apply_delta (ist_db i) adds dels) /\ keyed (ps_map ps') /\
      match P' with Some P => cinv (ist_prog i) P ps' | None => True end /\
      adds = fresh (apply_delta (ist_db i) adds dels) (ist_db i) /\ dels = fresh (ist_db i) (apply_delta (ist_db i) adds dels)
  | None => tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = None
  end.
Proof.
  intros i ps Po inputs [Hp _] [Hwf [Hdb [Hps [Kps HPo]]]] Hin.
  pose proof (itick_spec (ist_fuel i) (ist_prog i) ps (ist_db i) inputs Hwf Hdb Hps) as Hi.
  rewrite <- citick_eq in Hi.
  rewrite <- (citick_ivm_eq (ist_prog i) Po (ist_fuel i) ps inputs HPo) in Hi.
  pose proof (citick_ivm_keyed (ist_prog i) Po (ist_fuel i) ps inputs) as HK.
  pose proof (citick_ivm_next (ist_prog i) Po (ist_fuel i) ps inputs) as HN.
  rewrite <- Hp in Hi, HK, HN.
  destruct (citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs) as [[[[[ps' adds] dels] outs] P']|]; [| exact Hi].
  cbn [drop5] in Hi.
  destruct Hi as [s' [Ht [Hps' [Ha Hd]]]].
  assert (Wps : rm_wf (ps_map ps)) by exact (proj1 (proj2 Hps)).
  specialize (HK ps' adds dels outs P' Wps Kps HPo eq_refl).
  assert (Hdb' : apply_delta (ist_db i) adds dels = s').
  { rewrite Ha, Hd. apply apply_delta_spec; [exact (proj1 Hps) | eapply tick_sorted'; exact Ht]. }
  rewrite Hdb'. split; [exact Ht |].
  split; [destruct (tick_sound _ _ _ _ _ _ Hwf Hdb (db_okb_ok _ _ Hin) Ht) as [H _]; exact H |].
  split; [exact Hps' |]. split; [exact HK |]. split; [| split; assumption].
  destruct P' as [P'|]; [| exact I]. exact (HN ps' adds dels outs P' Wps Kps HPo eq_refl).
Qed.

(** The carried value after a tick on names stands for the new state. *)
Lemma ist_carry_ok : forall i ids ic ps' P', ist_icp i = ic -> ic = icplan_of (ist_cplan i) -> ghost_ok i ps' P' ->
  agg_ok ic (ist_agg i) (ist_db i) -> (forall M, sync_all M (ist_agg i)) -> tk_ok (ist_topk i) (ist_db i) ->
  carry_ok i (ist_carry ids ic ps' P').
Proof.
  intros i ids ic ps' P' Ei Hi G Hagg Hsy Htopk. subst ic. unfold ist_carry.
  destruct (ps_dirty ps') as [d|] eqn:Hd; [| exact G].
  destruct (negb ivm_enabled && ids && ic_ok (ist_icp i)) eqn:E; [| exact G].
  apply andb_true_iff in E as [Eoff Eok]. apply andb_true_iff in Eoff as [Eoff _]. apply negb_true_iff in Eoff.
  assert (Hic : icplan_ok (ist_icp i)) by (rewrite Hi in *; apply icplan_of_ok, Eok).
  assert (HT0 : tab_ok (ic_T0 (ist_icp i))) by apply Hic.
  pose proof (iconv_ag (ic_T0 (ist_icp i)) (NMap.empty rentry) (ps_map ps') HT0 (iag_empty _) (ibnd_empty _)) as C1.
  destruct (iconv (ic_T0 (ist_icp i)) (NMap.empty rentry) (ps_map ps')) as [T1 M1]. destruct C1 as [Ht1 [G1 [HA1 B1]]].
  destruct P' as [P|].
  - pose proof (iconv_ag T1 (NMap.empty rentry) P Ht1 (iag_empty _) (ibnd_empty _)) as C2.
    destruct (iconv T1 (NMap.empty rentry) P) as [T2 P2]. destruct C2 as [Ht2 [G2 [HA2 B2]]].
    destruct (iag_grow T1 T2 M1 (ps_map ps') HA1 B1 G2) as [HA1' B1'].
    split; [apply rcache_empty_ok |]. exists ps', (Some P). split; [exact G |]. split; [exact Hd |].
    split; [exact Eoff |]. split; [exact Hic |]. split; [exact Ht2 |].
    split; [exact (tab_ext_trans _ _ _ (proj1 G1) (proj1 G2)) |]. split; [exact HA1' |]. split; [exact B1' |].
    split; [split; assumption | split; [exact Hagg | split; [apply Hsy | exact Htopk]]].
  - split; [apply rcache_empty_ok |]. exists ps', None. split; [exact G |]. split; [exact Hd |].
    split; [exact Eoff |]. split; [exact Hic |]. split; [exact Ht1 |]. split; [exact (proj1 G1) |].
    split; [exact HA1 |]. split; [exact B1 | split; [exact I | split; [exact Hagg | split; [apply Hsy | exact Htopk]]]].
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
  pose proof Hok as [Hp [Hi [Hw Hc]]].
  (* a tick on names, from a pstate standing for the state *)
  assert (Hold : forall ps Po, ghost_ok i ps Po -> db_okb (decls (ist_prog i)) inputs = true ->
    match (match citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs with
           | Some (ps', adds, dels, outs, P') =>
               Some (mk_ist (ist_cplan i) (ist_icp i) (ist_fuel i) (ist_wf i) (ist_ids i) (ist_sbudget i) [] [] (tk_reset (ist_topk i)) (ready_rows (apply_delta (ist_db i) adds dels))
                       (ist_carry (ist_ids i) (ist_icp i) ps' P') (ist_aconf i) acache_empty, adds, dels, outs)
           | None => None
           end) with
    | Some (i', adds, dels, outs) =>
        tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = Some (ist_db i', outs) /\
        ist_ok i' /\ ist_prog i' = ist_prog i /\ ist_fuel i' = ist_fuel i /\
        adds = fresh (ist_db i') (ist_db i) /\ dels = fresh (ist_db i) (ist_db i')
    | None => tick (ist_fuel i) (ist_prog i) (ist_db i) inputs = None
    end).
  { intros ps Po G Hin. pose proof (old_step i ps Po inputs Hok G Hin) as S.
    destruct (citick_ivm (ist_cplan i) Po (ist_fuel i) ps inputs) as [[[[[ps' adds] dels] outs] P']|]; [| exact S].
    destruct S as [Ht [Hdb' [Hps' [K' [HP' [Ha Hd]]]]]].
    cbn [ist_db ist_prog ist_plan ist_cplan ist_fuel]. split; [exact Ht |].
    split; [| split; [reflexivity | split; [reflexivity | split; assumption]]].
    unfold ist_ok. cbn [ist_cplan ist_icp ist_wf ist_c]. unfold ist_prog, ist_plan in *. cbn [ist_cplan].
    split; [exact Hp |]. split; [exact Hi |]. split; [exact Hw |].
    apply ist_carry_ok; [reflexivity | cbn [ist_icp ist_cplan]; exact Hi | | apply agg_ok_empty | intros M0; apply sync_all_empty | apply tk_reset_ok].
    unfold ghost_ok, ist_prog, ist_plan. cbn [ist_cplan ist_db ist_fuel].
    split; [exact (proj1 G) |]. split; [exact Hdb' |]. split; [exact Hps' |]. split; [exact K' | exact HP']. }
  unfold ist_tick. destruct (db_okb (decls (ist_prog i)) inputs) eqn:Hin; [| exact Hfull].
  destruct (ist_c i) as [| ps0 Po0 | T M chd Po K | m bs] eqn:Ec.
  4: destruct (ist_start i) as [[ps Po]|] eqn:Hs; [| exact Hfull]; apply Hold; [apply (ist_start_ok i ps Po Hok Hs) | first [exact Hin | reflexivity]].
  - destruct (ist_start i) as [[ps Po]|] eqn:Hs; [| exact Hfull]. apply Hold; [apply (ist_start_ok i ps Po Hok Hs) | first [exact Hin | reflexivity]].
  - destruct (ist_start i) as [[ps Po]|] eqn:Hs; [| exact Hfull]. apply Hold; [apply (ist_start_ok i ps Po Hok Hs) | first [exact Hin | reflexivity]].
  - destruct (negb ivm_enabled && ic_ok (ist_icp i) && itick_ok_ci (ist_cplan i) inputs) eqn:E; [| exact Hfull].
    apply andb_true_iff in E as [_ Eok].
    unfold carry_ok in Hc. destruct Hc as [HK [ps [Pg [G [Hd Hid]]]]].
    pose proof Hid as [Hoff [Hic [Ht [Hx [HA [Hb [HP [HAgg [HSyn Htopk]]]]]]]]].
    assert (Hcp : ic_cp (ist_icp i) = ist_cplan i) by (rewrite Hi; apply icplan_of_cp).
    assert (Hrd : cp_rd (ic_cp (ist_icp i)) = readers_of (cp_strata (ic_cp (ist_icp i)))).
    { rewrite Hcp, Hp. reflexivity. }
    assert (Hcpp : ic_cp (ist_icp i) = cplan_of (ist_prog i)) by (rewrite Hcp; exact Hp).
    pose proof (citick_go_id_ag (ist_prog i) (ist_icp i) Po Pg (ist_fuel i) T M ps chd inputs Hoff Hic Hcpp Hrd Hd
                  (proj1 (proj2 (proj1 (proj2 (proj2 G))))) (proj1 (proj2 (proj2 (proj2 G)))) Ht Hx HA Hb HP) as R.
    rewrite Hcp in R.
    pose proof (old_step i ps Pg inputs Hok G Hin) as S. unfold citick_ivm in S.
    rewrite <- (itick_ok_ci_eq (ist_cplan i) ps inputs chd Hd), Eok in S.
    (* what the strata may rely on: the state relations are the state's, inputs are not state *)
    pose proof (proj1 (proj2 (proj2 G))) as Hps0.
    assert (Hnh : nh_of (ist_icp i) = ip_nh (iplan_of (ist_prog i))).
    { unfold nh_of. rewrite Hcpp. reflexivity. }
    destruct Hps0 as [Ss0 [Wps0 Hps0]]. rewrite Hd in Hps0. destruct Hps0 as [Hsep0 [Ag0 _]].
    assert (Hsep : strata_sep (strata (ist_prog i)) (nh_of (ist_icp i)) = true) by (rewrite Hnh; exact Hsep0).
    assert (NH : forall x, In x (nh_of (ist_icp i)) -> ~ In x (flat_map heads (strata (ist_prog i)))).
    { intros x Hx0 Hh. rewrite Hnh in Hx0. exact (strata_sep_nh _ _ x Hsep0 Hh Hx0). }
    assert (Agn : agree_on (fun x => In x (nh_of (ist_icp i))) (ps_map ps) (ist_db i)) by exact (agree_on_weaken _ _ _ _ NH Ag0).
    assert (Hinp : forall x, In x (fact_rels inputs) -> ~ In x (nh_of (ist_icp i))).
    { intros x Hx0 Hxn. unfold itick_ok_ci in Eok. apply andb_true_iff in Eok as [_ Eok]. apply negb_true_iff in Eok.
      assert (Hm : rs_mem x (cp_hset (ist_cplan i)) = true).
      { apply rs_mem_spec. rewrite Hp. cbn [cplan_of cp_hset]. apply rs_of_In, in_app_iff. right.
        rewrite <- Hnh. exact Hxn. }
      assert (existsb (fun r => rs_mem r (cp_hset (ist_cplan i))) (fact_rels inputs) = true)
        by (apply existsb_exists; exists x; split; assumption).
      congruence. }
    assert (Hset : forall x, In x (fact_rels inputs) -> rs_mem x (cp_hset (ic_cp (ist_icp i))) = false).
    { intros x Hx0. rewrite Hcp. unfold itick_ok_ci in Eok. apply andb_true_iff in Eok as [_ Eok']. apply negb_true_iff in Eok'.
      destruct (rs_mem x (cp_hset (ist_cplan i))) eqn:E; [| reflexivity]. exfalso.
      assert (existsb (fun r => rs_mem r (cp_hset (ist_cplan i))) (fact_rels inputs) = true)
        by (apply existsb_exists; exists x; split; assumption).
      congruence. }
    pose proof (citick_go_pages_spec (ist_aconf i) (ist_sbudget i) (ist_icp i) Po (ist_fuel i) T M chd inputs K (ist_topk i)
                  (ist_secondary i) (ist_rec i) (ist_agg i) (ist_prog i) (ps_map ps) (ist_db i)
                  Hic Hcpp Ss0 Hsep Ht Hx HA Wps0 (proj1 (proj2 (proj2 (proj2 G)))) Agn Hinp Hset HK HAgg HSyn Htopk) as RM.
    destruct (citick_go_pages (ist_aconf i) (ist_sbudget i) (ist_icp i) Po (ist_fuel i) T M chd inputs K (ist_topk i) (ist_secondary i) (ist_rec i) (ist_agg i))
      as [[[[[result Knext] topk_next] secondary_next] rec_next] ac_next].
    cbn zeta in RM. cbn [fst snd] in RM. destruct RM as [RE [HKnext [Htopk_next [HAnext HSnext]]]]. rewrite <- RE in R.
    destruct result as [[[[[[[T' M'] d'] adds] dels] outs] Mf]|];
      destruct (citick_go_ivm (ist_cplan i) Pg (ist_fuel i) ps inputs) as [[[[[ps' adds'] dels'] outs'] mf]|];
      try contradiction; [| exact S].
    destruct R as [Ht' [Hx' [HA' [Hb' [Hd' [-> [-> [-> [HAf Hbf]]]]]]]]].
    destruct S as [Htk [Hdb' [Hps' [K' [HP' [Ha Hdl]]]]]].
    assert (HSrc : source_ok T M).
    { apply (source_ok_ag T M (ps_map ps) HA). exact (proj1 (proj2 (proj1 (proj2 (proj2 G))))). }
    destruct (repair_maps_ag strict_rows (ip_nh (ist_plan i)) T M adds' dels' T' M' (ps_map ps') Ht' HA' Hb') as [HAr Hbr].
    assert (HDelta : map_delta (ip_nh (ist_plan i)) T M (ps_map ps') adds' dels').
    { replace (ist_plan i) with (iplan_of (ist_prog i)) by (unfold ist_plan; rewrite Hp; reflexivity).
      exact (carried_map_delta (ist_fuel i) (ist_prog i) ps ps' (ist_db i)
        (apply_delta (ist_db i) adds' dels') T M adds' dels' (proj1 (proj2 (proj2 G))) Hps' HA Ha Hdl). }
    destruct (repair_ps_ok strict_rows (ip_nh (ist_plan i)) T M adds' dels' (ist_fuel i) (ist_prog i) ps'
      (apply_delta (ist_db i) adds' dels') _ HSrc Hps' K' HP' HDelta) as [Hpr [Kr HPr]].
    set (psr := repair_ps strict_rows (ip_nh (ist_plan i)) T M adds' dels' ps') in *.
    assert (HDr : map_delta (ip_nh (ist_plan i)) T M (ps_map psr) adds' dels').
    { destruct (repair_rmaps_spec strict_rows (ip_nh (ist_plan i)) T M adds' dels' (ps_map ps')
        HSrc (proj1 (proj2 Hps')) HDelta) as [_ [F _]].
      intros r Hr f. unfold psr, repair_ps. cbn [ps_map]. rewrite F. exact (HDelta r Hr f). }
    assert (Hdr : ps_dirty psr = Some d') by exact Hd'.
    destruct (spatch_ok (ip_nh (ist_plan i)) (ist_sbudget i) T M T' adds' dels'
      (repair_maps strict_rows (ip_nh (ist_plan i)) T M adds' dels' T' M') secondary_next
      (ist_fuel i) (ist_prog i) psr (apply_delta (ist_db i) adds' dels') _ Ht' HAr Hbr Hpr Kr HPr HDr)
      as [ms [HAs [Hbs [Hps_s [Ks HPs]]]]].
    rewrite Hdr in Hps_s, HPs.
    (* the rows the stores claim are no next relation's: the repairs leave them *)
    assert (Enh : forall y, hd_ok (ist_icp i) y = true -> ~ In y (ip_nh (ist_plan i))).
    { intros y Ok C. unfold hd_ok in Ok. apply andb_true_iff in Ok as [_ Ok]. apply negb_true_iff in Ok.
      replace (ist_plan i) with (iplan_of (ist_prog i)) in C by (unfold ist_plan; rewrite Hp; reflexivity).
      rewrite <- Hnh in C. apply mem_iff in C. congruence. }
    assert (HSs : sync_all (fst (spatch (ip_nh (ist_plan i)) (ist_sbudget i) T M T' adds' dels'
      (repair_maps strict_rows (ip_nh (ist_plan i)) T M adds' dels' T' M') secondary_next)) ac_next).
    { apply (sync_all_frame (ist_icp i) (ist_db i) M' _ ac_next HAnext HSnext). intros y j Hy Ok.
      unfold iget. rewrite (spatch_other _ _ _ _ _ _ _ _ _ y j Ht' (Hx' _ _ Hy) (Enh y Ok)).
      rewrite (repair_maps_other _ _ _ _ _ _ _ _ y j Ht' (Hx' _ _ Hy) (Enh y Ok)). reflexivity. }
    revert HAs Hbs HSs.
    destruct (spatch (ip_nh (ist_plan i)) (ist_sbudget i) T M T' adds' dels'
      (repair_maps strict_rows (ip_nh (ist_plan i)) T M adds' dels' T' M') secondary_next) as [Ms secondary2].
    cbn [fst]. intros HAs Hbs HSs.
    assert (D : id_state_rows (ip_nh (ist_plan i)) T' Ms = apply_delta (ist_db i) adds' dels').
    { replace (ip_nh (ist_plan i)) with (ip_nh (iplan_of (ist_prog i))) at 1
        by (unfold ist_plan; rewrite Hp; reflexivity).
      eapply (id_state_rows_spec _ _ (mk_pst ms (Some d'))); [exact Hps_s | reflexivity | exact HAs]. }
    unfold snapshot_rows. rewrite D. unfold ist_db at 1. rewrite state_view_eq.
    cbn [ist_db ist_prog ist_plan ist_cplan ist_fuel]. split; [exact Htk |].
    split; [| split; [reflexivity | split; [reflexivity | split; assumption]]].
    unfold ist_ok. cbn [ist_cplan ist_icp ist_wf ist_c]. unfold ist_prog, ist_plan in *. cbn [ist_cplan].
    split; [exact Hp |]. split; [exact Hi |]. split; [exact Hw |].
    split; [exact HKnext |]. exists (mk_pst ms (Some d')), (match Pg, ps_dirty ps with None, Some _ => None | _, _ => Some mf end).
    rewrite Hd. split.
    + unfold ghost_ok, ist_prog, ist_plan. cbn [ist_cplan ist_db ist_fuel].
      split; [exact (proj1 G) |]. split; [exact Hdb' |]. split; [exact Hps_s |]. split; [exact Ks |].
      rewrite Hd in HPs. exact HPs.
    + split; [reflexivity |]. split; [exact Hoff |]. split; [exact Hic |]. split; [exact Ht' |]. split; [exact Hx' |].
      split; [exact HAs |]. split; [exact Hbs |]. split.
      * destruct Po as [P|]; destruct Pg as [Pr|]; cbn [pag] in HP |- *; try contradiction; [split; assumption | exact I].
      * (* the stores and the kept lists follow the delta *)
        pose proof Hps_s as [Ss1 [Ws1 Hps1]]. cbn [ps_dirty ps_map] in Hps1. destruct Hps1 as [Hsep1 [Ag1 _]].
        split.
        -- apply (apatch_ok (ist_aconf i) (ist_icp i) ac_next (ist_db i) (apply_delta (ist_db i) adds' dels') T' Ms ms adds' dels'
                 HAnext Ss0 Ss1 Ha Hdl HAs Ws1).
           exact (agree_on_weaken _ _ _ _ NH Ag1).
        -- split; [apply apatch_sync, HSs |].
           exact (tk_patch_ok adds' dels' topk_next (ist_db i) (apply_delta (ist_db i) adds' dels') Ss0 Ss1 Ha Hdl Htopk_next).
Qed.

(** ** Every carried state the three functions build satisfies the invariant *)

Inductive ist_built : ist -> Prop :=
| ib_new : forall ids fuel p s, ist_built (ist_new_with ids fuel p s)
| ib_config : forall ids budget fuel p s, ist_built (ist_new_config ids budget fuel p s)
| ib_with : forall i s, ist_built i -> ist_built (ist_with i s)
| ib_tick : forall i inputs i' adds dels outs,
    ist_built i -> ist_tick i inputs = Some (i', adds, dels, outs) -> ist_built i'.

(** Ticks and [ist_with] keep whether the state may be carried on ids. *)
Lemma ist_with_ids : forall i s, ist_ids (ist_with i s) = ist_ids i.
Proof. reflexivity. Qed.

Lemma ist_tick_ids : forall i inputs i' adds dels outs,
  ist_tick i inputs = Some (i', adds, dels, outs) -> ist_ids i' = ist_ids i.
Proof.
  intros i inputs i' adds dels outs E. unfold ist_tick, ist_full in E.
  repeat match type of E with
  | context [match ?x with _ => _ end] => destruct x; try discriminate
  end; injection E as <-; reflexivity.
Qed.

Theorem ist_built_ok : forall i, ist_built i -> ist_ok i.
Proof.
  induction 1 as [ids fuel p s | ids budget fuel p s | i s _ IH | i inputs i' adds dels outs _ IH Ht].
  - apply ist_new_with_spec.
  - apply ist_new_config_spec.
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
