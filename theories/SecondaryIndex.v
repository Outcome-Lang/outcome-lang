(** * Bounded, demand-built secondary equality indexes

    Buckets preserve the original row order and duplicates. A table contains
    its source rows and a proof of every lookup; caches can only affect work,
    never the result of a scan. Only repeated scans of unchanged, sufficiently
    large state relations are promoted. One column per relation, at most eight
    relations, and a caller-supplied total indexed-row budget bound retention. *)
From Stdlib Require Import List String Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Incr IncrProof Plan ReadPlan GridPlan.
Import ListNotations.
Open Scope list_scope.

Definition secondary_map := VMap.t db.
Definition secondary_get (m : secondary_map) (v : value) : db :=
  match VMap.find v m with Some fs => fs | None => [] end.

Fixpoint secondary_build (column : nat) (fs : db) : secondary_map :=
  match fs with
  | [] => VMap.empty _
  | f :: rest =>
      let m := secondary_build column rest in
      match nth_error (snd f) column with
      | Some v => VMap.add v (f :: secondary_get m v) m
      | None => m
      end
  end.

Theorem secondary_build_correct : forall column fs v,
  secondary_get (secondary_build column fs) v =
  filter (fun f => guard_lookup column v (snd f)) fs.
Proof.
  intros column fs. induction fs as [|f fs IH]; intros v.
  - unfold secondary_get. cbn [secondary_build filter]. rewrite VMapF.empty_o. reflexivity.
  - cbn [secondary_build filter]. rewrite guard_lookup_eq.
    destruct (nth_error (snd f) column) as [w|] eqn:E; [| apply IH].
    unfold secondary_get at 1. rewrite VMapF.add_o.
    destruct (ValueOTF.eq_dec w v) as [Eq|Ne].
    + change (w = v) in Eq. subst w. rewrite value_eqb_refl. cbn. f_equal. apply IH.
    + change (w <> v) in Ne. destruct (value_eqb v w) eqn:B.
      * apply value_eqb_eq in B. congruence.
      * fold (secondary_get (secondary_build column fs) v). apply IH.
Qed.

(** [secondary_sorted]: whether the rows were found strictly sorted when the
    table was built; a sorted table can follow sparse writes ([SecondaryPatch]). *)
Record secondary_table := mk_secondary_table {
  secondary_column : nat;
  secondary_rows : db;
  secondary_buckets : secondary_map;
  secondary_sorted : bool;
  secondary_correct : forall v, secondary_get secondary_buckets v =
    filter (fun f => guard_lookup secondary_column v (snd f)) secondary_rows;
  secondary_sorted_ok : secondary_sorted = true -> StronglySorted flt secondary_rows
}.
Definition secondary_make (column : nat) (fs : db) : secondary_table :=
  mk_secondary_table column fs (secondary_build column fs) (sorted_b fs)
    (secondary_build_correct column fs) (sorted_b_sorted fs).

(** The extraction shortcut checks physical identity before this exact
    structural equality. False negatives would merely miss reuse; unlike a
    hash, equality never accepts different rows. *)
Definition secondary_same (a b : db) : bool := facts_eqb a b.
Lemma secondary_same_eq : forall a b, secondary_same a b = true -> a = b.
Proof. exact facts_eqb_eq. Qed.

Record secondary_entry := mk_secondary_entry {
  se_relation : rel;
  se_column : nat;
  se_rows : db;
  se_wait : nat;
  se_size : nat;
  se_table : option secondary_table
}.
Definition secondary_cache := list secondary_entry.

Fixpoint secondary_at_least (n : nat) (fs : db) : bool :=
  match n, fs with 0, _ => true | S n, _ :: rest => secondary_at_least n rest | _, _ => false end.
Fixpoint secondary_size (limit : nat) (fs : db) : option nat :=
  match fs, limit with
  | [], _ => Some 0
  | _ :: rest, S n => option_map S (secondary_size n rest)
  | _, _ => None
  end.
Definition secondary_used (cache : secondary_cache) : nat :=
  fold_right (fun e n => se_size e + n) 0 cache.

Definition secondary_find (r : rel) (cache : secondary_cache) : option secondary_entry :=
  find (fun e => String.eqb r (se_relation e)) cache.
Definition secondary_without (rs : list rel) (cache : secondary_cache) : secondary_cache :=
  filter (fun e => negb (mem (se_relation e) rs)) cache.
Fixpoint secondary_fit (budget : nat) (cache : secondary_cache) : secondary_cache :=
  match cache with
  | [] => []
  | e :: rest => if se_size e <=? budget then e :: secondary_fit (budget - se_size e) rest
                else secondary_fit budget rest
  end.
Definition secondary_store (budget : nat) (e : secondary_entry) (cache : secondary_cache) : secondary_cache :=
  secondary_fit budget (e :: firstn 7 (secondary_without [se_relation e] cache)).

Definition secondary_fresh (r : rel) (column : nat) (fs : db) : secondary_entry :=
  mk_secondary_entry r column fs (if secondary_at_least 128 fs then 1 else 0) 0 None.

Definition secondary_advance (budget : nat) (cache : secondary_cache) (e : secondary_entry) : secondary_entry :=
  match se_table e, se_wait e with
  | Some _, _ | _, 0 => e
  | None, S _ =>
      if se_wait e <? 8 then
        mk_secondary_entry (se_relation e) (se_column e) (se_rows e) (S (se_wait e)) 0 None
      else
        match secondary_size (budget - secondary_used (secondary_without [se_relation e] cache)) (se_rows e) with
        | Some n =>
            let t := secondary_make (se_column e) (se_rows e) in
            if 4 <=? VMap.cardinal (secondary_buckets t) then
              mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 n (Some t)
            else mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 0 None
        | None => mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 0 None
        end
  end.

(** Validate cache metadata against its certified table once per scan.
    This also makes the executor correct for arbitrary cache entries. *)
Definition secondary_checked (column : nat) (fs : db) (t : option secondary_table) : option secondary_table :=
  match t with
  | Some t => if Nat.eqb column (secondary_column t) && secondary_same fs (secondary_rows t) then Some t else None
  | None => None
  end.
Lemma secondary_checked_ok : forall column fs ot t,
  secondary_checked column fs ot = Some t -> secondary_column t = column /\ secondary_rows t = fs.
Proof.
  intros column fs [t'|] t E; [| discriminate]. unfold secondary_checked in E.
  destruct (_ && _) eqn:B; [| discriminate]. injection E as <-.
  apply andb_true_iff in B as [Bc Br]. apply Nat.eqb_eq in Bc. apply secondary_same_eq in Br. auto.
Qed.

Definition secondary_obtain (budget : nat) (r : rel) (column : nat) (fs : db) (cache : secondary_cache)
  : option secondary_table * secondary_cache :=
  if Nat.eqb budget 0 then (None, []) else
  match secondary_find r cache with
  | Some old =>
      if Nat.eqb column (se_column old) then
        let e := if secondary_same fs (se_rows old) then secondary_advance budget cache old
                 else secondary_fresh r column fs in
        (secondary_checked column fs (se_table e), secondary_store budget e cache)
      else (None, cache)
  | None => let e := secondary_fresh r column fs in (None, secondary_store budget e cache)
  end.

Theorem secondary_obtain_ok : forall budget r column fs cache t cache',
  secondary_obtain budget r column fs cache = (Some t, cache') ->
  secondary_column t = column /\ secondary_rows t = fs.
Proof.
  intros budget r column fs cache t cache' E. unfold secondary_obtain in E.
  destruct (Nat.eqb budget 0); [discriminate |].
  destruct (secondary_find r cache) as [old|]; [| discriminate].
  destruct (Nat.eqb column (se_column old)); [| discriminate].
  injection E as Et _. eapply secondary_checked_ok; exact Et.
Qed.

Inductive secondary_step :=
| SOrd (st : rstep)
| SIndexed (r : rel) (v : guard_value) (os : list colop) (t : secondary_table).

Definition secondary_step_ok (s : secondary_step) (st : rstep) : Prop :=
  match s with
  | SOrd x => x = st
  | SIndexed r v os t => exists e,
      st = RScan r e KNone os /\ guard_of 0 os = Some (secondary_column t, v) /\
      secondary_rows t = match e with Some (fs, _) => rows_force fs | None => [] end
  end.

Definition secondary_prepare_one (budget : nat) (allowed : rel -> bool) (st : rstep) (cache : secondary_cache)
  : secondary_step * secondary_cache :=
  match st with
  | RScan r (Some (fs, ix)) KNone os =>
      if allowed r then
        match guard_of 0 os with
        | Some (column, v) =>
            let (t, cache') := secondary_obtain budget r column fs cache in
            (match t with Some t => SIndexed r v os t | None => SOrd st end, cache')
        | None => (SOrd st, cache)
        end
      else (SOrd st, cache)
  | _ => (SOrd st, cache)
  end.

Lemma secondary_prepare_one_ok : forall budget allowed st cache,
  secondary_step_ok (fst (secondary_prepare_one budget allowed st cache)) st.
Proof.
  intros budget allowed [r [[fs ix]|] k os|r e k os|e|e|e] cache; try (destruct k); cbn [secondary_prepare_one fst secondary_step_ok]; try reflexivity.
  destruct (allowed r); [| reflexivity]. destruct (guard_of 0 os) as [[column v]|] eqn:G; [| reflexivity].
  destruct (secondary_obtain budget r column fs cache) as [[t|] cache'] eqn:E; [| reflexivity].
  destruct (secondary_obtain_ok _ _ _ _ _ _ _ E) as [C F]. cbn [fst secondary_step_ok].
  exists (Some (fs,ix)). repeat split; auto. rewrite C. exact G.
Qed.

Fixpoint secondary_prepare (budget : nat) (allowed : rel -> bool) (p : list rstep) (cache : secondary_cache)
  : list secondary_step * secondary_cache :=
  match p with
  | [] => ([], cache)
  | st :: rest =>
      let (s, cache1) := secondary_prepare_one budget allowed st cache in
      let (p', cache2) := secondary_prepare budget allowed rest cache1 in (s :: p', cache2)
  end.

Lemma secondary_prepare_ok : forall p budget allowed cache,
  Forall2 secondary_step_ok (fst (secondary_prepare budget allowed p cache)) p.
Proof.
  induction p as [|st p IH]; intros budget allowed cache; [constructor |].
  cbn [secondary_prepare]. pose proof (secondary_prepare_one_ok budget allowed st cache) as H.
  destruct (secondary_prepare_one budget allowed st cache) as [s c1]. cbn [fst] in H.
  pose proof (IH budget allowed c1) as Hp.
  destruct (secondary_prepare budget allowed p c1) as [p' c2]. cbn [fst] in *. constructor; assumption.
Qed.

Definition secondary_lookup (v : guard_value) (t : secondary_table) (sv : list value) : db :=
  match v with
  | GuardConst v => secondary_get (secondary_buckets t) v
  | GuardSlot n => match nth_error sv n with Some v => secondary_get (secondary_buckets t) v | None => [] end
  end.

Lemma secondary_lookup_filter : forall v t sv,
  secondary_lookup v t sv = filter (fun f => guard_test (guard_prepare (Some (secondary_column t,v)) sv) (snd f)) (secondary_rows t).
Proof.
  intros [v|n] t sv; cbn [secondary_lookup guard_test guard_prepare option_map].
  - apply secondary_correct.
  - destruct (nth_error sv n); cbn [guard_test]; [apply secondary_correct |].
    induction (secondary_rows t); cbn; assumption || reflexivity.
Qed.

Fixpoint secondary_exec (p : list secondary_step) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | SIndexed r v os t :: rest =>
      flat_map (fun f => if String.eqb (fst f) r then
        match exec_cols os sv (snd f) with Some sv' => secondary_exec rest sv' | None => [] end
        else []) (secondary_lookup v t sv)
  | SOrd st :: rest =>
      match st with
      | RScan r e k os =>
          let guard := guard_prepare (scan_guard_for k os) sv in
          flat_map (fun f => if String.eqb (fst f) r && guard_test guard (snd f) then
            match exec_cols os sv (snd f) with Some sv' => secondary_exec rest sv' | None => [] end
            else []) (ecands e sv r k)
      | RNot r e k os => if existsb (matches_c r os sv) (ecands e sv r k) then [] else secondary_exec rest sv
      | RLet e => match ceval sv e with Some v => secondary_exec rest (v :: sv) | None => [] end
      | RIf e => match ceval sv e with Some (VBool true) => secondary_exec rest sv | _ => [] end
      | RIn e => match ceval sv e with Some v => flat_map (fun x => secondary_exec rest (x :: sv)) (elems v) | None => [] end
      end
  end.

Lemma secondary_filter_flat : forall (A B : Type) (test : A -> bool) (body : A -> list B) fs,
  (forall f, test f = false -> body f = []) -> flat_map body (filter test fs) = flat_map body fs.
Proof.
  intros A B test body fs H. induction fs as [|f fs IH]; [reflexivity |].
  cbn [filter flat_map]. destruct (test f) eqn:E; [cbn [flat_map]; rewrite IH; reflexivity |].
  rewrite (H f E). cbn. exact IH.
Qed.

Theorem secondary_exec_eq : forall p rp, Forall2 secondary_step_ok p rp ->
  forall sv, secondary_exec p sv = rexec rp sv.
Proof.
  intros p rp H. induction H as [|s st p rp Hs Hp IH]; intros sv; [reflexivity |].
  destruct s as [st'|r v os t].
  - cbn [secondary_step_ok] in Hs. subst st'. destruct st as [r e k os|r e k os|e|e|e]; cbn [secondary_exec rexec].
    + apply flat_map_ext. intros [rr vs]. cbn [fst snd].
      destruct (String.eqb rr r); cbn; [| reflexivity]. destruct (exec_cols os sv vs) as [sv'|] eqn:E.
      * rewrite (scan_guard_necessary k os sv vs sv' E). apply IH.
      * destruct (guard_test _ _); reflexivity.
    + destruct (existsb _ _); [reflexivity | apply IH].
    + destruct (ceval sv e); [apply IH | reflexivity].
    + destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
    + destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
  - destruct Hs as [e [-> [G F]]]. cbn [secondary_exec rexec ecands kval].
    rewrite secondary_lookup_filter, <- G, F.
    rewrite secondary_filter_flat.
    + apply flat_map_ext. intros [rr vs]. cbn [fst snd]. destruct (String.eqb rr r); [| reflexivity].
      destruct (exec_cols os sv vs); [apply IH | reflexivity].
    + intros [rr vs] B. cbn [fst snd] in *. destruct (String.eqb rr r); [| reflexivity].
      destruct (exec_cols os sv vs) as [out|] eqn:E; [| reflexivity].
      pose proof (guard_of_necessary os [] sv vs out E) as P. cbn [List.length app] in P. congruence.
Qed.

Definition secondary_run (budget : nat) (allowed : rel -> bool) (rp : list rstep) (cache : secondary_cache)
  : list (list value) * secondary_cache :=
  if Nat.eqb budget 0 || grid_wanted rp then (grid_rexec rp [], cache) else
  let (p, cache') := secondary_prepare budget allowed rp cache in
  (if existsb (fun st => match st with SIndexed _ _ _ _ => true | _ => false end) p
   then secondary_exec p [] else grid_rexec rp [], cache').

Theorem secondary_run_eq : forall budget allowed rp cache,
  fst (secondary_run budget allowed rp cache) = grid_rexec rp [].
Proof.
  intros budget allowed rp cache. unfold secondary_run. destruct (_ || _); [reflexivity |].
  pose proof (secondary_prepare_ok rp budget allowed cache) as H.
  destruct (secondary_prepare budget allowed rp cache) as [p cache']. cbn [fst] in H |- *.
  destruct (existsb _ p); [rewrite (secondary_exec_eq p rp H), grid_rexec_eq |]; reflexivity.
Qed.

Print Assumptions secondary_run_eq.

(** The retained-row budget counts one shared fact reference per bucket row.
    It is not a byte/RSS limit: map nodes, keys and allocator overhead also
    occupy memory, and a forked evaluator has its own logical budget. *)
Definition secondary_accounted (e : secondary_entry) : Prop :=
  se_size e = match se_table e with Some t => List.length (secondary_rows t) | None => 0 end.
Definition secondary_bounded (budget : nat) (cache : secondary_cache) : Prop :=
  Forall secondary_accounted cache /\ List.length cache <= 8 /\ secondary_used cache <= budget.

Lemma secondary_size_ok : forall fs limit n, secondary_size limit fs = Some n ->
  n = List.length fs /\ n <= limit.
Proof.
  induction fs as [|f fs IH]; intros limit n E.
  - destruct limit; cbn [secondary_size] in E; injection E as <-; cbn; lia.
  -
  destruct limit; [discriminate |]. cbn [secondary_size option_map] in E.
  destruct (secondary_size limit fs) as [k|] eqn:K; [| discriminate]. injection E as <-.
  destruct (IH _ _ K). cbn. lia.
Qed.

Lemma secondary_fit_bound : forall cache budget,
  List.length (secondary_fit budget cache) <= List.length cache /\
  secondary_used (secondary_fit budget cache) <= budget.
Proof.
  induction cache as [|e cache IH]; intros budget; [cbn; lia |].
  cbn [secondary_fit]. destruct (se_size e <=? budget) eqn:B.
  - apply Nat.leb_le in B. destruct (IH (budget - se_size e)). cbn [List.length].
    split; [lia |]. change (se_size e + secondary_used (secondary_fit (budget - se_size e) cache) <= budget). lia.
  - destruct (IH budget). cbn [List.length]. lia.
Qed.

Lemma secondary_fit_accounted : forall cache budget, Forall secondary_accounted cache ->
  Forall secondary_accounted (secondary_fit budget cache).
Proof.
  intros cache budget H. revert budget. induction H; intros budget; cbn [secondary_fit]; [constructor |].
  destruct (se_size x <=? budget); auto.
Qed.

Lemma secondary_without_accounted : forall rs cache, Forall secondary_accounted cache ->
  Forall secondary_accounted (secondary_without rs cache).
Proof. intros rs cache H. apply Forall_forall. intros x I. apply filter_In in I. eapply Forall_forall; eauto. tauto. Qed.

Lemma secondary_fresh_accounted : forall r column fs, secondary_accounted (secondary_fresh r column fs).
Proof. reflexivity. Qed.

Lemma secondary_advance_accounted : forall budget cache e, secondary_accounted e ->
  secondary_accounted (secondary_advance budget cache e).
Proof.
  intros budget cache [r c fs wait size [t|]] H; cbn [secondary_advance se_table se_wait]; [exact H |].
  destruct wait; [exact H |]. destruct (S wait <? 8); [reflexivity |].
  destruct (secondary_size _ _) as [n|] eqn:E; [| reflexivity].
  destruct (4 <=? _); [| reflexivity]. cbn [secondary_accounted secondary_make secondary_rows se_size se_table].
  apply secondary_size_ok in E. tauto.
Qed.

Lemma secondary_store_bounded : forall budget e cache, secondary_accounted e -> Forall secondary_accounted cache ->
  secondary_bounded budget (secondary_store budget e cache).
Proof.
  intros budget e cache He Hc. unfold secondary_store, secondary_bounded.
  split.
  - apply secondary_fit_accounted. constructor; [exact He |].
    pose proof (secondary_without_accounted [se_relation e] cache Hc) as Hw.
    rewrite <- (firstn_skipn 7 (secondary_without [se_relation e] cache)) in Hw.
    apply Forall_app in Hw. tauto.
  - destruct (secondary_fit_bound (e :: firstn 7 (secondary_without [se_relation e] cache)) budget) as [L U].
    split; [| exact U]. cbn [List.length] in L. rewrite length_firstn in L. lia.
Qed.

Theorem secondary_obtain_bounded : forall budget r column fs cache,
  secondary_bounded budget cache -> secondary_bounded budget (snd (secondary_obtain budget r column fs cache)).
Proof.
  intros budget r column fs cache H. unfold secondary_obtain.
  destruct (Nat.eqb budget 0); [split; [constructor | cbn; lia] |].
  destruct (secondary_find r cache) as [old|] eqn:E.
  - destruct (Nat.eqb column (se_column old)); [| exact H]. cbn [snd].
    apply secondary_store_bounded; [| apply H].
    destruct (secondary_same fs (se_rows old)); [| apply secondary_fresh_accounted].
    apply secondary_advance_accounted. unfold secondary_find in E. apply find_some in E as [I _].
    eapply Forall_forall; [apply H | exact I].
  - cbn [snd]. apply secondary_store_bounded; [apply secondary_fresh_accounted | apply H].
Qed.

Print Assumptions secondary_obtain_bounded.

Lemma secondary_prepare_one_bounded : forall budget allowed st cache,
  secondary_bounded budget cache ->
  secondary_bounded budget (snd (secondary_prepare_one budget allowed st cache)).
Proof.
  intros budget allowed [r [[fs ix]|] k os|r e k os|e|e|e] cache H;
    try (destruct k); cbn [secondary_prepare_one snd]; try exact H.
  destruct (allowed r); [| exact H]. destruct (guard_of 0 os) as [[column v]|]; [| exact H].
  pose proof (secondary_obtain_bounded budget r column fs cache H) as B.
  destruct (secondary_obtain budget r column fs cache) as [t cache']. exact B.
Qed.

Lemma secondary_prepare_bounded : forall rp budget allowed cache,
  secondary_bounded budget cache -> secondary_bounded budget (snd (secondary_prepare budget allowed rp cache)).
Proof.
  induction rp as [|st rp IH]; intros budget allowed cache H; [exact H |].
  cbn [secondary_prepare]. pose proof (secondary_prepare_one_bounded budget allowed st cache H) as B.
  destruct (secondary_prepare_one budget allowed st cache) as [s c1].
  pose proof (IH budget allowed c1 B) as R.
  destruct (secondary_prepare budget allowed rp c1) as [p' c2]. exact R.
Qed.

Theorem secondary_run_bounded : forall budget allowed rp cache,
  secondary_bounded budget cache -> secondary_bounded budget (snd (secondary_run budget allowed rp cache)).
Proof.
  intros budget allowed rp cache H. unfold secondary_run. destruct (_ || _); [exact H |].
  pose proof (secondary_prepare_bounded rp budget allowed cache H) as B.
  destruct (secondary_prepare budget allowed rp cache) as [p cache']. exact B.
Qed.

Print Assumptions secondary_run_bounded.
