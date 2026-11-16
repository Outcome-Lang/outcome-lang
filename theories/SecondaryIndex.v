(** * Bounded, demand-built secondary equality indexes

    Buckets preserve the original row order and duplicates. A table contains
    its source rows and a proof of every lookup; caches can only affect work,
    never the result of a scan. Only repeated scans of unchanged, sufficiently
    large state relations are promoted. One column per relation, at most eight
    relations, and a caller-supplied total indexed-row budget bound retention. *)
From Stdlib Require Import List String Bool Arith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Incr IncrProof Plan ReadPlan GridPlan SecondaryOrder.
Import ListNotations.
Open Scope list_scope.

Definition secondary_map := VMap.t db.
Definition secondary_get (m : secondary_map) (v : value) : db :=
  match VMap.find v m with Some fs => fs | None => [] end.

(** The buckets of [fs] by [column], by plain recursion: what
    [secondary_build] computes ([secondary_build_eq]). *)
Fixpoint secondary_build_ref (column : nat) (fs : db) : secondary_map :=
  match fs with
  | [] => VMap.empty _
  | f :: rest =>
      let m := secondary_build_ref column rest in
      match nth_error (snd f) column with
      | Some v => VMap.add v (f :: secondary_get m v) m
      | None => m
      end
  end.

Definition secondary_build_step (column : nat) (m : secondary_map) (f : fact) : secondary_map :=
  match nth_error (snd f) column with
  | Some v => VMap.add v (f :: secondary_get m v) m
  | None => m
  end.

(** The buckets, built from the last row back in loops (a reversal and a
    fold), so a relation of any size takes no stack (ol.js: Rules.v, "Loops
    for long lists"). *)
Definition secondary_build (column : nat) (fs : db) : secondary_map :=
  fold_left (secondary_build_step column) (rev_append fs []) (VMap.empty _).

Lemma secondary_build_eq : forall column fs, secondary_build column fs = secondary_build_ref column fs.
Proof.
  intros column fs. unfold secondary_build. rewrite <- rev_alt.
  induction fs as [|f fs IH]; [reflexivity |].
  cbn [rev]. rewrite fold_left_app, IH. reflexivity.
Qed.

Theorem secondary_build_correct : forall column fs v,
  secondary_get (secondary_build column fs) v =
  filter (fun f => guard_lookup column v (snd f)) fs.
Proof.
  intros column fs. rewrite secondary_build_eq. induction fs as [|f fs IH]; intros v.
  - unfold secondary_get. cbn [secondary_build_ref filter]. rewrite VMapF.empty_o. reflexivity.
  - cbn [secondary_build_ref filter]. rewrite guard_lookup_eq.
    destruct (nth_error (snd f) column) as [w|] eqn:E; [| apply IH].
    unfold secondary_get at 1. rewrite VMapF.add_o.
    destruct (ValueOTF.eq_dec w v) as [Eq|Ne].
    + change (w = v) in Eq. subst w. rewrite value_eqb_refl. cbn. f_equal. apply IH.
    + change (w <> v) in Ne. destruct (value_eqb v w) eqn:B.
      * apply value_eqb_eq in B. congruence.
      * fold (secondary_get (secondary_build_ref column fs) v). apply IH.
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

(** [se_order]: the table's buckets ordered for a range guard
    ([SecondaryOrder]); [se_owait] counts the range reads seen without one,
    and it is built at [se_oneed] of them (which doubles each time a write
    drops an order, so a relation written between reads stops paying for
    orders it cannot keep). *)
Record secondary_entry := mk_secondary_entry {
  se_relation : rel;
  se_column : nat;
  se_rows : db;
  se_wait : nat;
  se_size : nat;
  se_table : option secondary_table;
  se_order : option order_table;
  se_owait : nat;
  se_oneed : nat
}.
Definition secondary_cache := list secondary_entry.

Fixpoint secondary_at_least (n : nat) (fs : db) : bool :=
  match n, fs with 0, _ => true | S n, _ :: rest => secondary_at_least n rest | _, _ => false end.
(** [Some] of the length of [fs] when it is at most [limit], by plain
    recursion: what [secondary_size] computes ([secondary_size_eq]). *)
Fixpoint secondary_size_ref (limit : nat) (fs : db) : option nat :=
  match fs, limit with
  | [], _ => Some 0
  | _ :: rest, S n => option_map S (secondary_size_ref n rest)
  | _, _ => None
  end.

(** The same, counted in a loop. *)
Fixpoint secondary_size_go (acc limit : nat) (fs : db) : option nat :=
  match fs, limit with
  | [], _ => Some acc
  | _ :: rest, S n => secondary_size_go (S acc) n rest
  | _, _ => None
  end.

Definition secondary_size (limit : nat) (fs : db) : option nat := secondary_size_go 0 limit fs.

Lemma secondary_size_eq : forall limit fs, secondary_size limit fs = secondary_size_ref limit fs.
Proof.
  assert (G : forall fs acc limit, secondary_size_go acc limit fs = option_map (Nat.add acc) (secondary_size_ref limit fs)).
  { induction fs as [|f fs IH]; intros acc limit.
    - destruct limit; cbn; rewrite Nat.add_0_r; reflexivity.
    - destruct limit as [|n]; [reflexivity |]. cbn [secondary_size_go secondary_size_ref]. rewrite IH.
      destruct (secondary_size_ref n fs) as [k|]; [| reflexivity]. cbn. f_equal. lia. }
  intros limit fs. unfold secondary_size. rewrite G. destruct (secondary_size_ref limit fs); reflexivity.
Qed.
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
  mk_secondary_entry r column fs (if secondary_at_least 128 fs then 1 else 0) 0 None None 0 8.

Definition secondary_advance (budget : nat) (cache : secondary_cache) (e : secondary_entry) : secondary_entry :=
  match se_table e, se_wait e with
  | Some _, _ | _, 0 => e
  | None, S _ =>
      if se_wait e <? 8 then
        mk_secondary_entry (se_relation e) (se_column e) (se_rows e) (S (se_wait e)) 0 None None 0 (se_oneed e)
      else
        match secondary_size (budget - secondary_used (secondary_without [se_relation e] cache)) (se_rows e) with
        | Some n =>
            let t := secondary_make (se_column e) (se_rows e) in
            if 4 <=? VMap.cardinal (secondary_buckets t) then
              mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 n (Some t) None 0 (se_oneed e)
            else mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 0 None None 0 (se_oneed e)
        | None => mk_secondary_entry (se_relation e) (se_column e) (se_rows e) 0 0 None None 0 (se_oneed e)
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
| SIndexed (r : rel) (v : guard_value) (os : list colop) (t : secondary_table)
(* an indexed scan whose next step is an upper bound [h] on a column it binds *)
| SRanged (r : rel) (v : guard_value) (os : list colop) (t : secondary_table) (h : grid_half) (o : order_table).

Definition indexed_ok (r : rel) (v : guard_value) (os : list colop) (t : secondary_table) (st : rstep) : Prop :=
  exists e, st = RScan r e KNone os /\ guard_of 0 os = Some (secondary_column t, v) /\
    secondary_rows t = match e with Some (fs, _) => rows_force fs | None => [] end.

Definition secondary_step_ok (s : secondary_step) (st : rstep) : Prop :=
  match s with
  | SOrd x => x = st
  | SIndexed r v os t => indexed_ok r v os t st
  | SRanged _ _ _ _ _ _ => False
  end.

Definition ranged_ok (r : rel) (v : guard_value) (os : list colop) (t : secondary_table) (h : grid_half)
    (o : order_table) (st next : rstep) : Prop :=
  indexed_ok r v os t st /\ secondary_sorted t = true /\
  ot_column o = secondary_column t /\ ot_rows o = secondary_rows t /\ ot_os o = os /\ ot_slot o = gh_slot h /\
  exists e', next = RIf e' /\ grid_upper (grid_nbinds os) (ce_t e') = Some h.

Inductive secondary_steps_ok : list secondary_step -> list rstep -> Prop :=
| sso_nil : secondary_steps_ok [] []
| sso_step : forall s st p rp, secondary_step_ok s st -> secondary_steps_ok p rp ->
    secondary_steps_ok (s :: p) (st :: rp)
| sso_ranged : forall r v os t h o st next p rp, ranged_ok r v os t h o st next ->
    secondary_steps_ok p (next :: rp) -> secondary_steps_ok (SRanged r v os t h o :: p) (st :: next :: rp).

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

(** *** The ordered buckets of a table, when a range guard follows its scan *)

Definition range_hint (os : list colop) (rest : list rstep) : option grid_half :=
  match rest with RIf e :: _ => grid_upper (grid_nbinds os) (ce_t e) | _ => None end.

Lemma table_buckets : forall t key b, VMap.find key (secondary_buckets t) = Some b ->
  b = filter (fun f => guard_lookup (secondary_column t) key (snd f)) (secondary_rows t).
Proof. intros t key b E. rewrite <- (secondary_correct t key). unfold secondary_get. rewrite E. reflexivity. Qed.

Definition order_checked (t : secondary_table) (os : list colop) (h : grid_half) (o : order_table) : bool :=
  Nat.eqb (ot_column o) (secondary_column t) && secondary_same (ot_rows o) (secondary_rows t)
  && colops_eqb (ot_os o) os && Nat.eqb (ot_slot o) (gh_slot h).

Definition order_fits (t : secondary_table) (os : list colop) (h : grid_half) (o : order_table) : Prop :=
  ot_column o = secondary_column t /\ ot_rows o = secondary_rows t /\ ot_os o = os /\ ot_slot o = gh_slot h.

Lemma order_checked_ok : forall t os h o, order_checked t os h o = true -> order_fits t os h o.
Proof.
  intros t os h o H. unfold order_checked in H.
  apply andb_true_iff in H as [H Hs]. apply andb_true_iff in H as [H Ho]. apply andb_true_iff in H as [Hc Hr].
  split; [apply Nat.eqb_eq, Hc |]. split; [apply secondary_same_eq, Hr |].
  split; [apply colops_eqb_eq, Ho | apply Nat.eqb_eq, Hs].
Qed.

Definition entry_with_order (e : secondary_entry) (o : option order_table) (waited : nat) : secondary_entry :=
  mk_secondary_entry (se_relation e) (se_column e) (se_rows e) (se_wait e) (se_size e) (se_table e) o waited (se_oneed e).

(** The order of sorted table [t] for the bound [h]: the retained one when it
    is of this table and guard, else built once enough range reads have
    asked for it. Any other entry state leaves the scan to its bucket. *)
Definition secondary_order (budget : nat) (r : rel) (t : secondary_table) (os : list colop) (h : grid_half)
    (cache : secondary_cache) : option order_table * secondary_cache :=
  if secondary_sorted t then
    match secondary_find r cache with
    | Some e =>
        match se_order e with
        | Some o => (if order_checked t os h o then Some o else None, cache)
        | None =>
            if se_oneed e <=? S (se_owait e) then
              let o := order_make (secondary_column t) (secondary_rows t) os (gh_slot h) (secondary_buckets t)
                         (table_buckets t) in
              (Some o, secondary_store budget (entry_with_order e (Some o) 0) cache)
            else (None, secondary_store budget (entry_with_order e None (S (se_owait e))) cache)
        end
    | None => (None, cache)
    end
  else (None, cache).

Lemma secondary_order_ok : forall budget r t os h cache o cache',
  secondary_order budget r t os h cache = (Some o, cache') -> secondary_sorted t = true /\ order_fits t os h o.
Proof.
  intros budget r t os h cache o cache' E. unfold secondary_order in E.
  destruct (secondary_sorted t) eqn:Hsorted; [| discriminate]. split; [reflexivity |].
  destruct (secondary_find r cache) as [e|]; [| discriminate].
  destruct (se_order e) as [o'|].
  - destruct (order_checked t os h o') eqn:C; [| discriminate]. injection E as <- _. apply order_checked_ok, C.
  - destruct (se_oneed e <=? S (se_owait e)); [| discriminate]. injection E as <- _. repeat split.
Qed.

Definition secondary_ranged (budget : nat) (rest : list rstep) (s : secondary_step) (cache : secondary_cache)
  : secondary_step * secondary_cache :=
  match s with
  | SIndexed r v os t =>
      match range_hint os rest with
      | Some h =>
          let (oo, cache') := secondary_order budget r t os h cache in
          (match oo with Some o => SRanged r v os t h o | None => s end, cache')
      | None => (s, cache)
      end
  | _ => (s, cache)
  end.

Fixpoint secondary_prepare (budget : nat) (allowed : rel -> bool) (p : list rstep) (cache : secondary_cache)
  : list secondary_step * secondary_cache :=
  match p with
  | [] => ([], cache)
  | st :: rest =>
      let (s0, cache0) := secondary_prepare_one budget allowed st cache in
      let (s, cache1) := secondary_ranged budget rest s0 cache0 in
      let (p', cache2) := secondary_prepare budget allowed rest cache1 in (s :: p', cache2)
  end.

Lemma secondary_prepare_ok : forall p budget allowed cache,
  secondary_steps_ok (fst (secondary_prepare budget allowed p cache)) p.
Proof.
  induction p as [|st p IH]; intros budget allowed cache; [constructor |].
  cbn [secondary_prepare]. pose proof (secondary_prepare_one_ok budget allowed st cache) as H.
  destruct (secondary_prepare_one budget allowed st cache) as [s0 c0]. cbn [fst] in H.
  assert (R : forall c1, secondary_steps_ok (fst (secondary_prepare budget allowed p c1)) p ->
            secondary_steps_ok (s0 :: fst (secondary_prepare budget allowed p c1)) (st :: p))
    by (intros c1 Hp; constructor; assumption).
  unfold secondary_ranged. destruct s0 as [x|r v os t|r v os t h o];
    try (specialize (R c0 (IH budget allowed c0)); destruct (secondary_prepare budget allowed p c0) as [p' c2]; exact R).
  destruct (range_hint os p) as [h|] eqn:Hh;
    [| specialize (R c0 (IH budget allowed c0)); destruct (secondary_prepare budget allowed p c0) as [p' c2]; exact R].
  destruct (secondary_order budget r t os h c0) as [[o|] c1] eqn:Eo;
    [| specialize (R c1 (IH budget allowed c1)); destruct (secondary_prepare budget allowed p c1) as [p' c2]; exact R].
  destruct (secondary_order_ok _ _ _ _ _ _ _ _ Eo) as [Hs [Hc [Hr [Ho Hl]]]].
  unfold range_hint in Hh. destruct p as [|next rp]; [discriminate |].
  destruct next as [| |e'|e'|e']; try discriminate.
  pose proof (IH budget allowed c1) as Hp. destruct (secondary_prepare budget allowed (RIf e' :: rp) c1) as [p' c2].
  cbn [fst] in *. apply sso_ranged; [| exact Hp].
  split; [exact H |]. split; [exact Hs |]. split; [exact Hc |]. split; [exact Hr |]. split; [exact Ho |].
  split; [exact Hl |]. exists e'. split; [reflexivity | exact Hh].
Qed.

Definition secondary_lookup (v : guard_value) (t : secondary_table) (sv : list value) : db :=
  match v with
  | GuardConst v => secondary_get (secondary_buckets t) v
  | GuardSlot n => match nth_error sv n with Some v => secondary_get (secondary_buckets t) v | None => [] end
  end.

Definition guard_key (v : guard_value) (sv : list value) : option value :=
  match v with GuardConst c => Some c | GuardSlot n => nth_error sv n end.

Lemma secondary_lookup_key : forall v t sv,
  secondary_lookup v t sv = match guard_key v sv with Some key => secondary_get (secondary_buckets t) key | None => [] end.
Proof. intros [c|n] t sv; reflexivity. Qed.

(** The rows of the bucket that can pass the bound, in the bucket's order;
    the whole bucket when it has no ordered list. *)
Definition ranged_lookup (v : guard_value) (t : secondary_table) (h : grid_half) (o : order_table)
    (sv : list value) : db :=
  match guard_key v sv with
  | Some key =>
      match VMap.find key (ot_map o) with
      | Some L => match grid_high h sv with Some hi => orows hi L | None => [] end
      | None => secondary_get (secondary_buckets t) key
      end
  | None => []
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
  | SRanged r v os t h o :: rest =>
      flat_map (fun f => if String.eqb (fst f) r then
        match exec_cols os sv (snd f) with Some sv' => secondary_exec rest sv' | None => [] end
        else []) (ranged_lookup v t h o sv)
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

Lemma indexed_exec_eq : forall r v os t st p rp, indexed_ok r v os t st ->
  (forall sv, secondary_exec p sv = rexec rp sv) ->
  forall sv, secondary_exec (SIndexed r v os t :: p) sv = rexec (st :: rp) sv.
Proof.
  intros r v os t st p rp [e [-> [G F]]] IH sv. cbn [secondary_exec rexec ecands kval].
  rewrite secondary_lookup_filter, <- G, F.
  rewrite secondary_filter_flat.
  + apply flat_map_ext. intros [rr vs]. cbn [fst snd]. destruct (String.eqb rr r); [| reflexivity].
    destruct (exec_cols os sv vs); [apply IH | reflexivity].
  + intros [rr vs] B. cbn [fst snd] in *. destruct (String.eqb rr r); [| reflexivity].
    destruct (exec_cols os sv vs) as [out|] eqn:E; [| reflexivity].
    pose proof (guard_of_necessary os [] sv vs out E) as P. cbn [List.length app] in P. congruence.
Qed.

Lemma flat_map_dead : forall {A B} (g : A -> list B) l, (forall x, g x = []) -> flat_map g l = [].
Proof. intros A B g l H. induction l as [|x l IH]; [reflexivity |]. cbn [flat_map]. rewrite H, IH. reflexivity. Qed.

(** The ordered list leaves out only rows the guard after the scan drops. *)
Lemma ranged_exec_eq : forall r v os t h o st next p rp, ranged_ok r v os t h o st next ->
  (forall sv, secondary_exec p sv = rexec (next :: rp) sv) ->
  forall sv, secondary_exec (SRanged r v os t h o :: p) sv = rexec (st :: next :: rp) sv.
Proof.
  intros r v os t h o st next p rp [Hi [Hs [Hc [Hr [Ho [Hl [e' [-> Gu]]]]]]]] IH sv.
  rewrite <- (indexed_exec_eq r v os t st p (RIf e' :: rp) Hi IH sv).
  cbn [secondary_exec]. unfold ranged_lookup. rewrite secondary_lookup_key.
  destruct (guard_key v sv) as [key|]; [| reflexivity].
  destruct (VMap.find key (ot_map o)) as [L|] eqn:Fo; [| reflexivity].
  pose proof (ot_ok o key L Fo) as V. rewrite Ho, Hl, Hc, Hr, <- (secondary_correct t key) in V.
  assert (Sb : StronglySorted flt (secondary_get (secondary_buckets t) key))
    by (rewrite (secondary_correct t key); apply sorted_filter, (secondary_sorted_ok t Hs)).
  assert (Dead : forall f : fact,
            match grid_high h sv with Some hi => okeep os (gh_slot h) hi f | None => false end = false ->
            (if String.eqb (fst f) r
             then match exec_cols os sv (snd f) with Some sv' => secondary_exec p sv' | None => [] end
             else []) = []).
  { intros f D. destruct (String.eqb (fst f) r); [| reflexivity].
    pose proof (upper_dead os e' h sv f (rexec rp) Gu D) as U.
    destruct (exec_cols os sv (snd f)) as [sv'|]; [| reflexivity]. rewrite IH. exact U. }
  destruct (grid_high h sv) as [hi|].
  - rewrite (orows_filter os (gh_slot h) _ L hi V Sb). apply secondary_filter_flat. intros f K. apply Dead, K.
  - cbn [flat_map]. symmetry. apply flat_map_dead. intros f. apply Dead. reflexivity.
Qed.

Theorem secondary_exec_eq : forall p rp, secondary_steps_ok p rp ->
  forall sv, secondary_exec p sv = rexec rp sv.
Proof.
  intros p rp H. induction H as [|s st p rp Hs Hp IH|r v os t h o st next p rp Hr Hp IH]; intros sv; [reflexivity | |].
  - destruct s as [st'|r v os t|r v os t h o]; [| apply indexed_exec_eq; assumption | contradiction].
    cbn [secondary_step_ok] in Hs. subst st'. destruct st as [r e k os|r e k os|e|e|e]; cbn [secondary_exec rexec].
    + apply flat_map_ext. intros [rr vs]. cbn [fst snd].
      destruct (String.eqb rr r); cbn; [| reflexivity]. destruct (exec_cols os sv vs) as [sv'|] eqn:E.
      * rewrite (scan_guard_necessary k os sv vs sv' E). apply IH.
      * destruct (guard_test _ _); reflexivity.
    + destruct (existsb _ _); [reflexivity | apply IH].
    + destruct (ceval sv e); [apply IH | reflexivity].
    + destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
    + destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
  - apply (ranged_exec_eq r v os t h o st next p rp Hr IH).
Qed.

Definition secondary_run (budget : nat) (allowed : rel -> bool) (rp : list rstep) (cache : secondary_cache)
  : list (list value) * secondary_cache :=
  if Nat.eqb budget 0 || grid_wanted rp then (grid_rexec rp [], cache) else
  let (p, cache') := secondary_prepare budget allowed rp cache in
  (if existsb (fun st => match st with SOrd _ => false | _ => true end) p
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
  intros fs limit n E. rewrite secondary_size_eq in E. revert limit n E.
  induction fs as [|f fs IH]; intros limit n E.
  - destruct limit; cbn [secondary_size_ref] in E; injection E as <-; cbn; lia.
  -
  destruct limit; [discriminate |]. cbn [secondary_size_ref option_map] in E.
  destruct (secondary_size_ref limit fs) as [k|] eqn:K; [| discriminate]. injection E as <-.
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
  intros budget cache [r c fs wait size [t|] oo ow on] H; cbn [secondary_advance se_table se_wait]; [exact H |].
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

Lemma secondary_order_bounded : forall budget r t os h cache, secondary_bounded budget cache ->
  secondary_bounded budget (snd (secondary_order budget r t os h cache)).
Proof.
  intros budget r t os h cache H. unfold secondary_order. destruct (secondary_sorted t); [| exact H].
  destruct (secondary_find r cache) as [e|] eqn:E; [| exact H].
  assert (A : secondary_accounted e).
  { unfold secondary_find in E. apply find_some in E as [I _]. eapply Forall_forall; [apply H | exact I]. }
  destruct (se_order e); [exact H |].
  destruct (se_oneed e <=? S (se_owait e)); cbn [snd]; apply secondary_store_bounded; try apply H; exact A.
Qed.

Lemma secondary_ranged_bounded : forall budget rest s cache, secondary_bounded budget cache ->
  secondary_bounded budget (snd (secondary_ranged budget rest s cache)).
Proof.
  intros budget rest s cache H. unfold secondary_ranged. destruct s as [x|r v os t|r v os t h o]; try exact H.
  destruct (range_hint os rest) as [h|]; [| exact H].
  pose proof (secondary_order_bounded budget r t os h cache H) as B.
  destruct (secondary_order budget r t os h cache) as [oo c]. exact B.
Qed.

Lemma secondary_prepare_bounded : forall rp budget allowed cache,
  secondary_bounded budget cache -> secondary_bounded budget (snd (secondary_prepare budget allowed rp cache)).
Proof.
  induction rp as [|st rp IH]; intros budget allowed cache H; [exact H |].
  cbn [secondary_prepare]. pose proof (secondary_prepare_one_bounded budget allowed st cache H) as B.
  destruct (secondary_prepare_one budget allowed st cache) as [s0 c0].
  pose proof (secondary_ranged_bounded budget rp s0 c0 B) as B1.
  destruct (secondary_ranged budget rp s0 c0) as [s c1].
  pose proof (IH budget allowed c1 B1) as R.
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
