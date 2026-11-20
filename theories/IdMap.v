(** * Relation maps keyed by relation ids

    The incremental tick looks relations up in its relation map ([rmap],
    keyed by [VStr r] under [Order.rk_cmp]) about a thousand times per
    Friendzi event, and comparing names is most of what those lookups cost.
    Here the same map is kept keyed by small numbers ([nat], machine
    integers once extracted, compared through [Nat.ltb]): an [imap], with a
    table [T] from relation names to their ids. Plans compiled once per
    program carry the ids of the relations they use, so most lookups compare
    numbers only; operations given a name look its id up in [T] (and give a
    relation never seen before a fresh id).

    Everything is stated through agreement with an ordinary relation map
    ([iag]): for every relation [r], its entry in the [imap], found through
    its id, is its entry in the [rmap]. The operations here keep agreement
    with their [rmap] counterparts ([iset_ag], [iadd_ag], [iclear_ag],
    [iindex_ag]) and read the same entries ([ifind_ag], [iget_ag]). *)

From Stdlib Require Import String List Bool Lia Setoid.
From Stdlib Require FMapAVL FMapFacts Orders.
From Stdlib Require Import SetoidList.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan IvmTick GridPlan NextOrder.
Import ListNotations.

(** ** Maps over [nat] *)

Module NatOTF <: Stdlib.Structures.OrderedType.OrderedType.
  Definition t := nat.
  Definition eq := @Logic.eq nat.
  Definition lt := Peano.lt.
  Lemma eq_refl : forall x, eq x x.
  Proof. intros x. reflexivity. Qed.
  Lemma eq_sym : forall x y, eq x y -> eq y x.
  Proof. unfold eq. intros. symmetry. auto. Qed.
  Lemma eq_trans : forall x y z, eq x y -> eq y z -> eq x z.
  Proof. unfold eq. intros. congruence. Qed.
  Lemma lt_trans : forall x y z, lt x y -> lt y z -> lt x z.
  Proof. unfold lt. intros. lia. Qed.
  Lemma lt_not_eq : forall x y, lt x y -> ~ eq x y.
  Proof. unfold lt, eq. intros. lia. Qed.
  (* Through [Nat.ltb]: extracted with [Int.succ], so typed [int]. *)
  Definition compare (x y : nat) : Stdlib.Structures.OrderedType.Compare lt eq x y.
  Proof.
    destruct (PeanoNat.Nat.ltb x y) eqn:E1.
    - apply Stdlib.Structures.OrderedType.LT. apply PeanoNat.Nat.ltb_lt, E1.
    - destruct (PeanoNat.Nat.ltb y x) eqn:E2.
      + apply Stdlib.Structures.OrderedType.GT. apply PeanoNat.Nat.ltb_lt, E2.
      + apply Stdlib.Structures.OrderedType.EQ. apply PeanoNat.Nat.ltb_ge in E1, E2. unfold eq. lia.
  Defined.
  Definition eq_dec (x y : nat) : {eq x y} + {~ eq x y} := PeanoNat.Nat.eq_dec x y.
End NatOTF.

Module NMap := FMapAVL.Make NatOTF.
Module NMapF := FMapFacts.WFacts NMap.

Definition imap : Type := NMap.t rentry.

(** The id table: relation names to ids, and the next fresh id. *)
Record itab : Type := mk_itab {
  it_ids : RMap.t nat;
  it_next : nat
}.

Definition tid (T : itab) (r : rel) : option nat := RMap.find (VStr r) (it_ids T).

(** The table is injective, and every id it gives is below [it_next]. *)
Definition tab_ok (T : itab) : Prop :=
  (forall r r' i, tid T r = Some i -> tid T r' = Some i -> r = r') /\
  (forall r i, tid T r = Some i -> i < it_next T).

(** Agreement of an [imap] (through table [T]) with a relation map. *)
Definition iag (T : itab) (M : imap) (m : rmap) : Prop :=
  (forall r i, tid T r = Some i -> NMap.find i M = RMap.find (VStr r) m) /\
  (forall r, tid T r = None -> RMap.find (VStr r) m = None).

(** A table extends another: every id it had, it keeps. *)
Definition tab_ext (T0 T : itab) : Prop := forall r i, tid T0 r = Some i -> tid T r = Some i.

Lemma tab_ext_refl : forall T, tab_ext T T.
Proof. intros T r i H. exact H. Qed.

Lemma tab_ext_trans : forall T1 T2 T3, tab_ext T1 T2 -> tab_ext T2 T3 -> tab_ext T1 T3.
Proof. intros T1 T2 T3 H1 H2 r i H. apply H2, H1, H. Qed.

(** ** Reading *)

Definition ifind (T : itab) (M : imap) (r : rel) : option rentry :=
  match tid T r with Some i => NMap.find i M | None => None end.

Definition ientry_facts (o : option rentry) : list fact := match o with Some e => fst e | None => [] end.

(** A relation's facts, by id. *)
Definition iget (M : imap) (i : nat) : list fact := ientry_facts (NMap.find i M).

Lemma ifind_ag : forall T M m r, iag T M m -> ifind T M r = RMap.find (VStr r) m.
Proof.
  intros T M m r [H1 H2]. unfold ifind. destruct (tid T r) as [i|] eqn:E; [apply H1, E | symmetry; apply H2, E].
Qed.

Lemma iget_ag : forall T M m r i, iag T M m -> tid T r = Some i -> iget M i = rm_get m (VStr r).
Proof. intros T M m r i [H1 _] E. unfold iget, rm_get. rewrite (H1 r i E). reflexivity. Qed.

(** ** Writing an entry *)

(** The id of [r], given a fresh one if it has none. *)
Definition tget (T : itab) (r : rel) : itab * nat :=
  match tid T r with
  | Some i => (T, i)
  | None => (mk_itab (RMap.add (VStr r) (it_next T) (it_ids T)) (S (it_next T)), it_next T)
  end.

Lemma tid_add : forall T r r' n, tid (mk_itab (RMap.add (VStr r) n (it_ids T)) (S (it_next T))) r' =
  if String.eqb r r' then Some n else tid T r'.
Proof.
  intros T r r' n. unfold tid. cbn [it_ids]. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec (VStr r) (VStr r')) as [E|E]; destruct (String.eqb r r') eqn:Er; try reflexivity.
  - unfold RMap.E.eq, RelKeyOTF.eq in E. injection E as E. subst. rewrite String.eqb_refl in Er. discriminate.
  - apply String.eqb_eq in Er. subst. exfalso. apply E. reflexivity.
Qed.

Lemma tget_spec : forall T r, tab_ok T ->
  tab_ok (fst (tget T r)) /\ tab_ext T (fst (tget T r)) /\ tid (fst (tget T r)) r = Some (snd (tget T r)) /\
  (forall r', r' <> r -> tid (fst (tget T r)) r' = tid T r').
Proof.
  intros T r [Hi Hb]. unfold tget. destruct (tid T r) as [i|] eqn:E; cbn [fst snd].
  - split; [split; assumption |]. split; [apply tab_ext_refl |]. split; [exact E |]. reflexivity.
  - split; [split |]; [| | split; [| split]].
    + intros a b j Ha Hb'. rewrite tid_add in Ha, Hb'.
      destruct (String.eqb r a) eqn:Ea; destruct (String.eqb r b) eqn:Eb.
      * apply String.eqb_eq in Ea, Eb. congruence.
      * injection Ha as <-. apply Hb in Hb'. lia.
      * injection Hb' as <-. apply Hb in Ha. lia.
      * apply (Hi a b j Ha Hb').
    + intros a j Ha. cbn [it_next]. rewrite tid_add in Ha. destruct (String.eqb r a).
      * injection Ha as <-. lia.
      * apply Hb in Ha. lia.
    + intros a j Ha. rewrite tid_add. destruct (String.eqb r a) eqn:Ea; [| exact Ha].
      apply String.eqb_eq in Ea. subst. congruence.
    + rewrite tid_add, String.eqb_refl. reflexivity.
    + intros r' Hne. rewrite tid_add. destruct (String.eqb r r') eqn:Er; [| reflexivity].
      apply String.eqb_eq in Er. congruence.
Qed.

(** Sets relation [r]'s entry. *)
Definition iset (T : itab) (M : imap) (r : rel) (e : rentry) : itab * imap :=
  let (T', i) := tget T r in (T', NMap.add i e M).

Lemma iset_ag : forall T M m r e, tab_ok T -> iag T M m ->
  tab_ok (fst (iset T M r e)) /\ tab_ext T (fst (iset T M r e)) /\
  iag (fst (iset T M r e)) (snd (iset T M r e)) (RMap.add (VStr r) e m).
Proof.
  intros T M m r e Ht [H1 H2]. unfold iset.
  destruct (tget_spec T r Ht) as [Ht' [Hx [Hr Ho]]].
  destruct (tget T r) as [T' i] eqn:Eg. cbn [fst snd] in *.
  split; [exact Ht' |]. split; [exact Hx |]. split.
  - intros r' j Hj. rewrite NMapF.add_o, RMapF.add_o.
    destruct (string_dec r r') as [<- | Hne].
    + rewrite Hr in Hj. injection Hj as <-.
      destruct (NMap.E.eq_dec i i) as [_|C]; [| exfalso; apply C; reflexivity].
      destruct (RMap.E.eq_dec (VStr r) (VStr r)) as [_|C]; [reflexivity | exfalso; apply C; reflexivity].
    + destruct (RMap.E.eq_dec (VStr r) (VStr r')) as [C|_].
      { unfold RMap.E.eq, RelKeyOTF.eq in C. injection C as C. contradiction. }
      destruct (NMap.E.eq_dec i j) as [C|_].
      { unfold NMap.E.eq, NatOTF.eq in C. subst j. exfalso. apply Hne.
        destruct Ht' as [Hinj _]. apply (Hinj r r' i Hr Hj). }
      rewrite (Ho r' (fun C => Hne (eq_sym C))) in Hj. apply H1, Hj.
  - intros r' Hj. rewrite RMapF.add_o.
    destruct (RMap.E.eq_dec (VStr r) (VStr r')) as [C|_].
    { unfold RMap.E.eq, RelKeyOTF.eq in C. injection C as <-. congruence. }
    destruct (string_dec r r') as [<- | Hne]; [congruence |].
    rewrite (Ho r' (fun C => Hne (eq_sym C))) in Hj. apply H2, Hj.
Qed.

(** Sets the entry of a relation whose id is known. *)
Definition iset_id (M : imap) (i : nat) (e : rentry) : imap := NMap.add i e M.

Lemma iset_id_ag : forall T M m r i e, tab_ok T -> iag T M m -> tid T r = Some i ->
  iag T (iset_id M i e) (RMap.add (VStr r) e m).
Proof.
  intros T M m r i e Ht HA Hi.
  assert (E : iset T M r e = (T, iset_id M i e)) by (unfold iset, tget; rewrite Hi; reflexivity).
  destruct (iset_ag T M m r e Ht HA) as [_ [_ A]]. rewrite E in A. exact A.
Qed.

(** ** Adding facts: [rm_add] *)

Definition imerge (st : itab * imap) (kr : value * list fact) : itab * imap :=
  let (T, M) := st in
  match fst kr with
  | VStr r => iset T M r (Rows (fst (merge (snd kr) (ientry_facts (ifind T M r)))), None)
  | _ => st
  end.

Definition iadd (fs : db) (st : itab * imap) : itab * imap := fold_left imerge (key_runs rel_key (norm fs)) st.

Lemma rm_merge_other : forall m k l r, (forall s, k <> VStr s) -> RMap.find (VStr r) (rm_merge m (k, l)) = RMap.find (VStr r) m.
Proof.
  intros m k l r Hk. unfold rm_merge. cbn [fst snd]. rewrite RMapF.add_o.
  destruct (RMap.E.eq_dec k (VStr r)) as [C|_]; [| reflexivity].
  unfold RMap.E.eq, RelKeyOTF.eq in C. exfalso. apply (Hk r C).
Qed.

Lemma imerge_ag : forall T M m kr, tab_ok T -> iag T M m ->
  tab_ok (fst (imerge (T, M) kr)) /\ tab_ext T (fst (imerge (T, M) kr)) /\
  iag (fst (imerge (T, M) kr)) (snd (imerge (T, M) kr)) (rm_merge m kr).
Proof.
  intros T M m [k l] Ht HA. unfold imerge. cbn [fst snd].
  destruct k; try (split; [exact Ht |]; split; [apply tab_ext_refl |];
                   destruct HA as [H1 H2]; split;
                   [ intros r i Hi; rewrite rm_merge_other by discriminate; apply H1, Hi
                   | intros r Hr; rewrite rm_merge_other by discriminate; apply H2, Hr ]).
  unfold rm_merge. cbn [fst snd].
  replace (rm_get m (VStr s)) with (ientry_facts (ifind T M s)) by (unfold rm_get; rewrite (ifind_ag T M m s HA); reflexivity).
  apply iset_ag; assumption.
Qed.

Lemma iadd_ag : forall fs T M m, tab_ok T -> iag T M m ->
  tab_ok (fst (iadd fs (T, M))) /\ tab_ext T (fst (iadd fs (T, M))) /\
  iag (fst (iadd fs (T, M))) (snd (iadd fs (T, M))) (rm_add fs m).
Proof.
  intros fs. unfold iadd, rm_add. generalize (key_runs rel_key (norm fs)) as l.
  induction l as [|kr l IH]; intros T M m Ht HA.
  - split; [exact Ht |]. split; [apply tab_ext_refl | exact HA].
  - cbn [fold_left]. destruct (imerge_ag T M m kr Ht HA) as [Ht1 [Hx1 HA1]].
    destruct (imerge (T, M) kr) as [T1 M1] eqn:E. cbn [fst snd] in *.
    destruct (IH T1 M1 (rm_merge m kr) Ht1 HA1) as [Ht2 [Hx2 HA2]].
    split; [exact Ht2 |]. split; [exact (tab_ext_trans _ _ _ Hx1 Hx2) | exact HA2].
Qed.

Lemma iadd_ag2 : forall fs T M m, tab_ok T -> iag T M m ->
  let (T', M') := iadd fs (T, M) in tab_ok T' /\ tab_ext T T' /\ iag T' M' (rm_add fs m).
Proof.
  intros fs T M m Ht HA. destruct (iadd_ag fs T M m Ht HA) as [A [B C]].
  destruct (iadd fs (T, M)) as [T' M']. auto.
Qed.

(** ** Clearing relations, by id: [rm_clear] *)

Definition iclear (is : list nat) (M : imap) : imap := fold_left (fun M i => iset_id M i (Rows [], None)) is M.

Lemma iclear_ag : forall T M m rs is, tab_ok T -> iag T M m ->
  Forall2 (fun r i => tid T r = Some i) rs is -> iag T (iclear is M) (rm_clear rs m).
Proof.
  intros T M m rs is Ht HA H. revert M m HA. induction H as [|r i rs is Hi H IH]; intros M m HA; [exact HA |].
  cbn [fold_left]. unfold rm_clear. cbn [fold_left]. apply IH. unfold rm_set. apply (iset_id_ag T M m r i); assumption.
Qed.

(** ** First-key indexes, by id: [rm_index] *)

Definition iindex1 (M : imap) (i : nat) : imap :=
  match NMap.find i M with
  | Some (fs, None) => NMap.add i (fs, Some (build_kindex first_key fs)) M
  | _ => M
  end.

Definition iindex (is : list nat) (M : imap) : imap := fold_left iindex1 is M.

Lemma iindex1_ag : forall T M m r i, tab_ok T -> iag T M m -> tid T r = Some i -> iag T (iindex1 M i) (rm_index1 m r).
Proof.
  intros T M m r i Ht HA Hi. unfold iindex1, rm_index1.
  pose proof HA as [H1 _]. rewrite (H1 r i Hi).
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|]; [exact HA | | exact HA].
  apply (iset_id_ag T M m r i); assumption.
Qed.

Lemma iindex_ag : forall T M m rs is, tab_ok T -> iag T M m ->
  Forall2 (fun r i => tid T r = Some i) rs is -> iag T (iindex is M) (rm_index rs m).
Proof.
  intros T M m rs is Ht HA H. revert M m HA. induction H as [|r i rs is Hi H IH]; intros M m HA; [exact HA |].
  cbn [fold_left]. unfold rm_index. cbn [fold_left]. apply IH. apply (iindex1_ag T M m r i); assumption.
Qed.

(** Column indexes, by id: [rm_index_cols] *)

Definition iindex_cols1 (M : imap) (ic : nat * list nat) : imap :=
  let (i, cs) := ic in
  match NMap.find i M with
  | Some (fs, None) => NMap.add i (fs, Some (cols_entry cs fs (build_kindex first_key fs))) M
  | Some (_, Some _) => M
  | None => M
  end.

Definition iindex_cols (ics : list (nat * list nat)) (M : imap) : imap := fold_left iindex_cols1 ics M.

Lemma iindex_cols1_ag : forall T M m r i cs, tab_ok T -> iag T M m -> tid T r = Some i ->
  iag T (iindex_cols1 M (i, cs)) (rm_index_cols1 m (r, cs)).
Proof.
  intros T M m r i cs Ht HA Hi. unfold iindex_cols1, rm_index_cols1.
  pose proof HA as [H1 _]. rewrite (H1 r i Hi).
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; [| | exact HA].
  - exact HA.
  - apply (iset_id_ag T M m r i); assumption.
Qed.

Lemma iindex_cols_ag : forall T M m rcs ics, tab_ok T -> iag T M m ->
  Forall2 (fun rc ic => tid T (fst rc) = Some (fst ic) /\ snd ic = snd rc) rcs ics ->
  iag T (iindex_cols ics M) (rm_index_cols rcs m).
Proof.
  intros T M m rcs ics Ht HA H. revert M m HA. induction H as [|[r cs] [i cs'] rcs ics [Hi Hc] H IH]; intros M m HA; [exact HA |].
  cbn [fst snd] in *. subst cs'. cbn [iindex_cols rm_index_cols fold_left]. apply IH.
  apply (iindex_cols1_ag T M m r i cs); assumption.
Qed.

Definition ibnd_pre (T : itab) (M : imap) : Prop := forall i e, NMap.find i M = Some e -> i < it_next T.

Lemma iindex_cols_bnd : forall T M ics, tab_ok T -> ibnd_pre T M -> ibnd_pre T (iindex_cols ics M).
Proof.
  intros T M ics Ht. revert M. induction ics as [|[i cs] ics IH]; intros M Hb; [exact Hb |].
  cbn [iindex_cols fold_left]. apply IH. unfold iindex_cols1.
  destruct (NMap.find i M) as [[fs [ix|]]|] eqn:E; [exact Hb | | exact Hb].
  intros j e' Hj. rewrite NMapF.add_o in Hj. destruct (NMap.E.eq_dec i j) as [Q|Q].
  - unfold NMap.E.eq, NatOTF.eq in Q. subst. exact (Hb j _ E).
  - exact (Hb j e' Hj).
Qed.

(** Ids of a stratum's column indexes. *)
Definition tcix (T : itab) (rcs : list (rel * list nat)) : option (list (nat * list nat)) :=
  fold_right (fun rc acc => match tid T (fst rc), acc with Some i, Some l => Some ((i, snd rc) :: l) | _, _ => None end)
    (Some []) rcs.

Lemma tcix_ext : forall T0 T rcs ics, tab_ext T0 T -> tcix T0 rcs = Some ics ->
  Forall2 (fun rc ic => tid T (fst rc) = Some (fst ic) /\ snd ic = snd rc) rcs ics.
Proof.
  intros T0 T rcs. induction rcs as [|rc rcs IH]; intros ics Hx H.
  - cbn in H. injection H as <-. constructor.
  - change (match tid T0 (fst rc), tcix T0 rcs with Some i, Some l => Some ((i, snd rc) :: l) | _, _ => None end = Some ics) in H.
    destruct (tid T0 (fst rc)) as [i|] eqn:Ei; [| discriminate].
    destruct (tcix T0 rcs) as [l|] eqn:El; [| discriminate]. injection H as <-.
    constructor; [split; [apply Hx, Ei | reflexivity] | apply IH; [exact Hx | reflexivity]].
Qed.

(** Ids of a list of relations, from a table that has them all. *)
Definition tids (T : itab) (rs : list rel) : option (list nat) :=
  fold_right (fun r acc => match tid T r, acc with Some i, Some l => Some (i :: l) | _, _ => None end) (Some []) rs.

Lemma tids_spec : forall T rs is, tids T rs = Some is -> Forall2 (fun r i => tid T r = Some i) rs is.
Proof.
  intros T rs. induction rs as [|r rs IH]; intros is H; cbn [tids fold_right] in H.
  - injection H as <-. constructor.
  - fold (tids T rs) in H. destruct (tid T r) as [i|] eqn:E; [| discriminate].
    destruct (tids T rs) as [l|]; [| discriminate]. injection H as <-. constructor; [exact E | apply IH; reflexivity].
Qed.

Lemma tids_ext : forall T0 T rs is, tab_ext T0 T -> tids T0 rs = Some is -> Forall2 (fun r i => tid T r = Some i) rs is.
Proof.
  intros T0 T rs is Hx H. apply tids_spec in H. induction H; constructor; [apply Hx; assumption | assumption].
Qed.

(** ** Plans on ids

    A compiled rule ([Plan.prule]) whose atoms carry their relations' ids
    (from the table of the program, [T0]; [None] for a relation it does not
    have, looked up by name instead). *)

Definition ilook (T : itab) (M : imap) (r : rel) (oi : option nat) : option rentry :=
  match oi with Some i => NMap.find i M | None => ifind T M r end.

Lemma ilook_ag : forall T0 T M m r, tab_ext T0 T -> iag T M m -> ilook T M r (tid T0 r) = RMap.find (VStr r) m.
Proof.
  intros T0 T M m r Hx HA. unfold ilook. destruct (tid T0 r) as [i|] eqn:E.
  - apply HA, Hx, E.
  - apply ifind_ag, HA.
Qed.

Inductive istep : Type :=
| IScan (r : rel) (oi : option nat) (k : kref) (os : list colop)
| INot (r : rel) (oi : option nat) (k : kref) (os : list colop)
| ILet (e : cexpr)
| IIf (e : cexpr)
| IIn (e : cexpr).

Definition istep_of (T0 : itab) (st : pstep) : istep :=
  match st with
  | PScan r k os => IScan r (tid T0 r) k os
  | PNot r k os => INot r (tid T0 r) k os
  | PLet e => ILet e
  | PIf e => IIf e
  | PIn e => IIn e
  end.

Record iprule : Type := mk_iprule {
  ipr_pr : prule;
  ipr_steps : list istep;
  ipr_copy : option nat            (* the copied relation's id *)
}.

Definition iprule_of (T0 : itab) (pr : prule) : iprule :=
  mk_iprule pr (map (istep_of T0) (pr_plan pr))
    (match pr_copy pr with Some (x, _) => tid T0 x | None => None end).

Definition iresolve (T : itab) (M : imap) (p : list istep) : list rstep :=
  map (fun st => match st with
                 | IScan r oi k os => RScan r (ilook T M r oi) k os
                 | INot r oi k os => RNot r (ilook T M r oi) k os
                 | ILet e => RLet e
                 | IIf e => RIf e
                 | IIn e => RIn e
                 end) p.

(** Resolved range joins use uniform grids, built once per rule evaluation
    and reused across outer rows. [grid_rexec_eq] preserves list order and
    duplicates, so all the agreement theorems below remain exact equalities.
    The sandbox's cost-bounded path on names still uses [Plan.rexec]. *)
Definition plan_out_i (T : itab) (M : imap) (ipr : iprule) : db :=
  match pr_copy (ipr_pr ipr) with
  | Some (x, n) => filter (fun f => PeanoNat.Nat.eqb (length (snd f)) n) (ientry_facts (ilook T M x (ipr_copy ipr)))
  | None =>
      let rp := iresolve T M (ipr_steps ipr) in
      if rp_empty rp then [] else heads_out (ipr_pr ipr) (grid_rexec rp [])
  end.

Lemma plan_out_i_ag : forall T0 T M m pr, tab_ext T0 T -> iag T M m ->
  plan_out_i T M (iprule_of T0 pr) = plan_out m pr.
Proof.
  intros T0 T M m pr Hx HA. unfold plan_out_i, plan_out, iprule_of. cbn [ipr_pr ipr_steps ipr_copy].
  destruct (pr_copy pr) as [[x n]|] eqn:Ec.
  - f_equal. unfold rm_get. rewrite (ilook_ag T0 T M m x Hx HA). reflexivity.
  - rewrite grid_rexec_eq.
    replace (iresolve T M (map (istep_of T0) (pr_plan pr))) with (resolve_plan m (pr_plan pr)); [reflexivity |].
    unfold iresolve, resolve_plan. rewrite map_map. apply map_ext.
    intros [r k os | r k os | e | e | e]; cbn [istep_of]; rewrite ?(ilook_ag T0 T M m r Hx HA); reflexivity.
Qed.

(** ** Strata on ids *)

(** A compiled stratum with the ids of its relations: heads, first-key
    indexed relations, all relations (for recursive strata), and for each
    head the positions of the strata that read it ([readers_of]). A
    stratum's [sp_heads] has a head per rule ([heads]: a page's [node]
    once for each of its hundreds of rules); [is_hrd] has each head once
    ([uniq]), so that a re-evaluated stratum compares a head's old and new
    facts once, not once per rule ([irun]). A nonrecursive stratum's rules
    run with their bodies reordered ([sp_prs]). *)
Record isplan : Type := mk_isplan {
  is_sp : splan;
  is_prs : list prule;             (* the rules as they run ([sp_prs]) *)
  is_iprs : list iprule;
  is_heads : list nat;
  is_ix : list nat;
  is_all : list nat;
  is_hrd : list (nat * list nat);
  is_cix : list (nat * list nat)
}.

(** The relations a nonrecursive stratum's rules find indexed by first key:
    those it indexes ([sp_ix], and with their columns [sp_cix]), and those
    the next rules define ([nh]: the next step indexes them, and a tick on
    ids keeps their indexes, [SparseIndex.repair_maps]). *)
Definition sp_ixr (nh : list rel) (sp : splan) : list rel := sp_ix sp ++ map fst (sp_cix sp) ++ nh.

(** A stratum's compiled rules as they run on ids: a nonrecursive stratum's
    each with its body in [NextOrder.sord_rule]'s order for the declarations
    [D] (the same facts, as a set: [istratum_ag]); a recursive stratum's as
    compiled. *)
Definition sp_prs (D : list reldecl) (nh : list rel) (sp : splan) (prs : list prule) : list prule :=
  if sp_own sp then prs else map (fun r => compile_rule (sord_rule D nh (sp_ixr nh sp) r)) (sp_rules sp).

(** The rule a stratum's compiled rule comes from, as it runs on ids. *)
Definition sp_ord (D : list reldecl) (nh : list rel) (sp : splan) (r : rule) : rule :=
  if sp_own sp then r else sord_rule D nh (sp_ixr nh sp) r.

Lemma sp_prs_ord : forall D nh sp,
  sp_prs D nh sp (map compile_rule (sp_rules sp)) = map (fun r => compile_rule (sp_ord D nh sp r)) (sp_rules sp).
Proof. intros D nh sp. unfold sp_prs, sp_ord. destruct (sp_own sp); [apply map_ext; intros; reflexivity | reflexivity]. Qed.

Lemma sp_ord_parts : forall D nh sp r,
  head (sp_ord D nh sp r) = head r /\
  (forall x, In x (body_rels (body (sp_ord D nh sp r))) <-> In x (body_rels (body r))) /\
  (forall d f, In f (apply_rule d (sp_ord D nh sp r)) <-> In f (apply_rule d r)).
Proof.
  intros D nh sp r. unfold sp_ord. destruct (sp_own sp); [| apply sord_rule_parts].
  split; [reflexivity |]. split; intros; reflexivity.
Qed.

Lemma sp_ord_flat_iff : forall D nh sp r m f, rm_wf m -> keyed m ->
  In f (flat_out m (sp_ord D nh sp r)) <-> In f (flat_out m r).
Proof. intros D nh sp r m f W K. unfold sp_ord. destruct (sp_own sp); [reflexivity | apply sord_rule_iff; assumption]. Qed.

Definition isplan_of (D : list reldecl) (nh : list rel) (T0 : itab) (rd : rdmap) (spr : splan * list prule) : option isplan :=
  let (sp, prs) := spr in
  match tids T0 (sp_heads sp), tids T0 (sp_ix sp), tids T0 (sp_all sp), tcix T0 (sp_cix sp) with
  | Some hs, Some ix, Some al, Some cix =>
      Some (mk_isplan sp (sp_prs D nh sp prs) (map (iprule_of T0) (sp_prs D nh sp prs)) hs ix al
              (map (fun h => (match tid T0 h with Some i => i | None => 0 end, rd_get rd h)) (uniq (sp_heads sp))) cix)
  | _, _, _, _ => None
  end.

(** [stratum_mp] on ids (for the stratum's heads already cleared). *)
Definition istratum (fuel : nat) (isp : isplan) (T : itab) (M : imap) : option (itab * imap) :=
  let sp := is_sp isp in
  if sp_own sp then
    match saturate_x fuel (sp_rules sp) (norm (flat_map (iget M) (is_all isp))) with
    | Some ds => Some (iadd (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) ds) (T, M))
    | None => None
    end
  else
    match fuel with
    | O => None
    | S _ =>
        let M1 := iindex_cols (is_cix isp) (iindex (is_ix isp) M) in
        Some (iadd (flat_map (plan_out_i T M1) (is_iprs isp)) (T, M1))
    end.

Lemma isplan_of_spec : forall D nh T0 rd sp prs isp, isplan_of D nh T0 rd (sp, prs) = Some isp ->
  is_sp isp = sp /\ is_prs isp = sp_prs D nh sp prs /\ is_iprs isp = map (iprule_of T0) (sp_prs D nh sp prs) /\
  tids T0 (sp_heads sp) = Some (is_heads isp) /\ tids T0 (sp_ix sp) = Some (is_ix isp) /\
  tids T0 (sp_all sp) = Some (is_all isp) /\
  is_hrd isp = map (fun h => (match tid T0 h with Some i => i | None => 0 end, rd_get rd h)) (uniq (sp_heads sp)) /\
  tcix T0 (sp_cix sp) = Some (is_cix isp).
Proof.
  intros D nh T0 rd sp prs isp H. unfold isplan_of in H.
  destruct (tids T0 (sp_heads sp)) as [hs|] eqn:E1; [| discriminate].
  destruct (tids T0 (sp_ix sp)) as [ix|] eqn:E2; [| discriminate].
  destruct (tids T0 (sp_all sp)) as [al|] eqn:E3; [| discriminate].
  destruct (tcix T0 (sp_cix sp)) as [cx|] eqn:E4; [| discriminate].
  injection H as <-. cbn. auto 10.
Qed.

Lemma flat_map_iget : forall T0 T M m rs is, tab_ext T0 T -> iag T M m -> tids T0 rs = Some is ->
  flat_map (iget M) is = flat_map (rfacts m) rs.
Proof.
  intros T0 T M m rs is Hx HA H. apply (tids_ext T0 T) in H; [| exact Hx].
  induction H as [|r i rs is Hi H IH]; [reflexivity |]. cbn [flat_map]. rewrite IH. unfold rfacts.
  rewrite (iget_ag T M m r i HA Hi). reflexivity.
Qed.

Lemma flat_map_iprs : forall T0 T M m prs, tab_ext T0 T -> iag T M m ->
  flat_map (plan_out_i T M) (map (iprule_of T0) prs) = flat_map (plan_out m) prs.
Proof.
  intros T0 T M m prs Hx HA. rewrite flat_map_map. apply flat_map_ext. intros pr. apply (plan_out_i_ag T0); assumption.
Qed.

(** Adding facts depends only on the set added. *)
Lemma iadd_norm : forall fs fs' st, norm fs = norm fs' -> iadd fs st = iadd fs' st.
Proof. intros fs fs' st H. unfold iadd. rewrite H. reflexivity. Qed.

Lemma stratum_mp_wk : forall fuel sp prs m m1, rm_wf m -> keyed m ->
  stratum_mp fuel sp prs m = Some m1 -> rm_wf m1 /\ keyed m1.
Proof.
  intros fuel sp prs m m1 W K H. unfold stratum_mp in H. destruct (sp_own sp).
  - destruct (saturate_x _ _ _); [| discriminate]. injection H as <-.
    split; [apply rm_wf_add, W | apply keyed_add; assumption].
  - destruct fuel; [discriminate |]. injection H as <-.
    assert (W1 : rm_wf (sp_index sp m)) by (apply rm_wf_sp_index, W).
    split; [apply rm_wf_add, W1 | apply keyed_add; [exact W1 | apply keyed_sp_index, K]].
Qed.

(** A stratum on ids computes the stratum's map (its nonrecursive rules
    reordered: the same facts, added as a set), for compiled rules on a
    well-formed keyed map. *)
Lemma istratum_ag : forall fuel D nh T0 rd sp prs isp T M m, isplan_of D nh T0 rd (sp, prs) = Some isp ->
  prs = map compile_rule (sp_rules sp) -> rm_wf m -> keyed m ->
  tab_ok T -> tab_ext T0 T -> iag T M m ->
  match istratum fuel isp T M, stratum_mp fuel sp prs m with
  | Some (T', M'), Some m' => tab_ok T' /\ tab_ext T T' /\ iag T' M' m'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fuel D nh T0 rd sp prs isp T M m Hi Hprs W K Ht Hx HA.
  destruct (isplan_of_spec D nh T0 rd sp prs isp Hi) as [Esp [Eprs [Eip [Eh [Eix [Eall [Ehrd Ecix]]]]]]].
  unfold istratum, stratum_mp. rewrite Esp.
  destruct (sp_own sp) eqn:Eown.
  - rewrite (flat_map_iget T0 T M m (sp_all sp) (is_all isp) Hx HA Eall).
    destruct (saturate_x fuel (sp_rules sp) _); [| exact I]. apply iadd_ag2; assumption.
  - destruct fuel; [exact I |].
    assert (HA0 : iag T (iindex (is_ix isp) M) (rm_index (sp_ix sp) m))
      by (apply (iindex_ag T M m (sp_ix sp)); [exact Ht | exact HA | exact (tids_ext T0 T _ _ Hx Eix)]).
    assert (HA1 : iag T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) (sp_index sp m))
      by (unfold sp_index; apply (iindex_cols_ag T _ _ (sp_cix sp)); [exact Ht | exact HA0 | exact (tcix_ext T0 T _ _ Hx Ecix)]).
    assert (Hsp : sp_prs D nh sp prs = map (fun r => compile_rule (sord_rule D nh (sp_ixr nh sp) r)) (sp_rules sp))
      by (unfold sp_prs; rewrite Eown; reflexivity).
    rewrite Eip, Hsp.
    assert (Hn : norm (flat_map (plan_out_i T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)))
                        (map (iprule_of T0) (map (fun r => compile_rule (sord_rule D nh (sp_ixr nh sp) r)) (sp_rules sp)))) =
                 norm (flat_map (plan_out (sp_index sp m)) prs)).
    { rewrite (flat_map_iprs T0 T _ (sp_index sp m) _ Hx HA1), Hprs.
      apply sord_out_norm; [apply rm_wf_sp_index, W | apply keyed_sp_index, K]. }
    rewrite (iadd_norm _ _ _ Hn). apply iadd_ag2; assumption.
Qed.

(** The strata of a tick on ids: [IvmTick.run_strata_ivm_r] when strata
    are re-evaluated, not maintained ([ivm_enabled] off). Dirty strata by
    position as there; a changed head adds the positions of its readers,
    looked up once when the plan was compiled. *)
Definition ds_addl (l : list nat) (ds : NatSet.t) : NatSet.t := fold_left (fun ds j => NatSet.add j ds) l ds.

Fixpoint irun (fuel : nat) (i : nat) (isps : list isplan) (DS : NatSet.t) (T : itab) (M : imap) : option (itab * imap) :=
  match isps with
  | [] => Some (T, M)
  | isp :: isps' =>
      if NatSet.mem i DS then
        match istratum fuel isp T (iclear (is_heads isp) M) with
        | Some (T1, M1) =>
            let chh := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp) in
            irun fuel (S i) isps' (fold_left (fun ds hr => ds_addl (snd hr) ds) chh DS) T1 M1
        | None => None
        end
      else irun fuel (S i) isps' DS T M
  end.

Lemma stratum_ivm_off : forall fuel sp prs P D m dlf, ivm_enabled = false ->
  stratum_ivm fuel sp prs P D m dlf = stratum_mp fuel sp prs (rm_clear (sp_heads sp) m).
Proof. intros fuel sp prs P D m dlf H. unfold stratum_ivm. rewrite H. reflexivity. Qed.

Lemma ds_chh : forall T0 T T1 M M1 m m1 rd hs DS, tab_ext T0 T -> tab_ext T T1 -> iag T M m -> iag T1 M1 m1 ->
  (forall h, In h hs -> exists i, tid T0 h = Some i) ->
  fold_left (fun ds hr => ds_addl (snd hr) ds)
    (filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr))))
            (map (fun h => (match tid T0 h with Some i => i | None => 0 end, rd_get rd h)) hs)) DS =
  ds_add rd (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) hs) DS.
Proof.
  intros T0 T T1 M M1 m m1 rd hs. induction hs as [|h hs IH]; intros DS Hx Hx1 HA HA1 Hh; [reflexivity |].
  cbn [map filter]. destruct (Hh h (or_introl eq_refl)) as [i Ei]. rewrite Ei. cbn [fst snd].
  assert (E1 : iget M i = rfacts m h) by (unfold rfacts; apply (iget_ag T M m h i HA), Hx, Ei).
  assert (E2 : iget M1 i = rfacts m1 h) by (unfold rfacts; apply (iget_ag T1 M1 m1 h i HA1), Hx1, Hx, Ei).
  rewrite E1, E2.
  assert (Hh' : forall h', In h' hs -> exists i, tid T0 h' = Some i) by (intros h' H; apply Hh; right; exact H).
  destruct (negb (facts_eqb (rfacts m h) (rfacts m1 h))); cbn [fold_left]; [| apply IH; assumption].
  unfold ds_add. cbn [fold_left].
  apply IH; assumption.
Qed.

(** A head listed once or many times makes the same strata dirty: dirty
    sets are compared by their elements ([NatSet.Equal]), and [irun] only
    asks [NatSet.mem]. *)
Lemma uniq_iff : forall l x, In x (uniq l) <-> In x l.
Proof.
  induction l as [|y l IH]; intros x; cbn [uniq]; [tauto |].
  destruct (mem y l) eqn:E.
  - rewrite IH. split; [intros H; right; exact H |].
    intros [<- | H]; [| exact H].
    unfold mem in E. apply existsb_exists in E as [z [Hz Ez]]. apply String.eqb_eq in Ez. subst z. exact Hz.
  - cbn [In]. rewrite IH. tauto.
Qed.

Lemma ds_addl_in : forall l ds j, NatSet.In j (ds_addl l ds) <-> NatSet.In j ds \/ In j l.
Proof.
  unfold ds_addl. induction l as [|k l IH]; intros ds j; cbn [fold_left In]; [tauto |].
  rewrite IH, NatSet.add_spec. unfold NatOT.eq. intuition.
Qed.

Lemma ds_add_in : forall rd l ds j,
  NatSet.In j (ds_add rd l ds) <-> NatSet.In j ds \/ exists x, In x l /\ In j (rd_get rd x).
Proof.
  intros rd l. unfold ds_add. induction l as [|x l IH]; intros ds j; cbn [fold_left].
  - split; [tauto |]. intros [H | [x [[] _]]]. exact H.
  - rewrite IH. change (ds_add1 rd x ds) with (ds_addl (rd_get rd x) ds). rewrite ds_addl_in. split.
    + intros [[H | H] | [y [Hy Hj]]].
      * left. exact H.
      * right. exists x. split; [left; reflexivity | exact H].
      * right. exists y. split; [right; exact Hy | exact Hj].
    + intros [H | [y [[<- | Hy] Hj]]].
      * left. left. exact H.
      * left. right. exact Hj.
      * right. exists y. split; assumption.
Qed.

Lemma ds_add_filter_uniq : forall rd (p : rel -> bool) hs DS,
  NatSet.Equal (ds_add rd (filter p (uniq hs)) DS) (ds_add rd (filter p hs) DS).
Proof.
  intros rd p hs DS j. rewrite !ds_add_in. split.
  - intros [H | [x [Hx Hj]]]; [left; exact H |]. right. exists x. split; [| exact Hj].
    apply filter_In in Hx as [Hx Hp]. apply filter_In. split; [apply uniq_iff, Hx | exact Hp].
  - intros [H | [x [Hx Hj]]]; [left; exact H |]. right. exists x. split; [| exact Hj].
    apply filter_In in Hx as [Hx Hp]. apply filter_In. split; [apply uniq_iff, Hx | exact Hp].
Qed.

Lemma fold_hr_in : forall (l : list (nat * list nat)) ds j,
  NatSet.In j (fold_left (fun ds hr => ds_addl (snd hr) ds) l ds) <-> NatSet.In j ds \/ exists hr, In hr l /\ In j (snd hr).
Proof.
  induction l as [|hr l IH]; intros ds j; cbn [fold_left].
  - split; [tauto |]. intros [H | [hr [[] _]]]. exact H.
  - rewrite IH, ds_addl_in. split.
    + intros [[H | H] | [hr' [Hr Hj]]].
      * left. exact H.
      * right. exists hr. split; [left; reflexivity | exact H].
      * right. exists hr'. split; [right; exact Hr | exact Hj].
    + intros [H | [hr' [[<- | Hr] Hj]]].
      * left. left. exact H.
      * left. right. exact Hj.
      * right. exists hr'. split; assumption.
Qed.

Lemma irun_equal : forall fuel isps i DS DS' T M, NatSet.Equal DS DS' ->
  irun fuel i isps DS T M = irun fuel i isps DS' T M.
Proof.
  intros fuel isps. induction isps as [|isp isps IH]; intros i DS DS' T M E; [reflexivity |].
  cbn [irun].
  assert (Em : NatSet.mem i DS = NatSet.mem i DS').
  { destruct (NatSet.mem i DS) eqn:E1; destruct (NatSet.mem i DS') eqn:E2; try reflexivity.
    - apply NatSet.mem_spec in E1. apply E, NatSet.mem_spec in E1. congruence.
    - apply NatSet.mem_spec in E2. apply E, NatSet.mem_spec in E2. congruence. }
  rewrite Em. destruct (NatSet.mem i DS'); [| apply IH, E].
  destruct (istratum fuel isp T (iclear (is_heads isp) M)) as [[T1 M1]|]; [| reflexivity].
  apply IH. intros j. rewrite !fold_hr_in. rewrite (E j). tauto.
Qed.

Lemma tids_some : forall T rs is, tids T rs = Some is -> forall r, In r rs -> exists i, tid T r = Some i.
Proof.
  intros T rs is H. apply tids_spec in H. induction H as [|r i rs is Hi H IH]; intros r' Hr; [destruct Hr |].
  destruct Hr as [<- | Hr]; [eauto | apply IH, Hr].
Qed.

(** The compiled rules of a stratum list are its rules', compiled. *)
Definition sps_compiled (sps : list (splan * list prule)) : Prop :=
  Forall (fun spr => snd spr = map compile_rule (sp_rules (fst spr))) sps.

Lemma plans_of_compiled : forall ss, sps_compiled (plans_of ss).
Proof. intros ss. unfold sps_compiled, plans_of. apply Forall_map, Forall_forall. intros sp _. reflexivity. Qed.

Theorem irun_ag : forall Dl nh T0 rd fuel sps isps, ivm_enabled = false ->
  Forall2 (fun spr isp => isplan_of Dl nh T0 rd spr = Some isp) sps isps ->
  sps_compiled sps ->
  forall i DS D P T M m c, rm_wf m -> keyed m -> tab_ok T -> tab_ext T0 T -> iag T M m ->
  match irun fuel i isps DS T M, run_strata_ivm_r fuel rd i sps DS D P m c with
  | Some (T', M'), Some m' => tab_ok T' /\ tab_ext T T' /\ iag T' M' m'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros Dl nh T0 rd fuel sps isps Hoff H. induction H as [|[sp prs] isp sps isps Hi H IH]; intros Hpr i DS D P T M m c W K Ht Hx HA.
  - cbn. split; [exact Ht |]. split; [apply tab_ext_refl | exact HA].
  - unfold sps_compiled in Hpr. apply Forall_cons_iff in Hpr as [Hpr0 Hpr]. cbn [fst snd] in Hpr0.
    cbn [irun run_strata_ivm_r]. destruct (NatSet.mem i DS).
    + rewrite (stratum_ivm_off fuel sp prs P D m (cdl P m c) Hoff).
      destruct (isplan_of_spec Dl nh T0 rd sp prs isp Hi) as [Esp [Eprs [Eip [Eh [Eix [Eall [Ehrd Ecix]]]]]]].
      assert (HA0 : iag T (iclear (is_heads isp) M) (rm_clear (sp_heads sp) m))
        by (apply (iclear_ag T M m (sp_heads sp)); [exact Ht | exact HA | exact (tids_ext T0 T _ _ Hx Eh)]).
      assert (W0 : rm_wf (rm_clear (sp_heads sp) m)) by (apply rm_wf_clear, W).
      assert (K0 : keyed (rm_clear (sp_heads sp) m)) by (apply keyed_clear, K).
      pose proof (istratum_ag fuel Dl nh T0 rd sp prs isp T _ _ Hi Hpr0 W0 K0 Ht Hx HA0) as S.
      destruct (istratum fuel isp T (iclear (is_heads isp) M)) as [[T1 M1]|];
        destruct (stratum_mp fuel sp prs (rm_clear (sp_heads sp) m)) as [m1|] eqn:Es; try contradiction; [| exact I].
      destruct S as [Ht1 [Hx1 HA1]].
      destruct (stratum_mp_wk fuel sp prs _ m1 W0 K0 Es) as [W1 K1].
      assert (Hu : forall h, In h (uniq (sp_heads sp)) -> exists i, tid T0 h = Some i)
        by (intros h Hh; apply (tids_some T0 _ _ Eh), uniq_iff, Hh).
      rewrite Ehrd, (ds_chh T0 T T1 M M1 m m1 rd (uniq (sp_heads sp)) DS Hx Hx1 HA HA1 Hu).
      rewrite (irun_equal fuel isps (S i) _ (ds_add rd (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp)) DS)
                 T1 M1 (ds_add_filter_uniq rd _ (sp_heads sp) DS)).
      pose proof (IH Hpr (S i) (ds_add rd (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp)) DS)
                    (rs_add_all (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp)) D)
                    P T1 M1 m1
                    (cache_next P m1 (filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp)) c)
                    W1 K1 Ht1 (tab_ext_trans _ _ _ Hx Hx1) HA1) as R.
      destruct (irun _ _ _ _ _ _) as [[T' M']|]; destruct (run_strata_ivm_r _ _ _ _ _ _ _ _ _) as [m'|]; try exact R.
      destruct R as [Ht' [Hx' HA']]. split; [exact Ht' |]. split; [exact (tab_ext_trans _ _ _ Hx1 Hx') | exact HA'].
    + exact (IH Hpr (S i) DS D P T M m c W K Ht Hx HA).
Qed.

(** ** Rule bodies over any way of finding a relation's entry

    [Rules.eval_body_ix] over a relation map, with the map replaced by a
    function from relations to their entries ([eval_body_f]); the same
    solutions when the function finds the map's entries ([eval_body_f_eq]). *)

Definition efirst (o : option rentry) (k : value) : list fact :=
  match o with
  | Some (_, Some ki) => kix_find k ki
  | Some (fs, None) => filter (fun f => value_eqb (first_key f) k) fs
  | None => []
  end.

Definition cands_f (fnd : rel -> option rentry) (rels srels : list rel) (d : db) (E : env)
    (r : rel) (ps : list pat) : list fact :=
  match (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) with
  | Some v => first2_E (fnd r) r v E ps
  | None => if mem r srels then ientry_facts (fnd r) else d
  end.

Fixpoint eval_body_f (fnd : rel -> option rentry) (rels srels : list rel) (d : db)
    (ls : list literal) (E : env) : list env :=
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => eval_body_f fnd rels srels d ls' E'
              | None => []
              end
            else []) (cands_f fnd rels srels d E r ps)
      | LNeg r ps =>
          if existsb (matches E r ps) (cands_f fnd rels srels d E r ps) then []
          else eval_body_f fnd rels srels d ls' E
      | LBind x e =>
          match eval E e with
          | Some v => eval_body_f fnd rels srels d ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => eval_body_f fnd rels srels d ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => eval_body_f fnd rels srels d ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

Lemma cands_f_eq : forall fnd m rels srels d E r ps, (forall r, fnd r = RMap.find (VStr r) m) ->
  cands_f fnd rels srels d E r ps = cands rels srels (mk_index m []) d E r ps.
Proof.
  intros fnd m rels srels d E r ps H. unfold cands_f, cands, first2M, ix_find, rel_find, first2, rm_get. cbn [ix_map].
  rewrite H. destruct (if mem r rels then _ else None); [reflexivity |].
  destruct (mem r srels); [| reflexivity]. unfold ientry_facts. destruct (RMap.find (VStr r) m); reflexivity.
Qed.

Lemma eval_body_f_eq : forall fnd m rels srels d ls E, (forall r, fnd r = RMap.find (VStr r) m) ->
  eval_body_f fnd rels srels d ls E = eval_body_ix rels srels (mk_index m []) d ls E.
Proof.
  intros fnd m rels srels d ls. induction ls as [|l ls IH]; intros E H; [reflexivity |].
  destruct l as [r ps | r ps | x e | e | x e]; cbn [eval_body_f eval_body_ix]; rewrite ?(cands_f_eq fnd m) by exact H.
  - apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
    destruct (match_pats E ps (snd f)); [apply IH, H | reflexivity].
  - destruct (existsb _ _); [reflexivity | apply IH, H].
  - destruct (eval E e); [apply IH, H | reflexivity].
  - destruct (eval E e) as [[]|]; try reflexivity. destruct b; [apply IH, H | reflexivity].
  - destruct (eval E e); [| reflexivity]. apply flat_map_ext. intros w. apply IH, H.
Qed.

(** ** Growing tables

    A table grows only by fresh ids ([tab_grow]); a map with no entry at or
    beyond the table's next id ([ibnd]) still agrees with its relation map
    through the grown table ([iag_grow]). *)

Definition tab_grow (T T' : itab) : Prop :=
  tab_ext T T' /\ it_next T <= it_next T' /\
  (forall r i, tid T r = None -> tid T' r = Some i -> it_next T <= i).

Definition ibnd (T : itab) (M : imap) : Prop := forall i e, NMap.find i M = Some e -> i < it_next T.

Lemma tab_grow_refl : forall T, tab_grow T T.
Proof. intros T. split; [apply tab_ext_refl |]. split; [lia |]. intros r i H1 H2. congruence. Qed.

Lemma tab_grow_trans : forall T1 T2 T3, tab_ok T2 -> tab_grow T1 T2 -> tab_grow T2 T3 -> tab_grow T1 T3.
Proof.
  intros T1 T2 T3 [_ Hb2] [X1 [N1 F1]] [X2 [N2 F2]]. split; [exact (tab_ext_trans _ _ _ X1 X2) |]. split; [lia |].
  intros r i H1 H3. destruct (tid T2 r) as [j|] eqn:E2.
  - rewrite (X2 r j E2) in H3. injection H3 as <-. exact (F1 r j H1 E2).
  - specialize (F2 r i E2 H3). lia.
Qed.

Lemma iag_grow : forall T T' M m, iag T M m -> ibnd T M -> tab_grow T T' -> iag T' M m /\ ibnd T' M.
Proof.
  intros T T' M m [H1 H2] Hb [X [N F]]. split; [split |].
  - intros r i Hi. destruct (tid T r) as [j|] eqn:E.
    + rewrite (X r j E) in Hi. injection Hi as <-. apply H1, E.
    + rewrite (H2 r E). destruct (NMap.find i M) as [e|] eqn:Ef; [| reflexivity].
      apply Hb in Ef. specialize (F r i E Hi). lia.
  - intros r Hr. destruct (tid T r) as [j|] eqn:E; [rewrite (X r j E) in Hr; discriminate | apply H2, E].
  - intros i e H. apply Hb in H. lia.
Qed.

Lemma tget_grow : forall T r, tab_ok T -> tab_grow T (fst (tget T r)) /\ snd (tget T r) < it_next (fst (tget T r)).
Proof.
  intros T r [_ Hb]. unfold tget. destruct (tid T r) as [i|] eqn:E; cbn [fst snd].
  - split; [apply tab_grow_refl | apply (Hb r i E)].
  - split; [split; [| split] |]; cbn [it_next].
    + intros a j Ha. rewrite tid_add. destruct (String.eqb r a) eqn:Ea; [apply String.eqb_eq in Ea; subst; congruence | exact Ha].
    + lia.
    + intros a j Ha Hb'. rewrite tid_add in Hb'. destruct (String.eqb r a); [injection Hb' as <-; lia | congruence].
    + lia.
Qed.

Lemma iset_grow : forall T M r e, tab_ok T -> ibnd T M ->
  tab_grow T (fst (iset T M r e)) /\ ibnd (fst (iset T M r e)) (snd (iset T M r e)).
Proof.
  intros T M r e Ht Hb. unfold iset. destruct (tget_grow T r Ht) as [G L].
  destruct (tget T r) as [T' i]. cbn [fst snd] in *. split; [exact G |].
  intros j e' Hj. rewrite NMapF.add_o in Hj. destruct (NMap.E.eq_dec i j) as [Q|Q].
  - unfold NMap.E.eq, NatOTF.eq in Q. subst. exact L.
  - apply Hb in Hj. destruct G as [_ [N _]]. lia.
Qed.

Lemma iset_id_bnd : forall T M i e, ibnd T M -> i < it_next T -> ibnd T (iset_id M i e).
Proof.
  intros T M i e Hb Hi j e' Hj. unfold iset_id in Hj. rewrite NMapF.add_o in Hj.
  destruct (NMap.E.eq_dec i j) as [Q|Q]; [unfold NMap.E.eq, NatOTF.eq in Q; subst; exact Hi | apply (Hb j e' Hj)].
Qed.

Lemma iset_tab : forall T M r e, tab_ok T -> tab_ok (fst (iset T M r e)).
Proof. intros T M r e Ht. unfold iset. destruct (tget_spec T r Ht) as [A _]. destruct (tget T r). exact A. Qed.

Lemma imerge_grow : forall T M kr, tab_ok T -> ibnd T M ->
  tab_ok (fst (imerge (T, M) kr)) /\ tab_grow T (fst (imerge (T, M) kr)) /\ ibnd (fst (imerge (T, M) kr)) (snd (imerge (T, M) kr)).
Proof.
  intros T M [k ks] Ht Hb. unfold imerge. cbn [fst snd].
  destruct k; try (split; [exact Ht |]; split; [apply tab_grow_refl | exact Hb]).
  split; [apply iset_tab, Ht |]. apply iset_grow; assumption.
Qed.

Lemma iadd_grow : forall fs T M, tab_ok T -> ibnd T M ->
  tab_grow T (fst (iadd fs (T, M))) /\ ibnd (fst (iadd fs (T, M))) (snd (iadd fs (T, M))).
Proof.
  intros fs. unfold iadd. generalize (key_runs rel_key (norm fs)) as l.
  induction l as [|kr l IH]; intros T M Ht Hb; [split; [apply tab_grow_refl | exact Hb] |].
  cbn [fold_left]. destruct (imerge_grow T M kr Ht Hb) as [Ht1 [G1 B1]].
  destruct (imerge (T, M) kr) as [T1 M1]. cbn [fst snd] in *.
  destruct (IH T1 M1 Ht1 B1) as [G2 B2]. split; [exact (tab_grow_trans _ _ _ Ht1 G1 G2) | exact B2].
Qed.

Lemma iindex_bnd : forall T M is, tab_ok T -> ibnd T M -> ibnd T (iindex is M).
Proof.
  intros T M is Ht. revert M. induction is as [|i is IH]; intros M Hb; [exact Hb |].
  cbn [iindex fold_left]. apply IH. unfold iindex1.
  destruct (NMap.find i M) as [[fs [ki|]]|] eqn:E; try exact Hb.
  intros j e' Hj. rewrite NMapF.add_o in Hj. destruct (NMap.E.eq_dec i j) as [Q|Q].
  - unfold NMap.E.eq, NatOTF.eq in Q. subst. exact (Hb j _ E).
  - exact (Hb j e' Hj).
Qed.

Lemma iadd_tab : forall fs T M, tab_ok T -> tab_ok (fst (iadd fs (T, M))).
Proof.
  intros fs. unfold iadd. generalize (key_runs rel_key (norm fs)) as l.
  induction l as [|kr l IH]; intros T M Ht; [exact Ht |]. cbn [fold_left].
  assert (H1 : tab_ok (fst (imerge (T, M) kr))).
  { destruct kr as [k ks]. unfold imerge. cbn [fst snd]. destruct k; try exact Ht. apply iset_tab, Ht. }
  destruct (imerge (T, M) kr) as [T1 M1]. apply IH, H1.
Qed.

Lemma iclear_bnd : forall T M is, tab_ok T -> Forall (fun i => i < it_next T) is -> ibnd T M -> ibnd T (iclear is M).
Proof.
  intros T M is Ht H. revert M. induction H as [|i is Hi H IH]; intros M Hb; [exact Hb |].
  cbn [iclear fold_left]. apply IH. apply iset_id_bnd; assumption.
Qed.

Lemma tids_lt : forall T0 T rs is, tab_ok T -> tab_ext T0 T -> tids T0 rs = Some is -> Forall (fun i => i < it_next T) is.
Proof.
  intros T0 T rs is [_ Hb] Hx H. apply (tids_ext T0 T) in H; [| exact Hx].
  induction H as [|r i rs is Hi H IH]; constructor; [apply (Hb r i Hi) | exact IH].
Qed.

Lemma istratum_grow : forall fuel Dl nh T0 rd sp prs isp T M, isplan_of Dl nh T0 rd (sp, prs) = Some isp ->
  tab_ok T -> tab_ext T0 T -> ibnd T M ->
  match istratum fuel isp T M with
  | Some (T', M') => tab_ok T' /\ tab_grow T T' /\ ibnd T' M'
  | None => True
  end.
Proof.
  intros fuel Dl nh T0 rd sp prs isp T M Hi Ht Hx Hb.
  destruct (isplan_of_spec Dl nh T0 rd sp prs isp Hi) as [Esp [Eprs [Eip [Eh [Eix [Eall [Ehrd Ecix]]]]]]].
  unfold istratum. rewrite Esp. destruct (sp_own sp).
  - destruct (saturate_x _ _ _) as [l|]; [| exact I].
    pose proof (iadd_tab (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) l) T M Ht) as A.
    pose proof (iadd_grow (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) l) T M Ht Hb) as [G B].
    destruct (iadd _ (T, M)) as [T' M']. auto.
  - destruct fuel; [exact I |].
    assert (Hb1 : ibnd T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)))
      by (apply iindex_cols_bnd; [exact Ht | apply iindex_bnd; assumption]).
    pose proof (iadd_tab (flat_map (plan_out_i T (iindex_cols (is_cix isp) (iindex (is_ix isp) M))) (is_iprs isp)) T
                  (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) Ht) as A.
    pose proof (iadd_grow (flat_map (plan_out_i T (iindex_cols (is_cix isp) (iindex (is_ix isp) M))) (is_iprs isp)) T
                  (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) Ht Hb1) as [G B].
    destruct (iadd _ (T, _)) as [T' M']. auto.
Qed.

Theorem irun_grow : forall Dl nh T0 rd fuel sps isps,
  Forall2 (fun spr isp => isplan_of Dl nh T0 rd spr = Some isp) sps isps ->
  forall i DS T M, tab_ok T -> tab_ext T0 T -> ibnd T M ->
  match irun fuel i isps DS T M with
  | Some (T', M') => tab_ok T' /\ tab_grow T T' /\ ibnd T' M'
  | None => True
  end.
Proof.
  intros Dl nh T0 rd fuel sps isps H. induction H as [|[sp prs] isp sps isps Hi H IH]; intros i DS T M Ht Hx Hb.
  - cbn. split; [exact Ht |]. split; [apply tab_grow_refl | exact Hb].
  - cbn [irun]. destruct (NatSet.mem i DS); [| apply IH; assumption].
    destruct (isplan_of_spec Dl nh T0 rd sp prs isp Hi) as [Esp [Eprs [Eip [Eh [Eix [Eall [Ehrd Ecix]]]]]]].
    assert (Hb0 : ibnd T (iclear (is_heads isp) M)) by (apply iclear_bnd; [exact Ht | apply (tids_lt T0 T (sp_heads sp)); assumption | exact Hb]).
    pose proof (istratum_grow fuel Dl nh T0 rd sp prs isp T _ Hi Ht Hx Hb0) as S.
    destruct (istratum fuel isp T (iclear (is_heads isp) M)) as [[T1 M1]|]; [| exact I].
    destruct S as [Ht1 [G1 B1]].
    pose proof (IH (S i) (fold_left (fun ds hr => ds_addl (snd hr) ds)
                   (filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp)) DS)
                   T1 M1 Ht1 (tab_ext_trans _ _ _ Hx (proj1 G1)) B1) as R.
    destruct (irun _ _ _ _ _ _) as [[T' M']|]; [| exact I].
    destruct R as [Ht' [G2 B2]]. split; [exact Ht' |]. split; [exact (tab_grow_trans _ _ _ Ht1 G1 G2) | exact B2].
Qed.

(** ** The next step on ids *)

(** A relation's entry through a short list of relations and their ids
    (a rule body's), else by name. *)
Definition alook (T : itab) (M : imap) (al : list (rel * option nat)) (r : rel) : option rentry :=
  match lookup al r with Some oi => ilook T M r oi | None => ifind T M r end.

Definition ids_of (T0 : itab) (rs : list rel) : list (rel * option nat) := map (fun r => (r, tid T0 r)) rs.

Lemma lookup_ids_of : forall T0 rs r oi, lookup (ids_of T0 rs) r = Some oi -> oi = tid T0 r.
Proof.
  intros T0 rs. induction rs as [|y rs IH]; intros r oi H; cbn in H; [discriminate |].
  destruct (String.eqb r y) eqn:E; [| apply IH, H]. apply String.eqb_eq in E. subst. injection H as <-. reflexivity.
Qed.

Lemma alook_ag : forall T0 T M m rs r, tab_ext T0 T -> iag T M m -> alook T M (ids_of T0 rs) r = RMap.find (VStr r) m.
Proof.
  intros T0 T M m rs r Hx HA. unfold alook. destruct (lookup (ids_of T0 rs) r) as [oi|] eqn:E.
  - apply lookup_ids_of in E. subst. apply (ilook_ag T0); assumption.
  - apply ifind_ag, HA.
Qed.

Definition keep_holds_i (T : itab) (M : imap) (al : list (rel * option nat)) (ixr br : list rel) (f : fact)
    (k : list string * list literal) : bool :=
  match match_pats [] (map PVar (fst k)) (snd f) with
  | Some E => nonempty (eval_body_f (alook T M al) ixr br [] (snd k) E)
  | None => false
  end.

Lemma keep_holds_i_eq : forall T0 T M m ixr br f k, tab_ext T0 T -> iag T M m ->
  keep_holds_i T M (ids_of T0 br) ixr br f k = keep_holds_x ixr br m f k.
Proof.
  intros T0 T M m ixr br f k Hx HA. unfold keep_holds_i, keep_holds_x.
  destruct (match_pats [] (map PVar (fst k)) (snd f)); [| reflexivity].
  rewrite (eval_body_f_eq _ m). - reflexivity. - intros r. apply (alook_ag T0); assumption.
Qed.

(** A fact in the map, through its relation's entry ([in_rmap]); [oi] is
    the id of the relation the fact is expected in. *)
Definition in_imap (T : itab) (M : imap) (x : rel) (oi : option nat) (f : fact) : bool :=
  existsb (fact_eqb f) (efirst (ilook T M (fst f) (if String.eqb (fst f) x then oi else None)) (first_key f)).

Lemma in_imap_eq : forall T0 T M m x f, tab_ext T0 T -> iag T M m -> in_imap T M x (tid T0 x) f = in_rmap m f.
Proof.
  intros T0 T M m x f Hx HA. unfold in_imap, in_rmap, rm_first, first_key.
  replace (ilook T M (fst f) (if String.eqb (fst f) x then tid T0 x else None)) with (RMap.find (VStr (fst f)) m).
  - reflexivity.
  - destruct (String.eqb (fst f) x) eqn:E.
    + apply String.eqb_eq in E. rewrite <- E. symmetry. apply (ilook_ag T0); assumption.
    + symmetry. apply ifind_ag, HA.
Qed.

(** A next relation's compiled plan on ids. *)
Record icnplan : Type := mk_icnplan {
  icn_cn : cnplan;
  icn_id : option nat;                                         (* [np_rel]'s id *)
  icn_gens : list iprule;
  icn_cands : list iprule;
  icn_keeps : list (list rel * list rel * (list string * list literal) * list (rel * option nat));
  icn_reads : list (rel * option nat)                          (* [np_reads], with ids *)
}.

(** The generator and candidate rules are compiled again, each with its
    body in [NextOrder.ord_rule]'s order for the declarations [D] and the
    relations [ixr] the next step indexes: the same facts, as a set, on the
    tick's map ([rel_delta_i_eq]). *)
Definition ord_prs (D : list reldecl) (ixr : list rel) (rs : list rule) : list prule :=
  map (fun r => compile_rule (ord_rule D ixr r)) rs.

Definition icnplan_of (D : list reldecl) (ixr : list rel) (T0 : itab) (cn : cnplan) : icnplan :=
  let np := cn_np cn in
  mk_icnplan cn (tid T0 (np_rel np)) (map (iprule_of T0) (ord_prs D ixr (np_gens np)))
    (map (iprule_of T0) (match np_mode np with KAnti cs => ord_prs D ixr cs | _ => [] end))
    (map (fun x => (x, ids_of T0 (snd (fst x)))) (cn_keeps cn)) (ids_of T0 (np_reads np)).

(** A plan's own order: its program's declarations and next-step indexes. *)
Definition icn_of (cp : cplan) (T0 : itab) : cnplan -> icnplan :=
  icnplan_of (decls (ip_prog (cp_ip cp))) (ip_nix (cp_ip cp)) T0.

Definition rel_delta_i (T : itab) (M : imap) (icn : icnplan) : db * db :=
  let np := cn_np (icn_cn icn) in
  let gen := norm (flat_map (plan_out_i T M) (icn_gens icn)) in
  let added := filter (fun f => negb (in_imap T M (np_rel np) (icn_id icn) f)) gen in
  let lost := fun f => negb (existsb (fun x => keep_holds_i T M (snd x) (fst (fst (fst x))) (snd (fst (fst x))) f (snd (fst x)))
                                     (icn_keeps icn)) in
  let removed := match np_mode np with
    | KAll => []
    | KAnti _ => fresh (filter lost (norm (flat_map (plan_out_i T M) (icn_cands icn)))) gen
    | KScan => fresh (filter lost (norm (ientry_facts (ilook T M (np_rel np) (icn_id icn))))) gen
    end in
  (added, removed).

Lemma rel_delta_i_eq : forall D ixr T0 T M m np, tab_ext T0 T -> iag T M m -> rm_wf m -> keyed m ->
  rel_delta_i T M (icnplan_of D ixr T0 (cnplan_of np)) = rel_delta_c m (cnplan_of np).
Proof.
  intros D ixr T0 T M m np Hx HA W K.
  assert (Hp : forall prs, flat_map (plan_out_i T M) (map (iprule_of T0) prs) = flat_map (plan_out m) prs).
  { intros prs. rewrite flat_map_map. apply flat_map_ext. intros pr. apply (plan_out_i_ag T0); assumption. }
  assert (Ho : forall rs, norm (flat_map (plan_out_i T M) (map (iprule_of T0) (ord_prs D ixr rs))) =
                          norm (flat_map (plan_out m) (map compile_rule rs)))
    by (intros rs; rewrite Hp; apply ord_out_norm; assumption).
  assert (Ha : forall f, in_imap T M (np_rel np) (tid T0 (np_rel np)) f = in_rmap m f)
    by (intros f; apply (in_imap_eq T0); assumption).
  assert (Hl : forall ks f, existsb (fun x => keep_holds_i T M (snd x) (fst (fst (fst x))) (snd (fst (fst x))) f (snd (fst x)))
                              (map (fun x => (x, ids_of T0 (snd (fst x)))) ks) =
                            existsb (fun x => keep_holds_x (fst (fst x)) (snd (fst x)) m f (snd x)) ks).
  { intros ks f. induction ks as [|[[ixr' br] k] ks IH]; [reflexivity |]. cbn [map existsb fst snd].
    rewrite IH, (keep_holds_i_eq T0 T M m ixr' br f k Hx HA). reflexivity. }
  unfold rel_delta_i, rel_delta_c, icnplan_of, cnplan_of. cbn [icn_cn icn_id icn_gens icn_cands icn_keeps cn_np cn_gens cn_cands cn_keeps].
  rewrite Ho.
  replace (filter (fun f => negb (in_imap T M (np_rel np) (tid T0 (np_rel np)) f)) _)
    with (filter (fun f => negb (in_rmap m f)) (norm (flat_map (plan_out m) (map compile_rule (np_gens np)))))
    by (apply filter_ext; intros f; rewrite Ha; reflexivity).
  f_equal. destruct (np_mode np) as [| cs |]; cbv beta iota; [reflexivity | |].
  - rewrite Ho. f_equal. apply filter_ext. intros f. rewrite Hl. reflexivity.
  - unfold rfacts, rm_get. rewrite (ilook_ag T0 T M m _ Hx HA). f_equal. apply filter_ext. intros f. rewrite Hl. reflexivity.
Qed.

(** One relation's step: reads [M] (the tick's final map), writes [A]. *)
Definition next_one_i (M : imap) (st : itab * imap * db * db * list rel) (icn : icnplan) : itab * imap * db * db * list rel :=
  let '(T, A, ad, rm, ch) := st in
  let (a, r) := rel_delta_i T M icn in
  if nonempty a || nonempty r then
    let x := np_rel (cn_np (icn_cn icn)) in
    let e := (Rows (fst (merge a (fresh (norm (ientry_facts (ilook T M x (icn_id icn)))) r))), None) in
    let (T', A') := match icn_id icn with Some i => (T, iset_id A i e) | None => iset T A x e end in
    (T', A', a ++ ad, r ++ rm, x :: ch)
  else (T, A, ad, rm, ch).

(** [IvmTick.skip_q] on ids. *)
Definition skip_qi (T : itab) (P : imap) (chp : list rel) (M : imap) (icn : icnplan) : bool :=
  match np_mode (cn_np (icn_cn icn)) with
  | KScan => negb (mem (np_rel (cn_np (icn_cn icn))) chp) &&
             forallb (fun y => facts_eqb (ientry_facts (ilook T M (fst y) (snd y))) (ientry_facts (ilook T P (fst y) (snd y))))
                     (icn_reads icn)
  | _ => false
  end.

Lemma skip_qi_eq : forall D ixr T0 T P Pr M m chp cn, tab_ext T0 T -> iag T P Pr -> iag T M m ->
  skip_qi T P chp M (icnplan_of D ixr T0 cn) = skip_q Pr chp m (cn_np cn).
Proof.
  intros D ixr T0 T P Pr M m chp cn Hx HP HM. unfold skip_qi, skip_q, icnplan_of. cbn [icn_cn icn_reads].
  destruct (np_mode (cn_np cn)); [reflexivity | reflexivity |]. f_equal.
  unfold ids_of. induction (np_reads (cn_np cn)) as [|y ys IH]; [reflexivity |]. cbn [map forallb fst snd].
  rewrite IH. unfold rm_get. rewrite (ilook_ag T0 T M m y Hx HM), (ilook_ag T0 T P Pr y Hx HP). reflexivity.
Qed.

(** The next step on ids, skipping what [q] picks. *)
Definition next_step_qi (q : icnplan -> bool) (T : itab) (M : imap) (icns : list icnplan) (A : imap)
    : itab * imap * db * db * list rel :=
  fold_left (fun st icn => if q icn then st else next_one_i M st icn) icns (T, A, [], [], []).

Lemma next_one_i_ag : forall D ixr T0 T M m A acc ad rm ch np i, tab_ok T -> tab_ext T0 T -> iag T M m ->
  rm_wf m -> keyed m -> iag T A acc -> tid T0 (np_rel np) = Some i ->
  match next_one_i M (T, A, ad, rm, ch) (icnplan_of D ixr T0 (cnplan_of np)), next_one_c m (acc, ad, rm, ch) (cnplan_of np) with
  | (T', A', ad', rm', ch'), (acc', ad'', rm'', ch'') => T' = T /\ iag T A' acc' /\ ad' = ad'' /\ rm' = rm'' /\ ch' = ch''
  end.
Proof.
  intros D ixr T0 T M m A acc ad rm ch np i Ht Hx HM W K HA Hi. unfold next_one_i, next_one_c.
  rewrite (rel_delta_i_eq D ixr T0 T M m np Hx HM W K). destruct (rel_delta_c m (cnplan_of np)) as [a r].
  destruct (nonempty a || nonempty r); [| auto].
  unfold icnplan_of. cbn [icn_id icn_cn cn_np cnplan_of]. unfold rfacts, rm_get. rewrite (ilook_ag T0 T M m _ Hx HM). rewrite Hi.
  split; [reflexivity |]. split; [| auto]. unfold rm_set. apply (iset_id_ag T A acc); [exact Ht | exact HA | apply Hx, Hi].
Qed.

Lemma next_step_qi_ag : forall D ixr T0 T M m A acc qi q nps, tab_ok T -> tab_ext T0 T -> iag T M m ->
  rm_wf m -> keyed m -> iag T A acc ->
  (forall np, In np nps -> exists i, tid T0 (np_rel np) = Some i) ->
  (forall np, In np nps -> qi (icnplan_of D ixr T0 (cnplan_of np)) = q np) ->
  match next_step_qi qi T M (map (icnplan_of D ixr T0) (map cnplan_of nps)) A, next_step_qc q m (map cnplan_of nps) acc with
  | (T', A', ad', rm', ch'), (acc', ad'', rm'', ch'') => T' = T /\ iag T A' acc' /\ ad' = ad'' /\ rm' = rm'' /\ ch' = ch''
  end.
Proof.
  intros D ixr T0 T M m A acc qi q nps Ht Hx HM W K HA Hid Hq. unfold next_step_qi, next_step_qc.
  assert (G : forall nps A acc ad rm ch, iag T A acc ->
             (forall np, In np nps -> exists i, tid T0 (np_rel np) = Some i) ->
             (forall np, In np nps -> qi (icnplan_of D ixr T0 (cnplan_of np)) = q np) ->
             match fold_left (fun st icn => if qi icn then st else next_one_i M st icn) (map (icnplan_of D ixr T0) (map cnplan_of nps)) (T, A, ad, rm, ch),
                   fold_left (fun st cn => if q (cn_np cn) then st else next_one_c m st cn) (map cnplan_of nps) (acc, ad, rm, ch) with
             | (T', A', ad', rm', ch'), (acc', ad'', rm'', ch'') => T' = T /\ iag T A' acc' /\ ad' = ad'' /\ rm' = rm'' /\ ch' = ch''
             end).
  { clear A acc HA Hid Hq nps. induction nps as [|np nps IH]; intros A acc ad rm ch HA Hid Hq; [cbn; auto |].
    cbn [map fold_left]. rewrite (Hq np (or_introl eq_refl)). change (cn_np (cnplan_of np)) with np.
    assert (Hid' : forall c, In c nps -> exists i, tid T0 (np_rel c) = Some i) by (intros c Hc; apply Hid; right; exact Hc).
    assert (Hq' : forall c, In c nps -> qi (icnplan_of D ixr T0 (cnplan_of c)) = q c) by (intros c Hc; apply Hq; right; exact Hc).
    destruct (q np); [apply IH; assumption |].
    destruct (Hid np (or_introl eq_refl)) as [i Hi].
    pose proof (next_one_i_ag D ixr T0 T M m A acc ad rm ch np i Ht Hx HM W K HA Hi) as N.
    destruct (next_one_i M (T, A, ad, rm, ch) (icnplan_of D ixr T0 (cnplan_of np))) as [[[[T1 A1] ad1] rm1] ch1].
    destruct (next_one_c m (acc, ad, rm, ch) (cnplan_of np)) as [[[acc1 ad1'] rm1'] ch1'].
    destruct N as [-> [HA1 [-> [-> ->]]]]. apply IH; assumption. }
  apply G; assumption.
Qed.

(** ** Clearing relations by name *)

Definition iclear_n (T : itab) (rs : list rel) (M : imap) : itab * imap :=
  fold_left (fun st r => iset (fst st) (snd st) r (Rows [], None)) rs (T, M).

Lemma iclear_n_ag : forall rs T M m, tab_ok T -> iag T M m -> ibnd T M ->
  let (T', M') := iclear_n T rs M in
  tab_ok T' /\ tab_grow T T' /\ iag T' M' (rm_clear rs m) /\ ibnd T' M'.
Proof.
  intros rs. unfold iclear_n, rm_clear. induction rs as [|r rs IH]; intros T M m Ht HA Hb.
  - cbn. split; [exact Ht |]. split; [apply tab_grow_refl |]. split; assumption.
  - cbn [fold_left fst snd].
    destruct (iset_ag T M m r (Rows [], None) Ht HA) as [Ht1 [_ HA1]].
    destruct (iset_grow T M r (Rows [], None) Ht Hb) as [G1 B1].
    destruct (iset T M r (Rows [], None)) as [T1 M1]. cbn [fst snd] in *.
    pose proof (IH T1 M1 (RMap.add (VStr r) (Rows [], None) m) Ht1 HA1 B1) as R.
    destruct (fold_left _ rs (T1, M1)) as [T' M']. destruct R as [Ht' [G2 [HA' B']]].
    split; [exact Ht' |]. split; [exact (tab_grow_trans _ _ _ Ht1 G1 G2) |]. split; [exact HA' | exact B'].
Qed.

(** ** The table and plans of a program *)

Definition tab_empty : itab := mk_itab (RMap.empty nat) 0.

Definition tab_of (rs : list rel) : itab := fold_left (fun T r => fst (tget T r)) rs tab_empty.

Lemma tab_empty_ok : tab_ok tab_empty.
Proof. unfold tab_ok, tid, tab_empty. cbn [it_ids]. split; intros; rewrite RMapF.empty_o in *; discriminate. Qed.

Lemma tab_of_ok : forall rs, tab_ok (tab_of rs).
Proof.
  intros rs. unfold tab_of. generalize tab_empty tab_empty_ok. induction rs as [|r rs IH]; intros T Ht; [exact Ht |].
  cbn [fold_left]. apply IH. apply (tget_spec T r Ht).
Qed.

Fixpoint osequence {A} (l : list (option A)) : option (list A) :=
  match l with
  | [] => Some []
  | Some x :: l' => match osequence l' with Some xs => Some (x :: xs) | None => None end
  | None :: _ => None
  end.

Lemma osequence_map : forall {A B} (f : A -> option B) l ys, osequence (map f l) = Some ys ->
  Forall2 (fun x y => f x = Some y) l ys.
Proof.
  intros A B f l. induction l as [|x l IH]; intros ys H; cbn in H.
  - injection H as <-. constructor.
  - destruct (f x) as [y|] eqn:E; [| discriminate]. destruct (osequence (map f l)) as [zs|] eqn:E2; [| discriminate].
    injection H as <-. constructor; [exact E | apply IH; reflexivity].
Qed.

(** A program's plans on ids, and the table their ids come from. *)
Record icplan : Type := mk_icplan {
  ic_cp : cplan;
  ic_T0 : itab;
  ic_isps : list isplan;
  ic_icns : list icnplan;
  ic_nix : list nat;
  ic_outs : list nat;
  ic_ok : bool                     (* every id was found ([icplan_ok]) *)
}.

Definition cp_rels (cp : cplan) : list rel :=
  map rname (decls (ip_prog (cp_ip cp))) ++ flat_map (fun spr => sp_all (fst spr)) (cp_strata cp)
  ++ flat_map (fun cn => np_reads (cn_np cn)) (cp_next cp) ++ ip_nix (cp_ip cp) ++ ip_outs (cp_ip cp).

Definition icplan_of (cp : cplan) : icplan :=
  let T0 := tab_of (cp_rels cp) in
  let oisps := osequence (map (isplan_of (decls (ip_prog (cp_ip cp))) (ip_nh (cp_ip cp)) T0 (cp_rd cp)) (cp_strata cp)) in
  let oix := tids T0 (ip_nix (cp_ip cp)) in
  let oouts := tids T0 (ip_outs (cp_ip cp)) in
  let nok := forallb (fun cn => match tid T0 (np_rel (cn_np cn)) with Some _ => true | None => false end) (cp_next cp) in
  match oisps, oix, oouts with
  | Some isps, Some ix, Some outs => mk_icplan cp T0 isps (map (icn_of cp T0) (cp_next cp)) ix outs nok
  | _, _, _ => mk_icplan cp T0 [] [] [] [] false
  end.

Definition icplan_ok (ic : icplan) : Prop :=
  tab_ok (ic_T0 ic) /\
  Forall2 (fun spr isp => isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) spr = Some isp)
    (cp_strata (ic_cp ic)) (ic_isps ic) /\
  ic_icns ic = map (icn_of (ic_cp ic) (ic_T0 ic)) (cp_next (ic_cp ic)) /\
  (forall cn, In cn (cp_next (ic_cp ic)) -> exists i, tid (ic_T0 ic) (np_rel (cn_np cn)) = Some i) /\
  tids (ic_T0 ic) (ip_nix (cp_ip (ic_cp ic))) = Some (ic_nix ic) /\
  tids (ic_T0 ic) (ip_outs (cp_ip (ic_cp ic))) = Some (ic_outs ic).

Lemma icplan_of_ok : forall cp, ic_ok (icplan_of cp) = true -> icplan_ok (icplan_of cp) /\ ic_cp (icplan_of cp) = cp.
Proof.
  intros cp H. unfold icplan_of in *.
  destruct (osequence (map (isplan_of (decls (ip_prog (cp_ip cp))) (ip_nh (cp_ip cp)) (tab_of (cp_rels cp)) (cp_rd cp)) (cp_strata cp)))
    as [isps|] eqn:E1; [| discriminate].
  destruct (tids (tab_of (cp_rels cp)) (ip_nix (cp_ip cp))) as [ix|] eqn:E2; [| discriminate].
  destruct (tids (tab_of (cp_rels cp)) (ip_outs (cp_ip cp))) as [outs|] eqn:E3; [| discriminate].
  cbn [ic_ok ic_cp ic_T0 ic_isps ic_icns ic_nix ic_outs] in *. split; [| reflexivity].
  split; [apply tab_of_ok |]. split; [apply osequence_map, E1 |]. split; [reflexivity |]. split; [| split; assumption].
  intros cn Hcn. rewrite forallb_forall in H. specialize (H cn Hcn).
  destruct (tid _ (np_rel (cn_np cn))) as [i|]; [eauto | discriminate].
Qed.

Lemma icplan_of_cp : forall cp, ic_cp (icplan_of cp) = cp.
Proof.
  intros cp. unfold icplan_of.
  destruct (osequence _); [| reflexivity]. destruct (tids _ (ip_nix _)); [| reflexivity]. destruct (tids _ (ip_outs _)); reflexivity.
Qed.

(** ** One tick on ids

    [IvmTick.citick_go_ivm] for a carried state that came from a tick (its
    dirty relations [chd] known), with strata re-evaluated. *)
Definition citick_go_id (ic : icplan) (Po : option imap) (fuel : nat) (T : itab) (M : imap) (chd : list rel) (inputs : db)
    : option (itab * imap * list rel * db * db * db * imap) :=
  let cp := ic_cp ic in
  let irs := fact_rels inputs in
  let (T1, M1) := iadd inputs (T, M) in
  match irun fuel 0 (ic_isps ic) (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 with
  | Some (T2, Mf) =>
      let Mi := iindex (ic_nix ic) Mf in
      let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
      let '(T3, M2, ad, rm, ch) := next_step_qi q T2 Mi (ic_icns ic) Mi in
      let (T4, M3) := iclear_n T3 irs M2 in
      Some (T4, M3, [] ++ ch ++ irs, norm ad, norm ([] ++ rm), norm (flat_map (iget Mf) (ic_outs ic)), Mf)
  | None => None
  end.

Lemma run_cp_ivm_off : forall fuel sps D P m c, ivm_enabled = false ->
  run_strata_cp fuel sps (Some D) m = run_strata_ivm fuel sps D P m c.
Proof.
  intros fuel sps. induction sps as [|[sp prs] sps IH]; intros D P m c Hoff; [reflexivity |].
  cbn [run_strata_cp run_strata_ivm]. destruct (dirty_in (Some D) (sp_reads sp)); [| apply IH, Hoff].
  rewrite (stratum_ivm_off fuel sp prs P D m (cdl P m c) Hoff).
  destruct (stratum_mp fuel sp prs (rm_clear (sp_heads sp) m)); [apply IH, Hoff | reflexivity].
Qed.

Definition pag (T : itab) (Po : option imap) (Pg : option rmap) : Prop :=
  match Po, Pg with
  | Some P, Some Pr => iag T P Pr /\ ibnd T P
  | None, None => True
  | _, _ => False
  end.

Lemma next_one_i_bnd : forall D ixr T0 T M A ad rm ch cn i, ibnd T A -> tid T0 (np_rel (cn_np cn)) = Some i -> i < it_next T ->
  fst (fst (fst (fst (next_one_i M (T, A, ad, rm, ch) (icnplan_of D ixr T0 cn))))) = T /\
  ibnd T (snd (fst (fst (fst (next_one_i M (T, A, ad, rm, ch) (icnplan_of D ixr T0 cn)))))).
Proof.
  intros D ixr T0 T M A ad rm ch cn i Hb Hi Lt. unfold next_one_i.
  destruct (rel_delta_i T M (icnplan_of D ixr T0 cn)) as [a r]. destruct (nonempty a || nonempty r); [| split; [reflexivity | exact Hb]].
  assert (Ei : icn_id (icnplan_of D ixr T0 cn) = Some i) by exact Hi. rewrite Ei. cbn [fst snd]. split; [reflexivity |]. apply iset_id_bnd; assumption.
Qed.

(** After the strata: the next step, clearing the inputs, the outputs. *)
Lemma tail_ag : forall ic T2 Mf mf irs qi qo ps,
  icplan_ok ic -> cp_next (ic_cp ic) = map cnplan_of (ip_next (cp_ip (ic_cp ic))) ->
  tab_ok T2 -> tab_ext (ic_T0 ic) T2 -> iag T2 Mf mf -> ibnd T2 Mf -> rm_wf mf -> keyed mf ->
  (forall cn, In cn (cp_next (ic_cp ic)) -> qi (icn_of (ic_cp ic) (ic_T0 ic) cn) = qo (cn_np cn)) ->
  match (let Mi := iindex (ic_nix ic) Mf in
         let '(T3, M2, ad, rm, ch) := next_step_qi qi T2 Mi (ic_icns ic) Mi in
         let (T4, M3) := iclear_n T3 irs M2 in
         Some (T4, M3, [] ++ ch ++ irs, norm ad, norm ([] ++ rm), norm (flat_map (iget Mf) (ic_outs ic)), Mf)),
        (let m1 := rm_index (ip_nix (cp_ip (ic_cp ic))) mf in
         let '(m2, ad, rm, ch) := next_step_qc qo m1 (cp_next (ic_cp ic)) m1 in
         Some (mk_pst (rm_clear ([] ++ irs) m2) (Some ([] ++ ch ++ irs)), norm ad,
               norm (flat_map (rfacts (ps_map ps)) [] ++ rm), norm (flat_map (rfacts mf) (ip_outs (cp_ip (ic_cp ic)))), mf))
  with
  | Some (T', M', d', ad, rm, outs, Mf'), Some (ps', ad', rm', outs', mf') =>
      tab_ok T' /\ tab_ext (ic_T0 ic) T' /\ iag T' M' (ps_map ps') /\ ibnd T' M' /\ ps_dirty ps' = Some d' /\
      ad = ad' /\ rm = rm' /\ outs = outs' /\ iag T' Mf' mf' /\ ibnd T' Mf'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros ic T2 Mf mf irs qi qo ps [HT0 [Hsp [Hcn [Hnid [Hnix Houts]]]]] Hnx Ht HX HA Hb Wf Kf Hq. cbv zeta.
  assert (HAi : iag T2 (iindex (ic_nix ic) Mf) (rm_index (ip_nix (cp_ip (ic_cp ic))) mf))
    by (apply (iindex_ag T2 Mf mf); [exact Ht | exact HA | exact (tids_ext _ T2 _ _ HX Hnix)]).
  assert (Hbi : ibnd T2 (iindex (ic_nix ic) Mf)) by (apply iindex_bnd; assumption).
  assert (Wi : rm_wf (rm_index (ip_nix (cp_ip (ic_cp ic))) mf)) by (apply rm_wf_index, Wf).
  assert (Ki : keyed (rm_index (ip_nix (cp_ip (ic_cp ic))) mf)) by (apply keyed_index, Kf).
  assert (Hnid' : forall np, In np (ip_next (cp_ip (ic_cp ic))) -> exists i, tid (ic_T0 ic) (np_rel np) = Some i).
  { intros np Hnp. apply (Hnid (cnplan_of np)). rewrite Hnx. apply in_map, Hnp. }
  assert (Hq' : forall np, In np (ip_next (cp_ip (ic_cp ic))) -> qi (icn_of (ic_cp ic) (ic_T0 ic) (cnplan_of np)) = qo np).
  { intros np Hnp. apply (Hq (cnplan_of np)). rewrite Hnx. apply in_map, Hnp. }
  rewrite Hcn.
  pose proof (next_step_qi_ag (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nix (cp_ip (ic_cp ic))) (ic_T0 ic) T2 _ _ _ _ qi qo
                (ip_next (cp_ip (ic_cp ic))) Ht HX HAi Wi Ki HAi Hnid' Hq') as N.
  rewrite <- Hnx in N. fold (icn_of (ic_cp ic) (ic_T0 ic)) in N.
  destruct (next_step_qi qi T2 (iindex (ic_nix ic) Mf) (map (icn_of (ic_cp ic) (ic_T0 ic)) (cp_next (ic_cp ic))) (iindex (ic_nix ic) Mf))
    as [[[[T3 M2] ad] rm] ch] eqn:En.
  destruct (next_step_qc qo (rm_index (ip_nix (cp_ip (ic_cp ic))) mf) (cp_next (ic_cp ic)) (rm_index (ip_nix (cp_ip (ic_cp ic))) mf))
    as [[[m2 ad'] rm'] ch'].
  destruct N as [-> [HA2 [-> [-> ->]]]].
  (* M2 is bounded: the next step only sets entries of ids the table has *)
  assert (Hb2 : ibnd T2 M2).
  { assert (G : forall cns A st, ibnd T2 A -> (forall cn, In cn cns -> exists i, tid (ic_T0 ic) (np_rel (cn_np cn)) = Some i) ->
               fst (fst (fst (fst st))) = T2 -> ibnd T2 (snd (fst (fst (fst st)))) ->
               let r := fold_left (fun st icn => if qi icn then st else next_one_i (iindex (ic_nix ic) Mf) st icn)
                                  (map (icn_of (ic_cp ic) (ic_T0 ic)) cns) st in
               fst (fst (fst (fst r))) = T2 /\ ibnd T2 (snd (fst (fst (fst r))))).
    { intros cns. induction cns as [|cn cns IH]; intros A [[[[Ts As] a1] r1] c1] HbA Hid Hs HbS; cbn [fst snd] in *.
      - split; assumption.
      - cbn [map fold_left]. destruct (qi (icn_of (ic_cp ic) (ic_T0 ic) cn)).
        + apply (IH A); [exact HbA | intros c Hc; apply Hid; right; exact Hc | exact Hs | exact HbS].
        + destruct (Hid cn (or_introl eq_refl)) as [i Hi]. subst Ts.
          assert (Lt : i < it_next T2) by (destruct Ht as [_ Hlt]; apply (Hlt (np_rel (cn_np cn)) i), HX, Hi).
          pose proof (next_one_i_bnd (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nix (cp_ip (ic_cp ic))) (ic_T0 ic) T2
                        (iindex (ic_nix ic) Mf) As a1 r1 c1 cn i HbS Hi Lt) as [E1 B1].
          apply (IH A); [exact HbA | intros c Hc; apply Hid; right; exact Hc | exact E1 | exact B1]. }
    unfold next_step_qi in En.
    pose proof (G (cp_next (ic_cp ic)) (iindex (ic_nix ic) Mf) (T2, iindex (ic_nix ic) Mf, [], [], []) Hbi Hnid eq_refl Hbi) as [_ B].
    rewrite En in B. exact B. }
  pose proof (iclear_n_ag irs T2 M2 m2 Ht HA2 Hb2) as C.
  destruct (iclear_n T2 irs M2) as [T4 M3]. destruct C as [Ht4 [G4 [HA4 Hb4]]].
  destruct (iag_grow T2 T4 Mf mf HA Hb G4) as [HAf Hbf].
  cbn [ps_map ps_dirty app flat_map]. split; [exact Ht4 |]. split; [exact (tab_ext_trans _ _ _ HX (proj1 G4)) |].
  split; [exact HA4 |]. split; [exact Hb4 |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [| split; assumption].
  f_equal. apply (flat_map_iget (ic_T0 ic) T2 Mf mf); assumption.
Qed.

Lemma run_ivm_r_P : forall fuel rd i sps DS D P P' m c c', ivm_enabled = false ->
  run_strata_ivm_r fuel rd i sps DS D P m c = run_strata_ivm_r fuel rd i sps DS D P' m c'.
Proof.
  intros fuel rd i sps. revert i. induction sps as [|[sp prs] sps IH]; intros i DS D P P' m c c' Hoff; [reflexivity |].
  cbn [run_strata_ivm_r]. destruct (NatSet.mem i DS); [| apply IH, Hoff].
  rewrite (stratum_ivm_off fuel sp prs P D m (cdl P m c) Hoff), (stratum_ivm_off fuel sp prs P' D m (cdl P' m c') Hoff).
  destruct (stratum_mp fuel sp prs (rm_clear (sp_heads sp) m)); [apply IH, Hoff | reflexivity].
Qed.

Theorem citick_go_id_ag : forall p ic Po Pg fuel T M ps chd inputs,
  ivm_enabled = false -> icplan_ok ic -> ic_cp ic = cplan_of p -> cp_rd (ic_cp ic) = readers_of (cp_strata (ic_cp ic)) ->
  ps_dirty ps = Some chd -> rm_wf (ps_map ps) -> keyed (ps_map ps) ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M (ps_map ps) -> ibnd T M -> pag T Po Pg ->
  match citick_go_id ic Po fuel T M chd inputs, citick_go_ivm (ic_cp ic) Pg fuel ps inputs with
  | Some (T', M', d', ad, rm, outs, Mf), Some (ps', ad', rm', outs', mf) =>
      tab_ok T' /\ tab_ext (ic_T0 ic) T' /\ iag T' M' (ps_map ps') /\ ibnd T' M' /\ ps_dirty ps' = Some d' /\
      ad = ad' /\ rm = rm' /\ outs = outs' /\ iag T' Mf mf /\ ibnd T' Mf
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros p ic Po Pg fuel T M ps chd inputs Hoff Hok Hcp Hrd Hd Wps Kps Ht Hx HA Hb HP.
  pose proof Hok as [HT0 [Hsp [Hcn [Hnid [Hnix Houts]]]]].
  unfold citick_go_id, citick_go_ivm.
  assert (Hj : junk_of (cp_ip (ic_cp ic)) ps = []) by (unfold junk_of; rewrite Hd; reflexivity).
  rewrite Hj, Hd. cbn [option_map].
  pose proof (iadd_ag inputs T M (ps_map ps) Ht HA) as [Ht1 [Hx1 HA1]].
  pose proof (iadd_grow inputs T M Ht Hb) as [G1 B1].
  destruct (iadd inputs (T, M)) as [T1 M1]. cbn [fst snd] in *.
  set (m := rm_add inputs (ps_map ps)) in *.
  set (D := rs_of (fact_rels inputs ++ chd)).
  assert (Hx1' : tab_ext (ic_T0 ic) T1) by exact (tab_ext_trans _ _ _ Hx Hx1).
  assert (Hpr : sps_compiled (cp_strata (ic_cp ic))) by (rewrite Hcp; exact (plans_of_compiled (ip_strata (iplan_of p)))).
  set (rd := cp_rd (ic_cp ic)) in *. set (sps := cp_strata (ic_cp ic)) in *.
  (* the strata: both branches of the old tick are [run_strata_ivm_r] with strata re-evaluated *)
  assert (Hrun : forall Pr, match Pg with Some P => run_strata_ivm_r fuel rd 0 sps (ds_of rd D) D P m []
                                        | None => run_strata_cp fuel sps (Some D) m end
                            = run_strata_ivm_r fuel rd 0 sps (ds_of rd D) D Pr m []).
  { intros Pr. destruct Pg as [P|].
    - apply run_ivm_r_P, Hoff.
    - rewrite (run_cp_ivm_off fuel sps D Pr m [] Hoff), <- (run_strata_ivm_r_top fuel sps D Pr m []). rewrite <- Hrd. reflexivity. }
  (* the strata's final map is well formed and keyed *)
  assert (WK : forall mf, run_strata_ivm_r fuel rd 0 sps (ds_of rd D) D (RMap.empty rentry) m [] = Some mf -> rm_wf mf /\ keyed mf).
  { intros mf E. rewrite <- (Hrun (RMap.empty rentry)) in E.
    assert (Ec : run_strata_cp fuel (cp_strata (cplan_of p)) (Some D) m = Some mf).
    { rewrite <- Hcp. fold sps. destruct Pg as [P|]; [| exact E].
      rewrite (run_cp_ivm_off fuel sps D P m [] Hoff), <- (run_strata_ivm_r_top fuel sps D P m []). rewrite <- Hrd. exact E. }
    exact (run_keyed fuel (strata p) (Some D) m mf (rm_wf_add inputs (ps_map ps) Wps) (keyed_add inputs (ps_map ps) Wps Kps) Ec). }
  replace (match Pg, Some D with
           | Some P, Some D0 => run_strata_ivm_r fuel rd 0 sps (ds_of rd D0) D0 P m []
           | _, _ => run_strata_cp fuel sps (Some D) m
           end) with (run_strata_ivm_r fuel rd 0 sps (ds_of rd D) D (RMap.empty rentry) m [])
    by (rewrite <- (Hrun (RMap.empty rentry)); destruct Pg; reflexivity).
  pose proof (irun_ag (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) rd fuel sps (ic_isps ic) Hoff Hsp Hpr
                0 (ds_of rd D) D (RMap.empty rentry) T1 M1 m [] (rm_wf_add inputs (ps_map ps) Wps) (keyed_add inputs (ps_map ps) Wps Kps)
                Ht1 Hx1' HA1) as R.
  pose proof (irun_grow (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) rd fuel sps (ic_isps ic) Hsp
                0 (ds_of rd D) T1 M1 Ht1 Hx1' B1) as RG.
  destruct (irun fuel 0 (ic_isps ic) (ds_of rd D) T1 M1) as [[T2 Mf]|];
    destruct (run_strata_ivm_r fuel rd 0 sps (ds_of rd D) D (RMap.empty rentry) m []) as [mf|] eqn:Er; try contradiction; [| exact I].
  destruct R as [Ht2 [Hx2 HA2]]. destruct RG as [_ [G2 B2]].
  destruct (WK mf eq_refl) as [Wf Kf].
  assert (HX2 : tab_ext (ic_T0 ic) T2) by exact (tab_ext_trans _ _ _ Hx1' Hx2).
  assert (Hnx : cp_next (ic_cp ic) = map cnplan_of (ip_next (cp_ip (ic_cp ic)))) by (rewrite Hcp; reflexivity).
  apply tail_ag; try assumption.
  intros cn Hcn'. destruct Po as [P|]; destruct Pg as [Pr|]; cbn [pag] in HP; try contradiction.
  - unfold nskip. rewrite Hd. destruct HP as [HPa HPb].
    destruct (iag_grow T T1 P Pr HPa HPb G1) as [HPa1 HPb1]. destruct (iag_grow T1 T2 P Pr HPa1 HPb1 G2) as [HPa2 _].
    apply (skip_qi_eq _ _ (ic_T0 ic) T2 P Pr Mf mf chd cn HX2 HPa2 HA2).
  - reflexivity.
Qed.

(** ** From a relation map to an [imap] *)

Definition add_vstr (g : rmap) (kv : value * rentry) : rmap :=
  match fst kv with VStr r => RMap.add (VStr r) (snd kv) g | _ => g end.

Definition iconv_step (st : itab * imap) (kv : value * rentry) : itab * imap :=
  match fst kv with VStr r => iset (fst st) (snd st) r (snd kv) | _ => st end.

(** The entries of [m], each under its relation's id (fresh ids for
    relations [T] does not have). *)
Definition iconv (T : itab) (M : imap) (m : rmap) : itab * imap := fold_left iconv_step (RMap.elements m) (T, M).

Lemma iconv_fold_ag : forall l T M g, tab_ok T -> iag T M g -> ibnd T M ->
  let (T', M') := fold_left iconv_step l (T, M) in
  tab_ok T' /\ tab_grow T T' /\ iag T' M' (fold_left add_vstr l g) /\ ibnd T' M'.
Proof.
  induction l as [|[k e] l IH]; intros T M g Ht HA Hb.
  - cbn. split; [exact Ht |]. split; [apply tab_grow_refl |]. split; assumption.
  - cbn [fold_left]. unfold iconv_step at 2, add_vstr at 2. cbn [fst snd].
    destruct k; try apply IH; try assumption.
    destruct (iset_ag T M g s e Ht HA) as [Ht1 [_ HA1]]. destruct (iset_grow T M s e Ht Hb) as [G1 B1].
    destruct (iset T M s e) as [T1 M1]. cbn [fst snd] in *.
    pose proof (IH T1 M1 (RMap.add (VStr s) e g) Ht1 HA1 B1) as R.
    destruct (fold_left iconv_step l (T1, M1)) as [T' M']. destruct R as [Ht' [G2 [HA' B']]].
    split; [exact Ht' |]. split; [exact (tab_grow_trans _ _ _ Ht1 G1 G2) |]. split; assumption.
Qed.

Lemma fold_add_vstr_find : forall l g r, NoDupA (RMap.eq_key (elt:=rentry)) l ->
  RMap.find (VStr r) (fold_left add_vstr l g) =
  match findA (RMapF.eqb (VStr r)) l with Some e => Some e | None => RMap.find (VStr r) g end.
Proof.
  assert (Hnone : forall (l : list (value * rentry)) k e, ~ InA (RMap.eq_key (elt:=rentry)) (k, e) l ->
                    findA (RMapF.eqb k) l = None).
  { intros l0. induction l0 as [|[k' e'] l0 IH0]; intros k e Hk; [reflexivity |]. cbn [findA fst].
    unfold RMapF.eqb at 1. destruct (RMap.E.eq_dec k k') as [Q|Q].
    - exfalso. apply Hk. left. unfold RMap.eq_key. cbn [fst]. exact Q.
    - apply (IH0 k e). intros C. apply Hk. right. exact C. }
  induction l as [|[k e] l IH]; intros g r Hn; [reflexivity |]. inversion Hn as [|kv l' Hk Hn']; subst.
  cbn [fold_left findA fst snd]. rewrite IH by exact Hn'.
  unfold RMapF.eqb at 2. destruct (RMap.E.eq_dec (VStr r) k) as [Q|Q].
  - unfold RMap.E.eq, RelKeyOTF.eq in Q. subst k.
    rewrite (Hnone l (VStr r) e Hk). unfold add_vstr. cbn [fst snd]. apply RMapF.add_eq_o. reflexivity.
  - destruct (findA (RMapF.eqb (VStr r)) l); [reflexivity |]. unfold add_vstr. cbn [fst snd].
    destruct k; try reflexivity. apply RMapF.add_neq_o. intros C. apply Q. symmetry. exact C.
Qed.

Lemma iconv_ag : forall T M m, tab_ok T -> iag T M (RMap.empty rentry) -> ibnd T M ->
  let (T', M') := iconv T M m in tab_ok T' /\ tab_grow T T' /\ iag T' M' m /\ ibnd T' M'.
Proof.
  intros T M m Ht HA Hb. unfold iconv.
  pose proof (iconv_fold_ag (RMap.elements m) T M (RMap.empty rentry) Ht HA Hb) as R.
  destruct (fold_left iconv_step (RMap.elements m) (T, M)) as [T' M']. destruct R as [Ht' [G [[H1 H2] B]]].
  assert (F : forall r, RMap.find (VStr r) (fold_left add_vstr (RMap.elements m) (RMap.empty rentry)) = RMap.find (VStr r) m).
  { intros r. rewrite fold_add_vstr_find by apply RMap.elements_3w. rewrite (RMapF.elements_o m (VStr r)).
    destruct (findA (RMapF.eqb (VStr r)) (RMap.elements m)); [reflexivity | apply RMapF.empty_o]. }
  split; [exact Ht' |]. split; [exact G |]. split; [split |]; [| | exact B].
  - intros r i Hi. rewrite <- F. apply H1, Hi.
  - intros r Hr. rewrite <- F. apply H2, Hr.
Qed.

Lemma iag_empty : forall T, iag T (NMap.empty rentry) (RMap.empty rentry).
Proof. intros T. split; intros; rewrite ?NMapF.empty_o, ?RMapF.empty_o; reflexivity. Qed.

Lemma ibnd_empty : forall T, ibnd T (NMap.empty rentry).
Proof. intros T i e H. rewrite NMapF.empty_o in H. discriminate. Qed.
