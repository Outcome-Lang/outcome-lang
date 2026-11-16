(** * Shared state: a server's relation, replicated to its clients.

    A server declares [share cell.], and a client [shared cell(x: int, ...)].
    The platform sends a client every [cell] fact when it connects
    ([snapshot_texts]), and after each tick what changed ([sync_texts]): one
    message per fact removed ([-cell ...]) or added ([+cell ...]), in the
    verified wire format. The client applies them to its copy ([apply_text]).

    Main results:
    - [replica_correct]: a client that receives those messages in order holds
      exactly the server's current [cell] facts, for any well-formed program
      ([wf_prog]), any well-typed starting state (every reachable one is:
      [reach_ev_typed]) and any sequence of events. It needs no properties.
    - [scoped_correct]: the same for a copy shared by scope.
    - [replica_props], [scoped_props]: every fact of the copy satisfies the
      server's proved properties of [cell]; these do need the program's
      properties checked ([props_ok]) and its initial facts to satisfy them.
    - [import_sound]: a property the client states of [cell] that the
      compiler derived from the server's ([rule_props_ok] on [import_rule])
      holds of every fact of the copy too. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted SetoidList.
From OC Require Import Types Expr Rules Safety Semantics Termination Props Protocol Platform.
Import ListNotations.
Open Scope list_scope.

Definition add_name (r : rel) : string := String.append "+" r.
Definition del_name (r : rel) : string := String.append "-" r.

Definition rows_of (r : rel) (d : db) : db := filter (fun f => String.eqb (fst f) r) d.

Definition fact_in (f : fact) (d : db) : bool := existsb (fact_eqb f) d.

Lemma fact_in_iff : forall f d, fact_in f d = true <-> In f d.
Proof.
  unfold fact_in, fact_eqb. intros f d. rewrite existsb_exists. split.
  - intros [g [Hg E]]. destruct (fact_eq_dec f g); [subst; exact Hg | discriminate].
  - intros H. exists f. split; [exact H |]. destruct (fact_eq_dec f f); congruence.
Qed.

(** What changed: facts of [r] that left, and facts that came. [fresh] finds
    the candidates in one pass over sorted states; the exact test keeps only
    true changes, so the result does not depend on sortedness. *)
Definition removed (r : rel) (old new : db) : db :=
  filter (fun f => negb (fact_in f new)) (fresh (rows_of r old) (rows_of r new)).

Definition added (r : rel) (old new : db) : db :=
  filter (fun f => negb (fact_in f old)) (fresh (rows_of r new) (rows_of r old)).

Definition snapshot_texts (r : rel) (st : db) : list string :=
  map (fun f => encode (add_name r) (snd f)) (rows_of r st).

Definition sync_texts (r : rel) (old new : db) : list string :=
  map (fun f => encode (del_name r) (snd f)) (removed r old new)
  ++ map (fun f => encode (add_name r) (snd f)) (added r old new).

(** ** The client's copy *)

Definition vals_in (vs : list value) (rho : list (list value)) : bool := existsb (vals_eqb vs) rho.

Definition apply_text (r : rel) (ts : list ty) (rho : list (list value)) (t : string) : list (list value) :=
  match decode [(add_name r, ts); (del_name r, ts)] t with
  | Some (n, vs) =>
      if String.eqb n (add_name r) then (if vals_in vs rho then rho else vs :: rho)
      else filter (fun w => negb (vals_eqb w vs)) rho
  | None => rho
  end.

Definition replica (r : rel) (ts : list ty) (texts : list string) : list (list value) :=
  fold_left (apply_text r ts) texts [].

(** ** Correctness *)

Lemma rows_of_iff : forall r d f, In f (rows_of r d) <-> In f d /\ fst f = r.
Proof.
  intros r d [r' vs]. unfold rows_of. rewrite filter_In. simpl. split.
  - intros [H E]. apply String.eqb_eq in E. auto.
  - intros [H ->]. rewrite String.eqb_refl. auto.
Qed.

Lemma vals_in_iff : forall vs rho, vals_in vs rho = true <-> In vs rho.
Proof.
  unfold vals_in. intros vs rho. rewrite existsb_exists. split.
  - intros [w [Hw E]]. apply vals_eqb_iff in E. subst. exact Hw.
  - intros H. exists vs. split; [exact H | apply vals_eqb_iff; reflexivity].
Qed.

Lemma add_del_differ : forall r, String.eqb (del_name r) (add_name r) = false.
Proof. intros r. reflexivity. Qed.

(** The server's facts of [r] decode back exactly. *)
Definition wire_ok (r : rel) (ts : list ty) : bool :=
  forallb wire_ty ts && name_ok (add_name r) && name_ok (del_name r).

Lemma decode_add : forall r ts vs, wire_ok r ts = true -> check_values vs ts = true ->
  decode [(add_name r, ts); (del_name r, ts)] (encode (add_name r) vs) = Some (add_name r, vs).
Proof.
  intros r ts vs Hw Hv. unfold wire_ok in Hw. apply andb_true_iff in Hw as [Hw Hd].
  apply andb_true_iff in Hw as [Hw Ha].
  apply (decode_encode _ _ ts); auto. cbn [lookup]. rewrite String.eqb_refl. reflexivity.
Qed.

Lemma decode_del : forall r ts vs, wire_ok r ts = true -> check_values vs ts = true ->
  decode [(add_name r, ts); (del_name r, ts)] (encode (del_name r) vs) = Some (del_name r, vs).
Proof.
  intros r ts vs Hw Hv. unfold wire_ok in Hw. apply andb_true_iff in Hw as [Hw Hd].
  apply andb_true_iff in Hw as [Hw Ha].
  apply (decode_encode _ _ ts); auto. cbn [lookup]. rewrite add_del_differ, String.eqb_refl. reflexivity.
Qed.

(** Facts of [r] in a state, typed by [r]'s columns. *)
Definition rows_typed (r : rel) (ts : list ty) (d : db) : Prop :=
  forall vs, In (r, vs) d -> check_values vs ts = true.

Lemma apply_adds : forall r ts rows rho, wire_ok r ts = true ->
  Forall (fun vs => check_values vs ts = true) rows ->
  forall vs, In vs (fold_left (apply_text r ts) (map (encode (add_name r)) rows) rho) <->
             In vs rho \/ In vs rows.
Proof.
  intros r ts rows. induction rows as [|w rows IH]; intros rho Hw Hf vs; simpl; [tauto |].
  inversion Hf as [|w' rows' Hw0 Hrows]; subst.
  rewrite IH by auto. unfold apply_text. rewrite decode_add by auto. rewrite String.eqb_refl.
  destruct (vals_in w rho) eqn:E.
  - apply vals_in_iff in E. split; [tauto |]. intros [H | [<- | H]]; auto.
  - simpl. tauto.
Qed.

Lemma apply_dels : forall r ts rows rho, wire_ok r ts = true ->
  Forall (fun vs => check_values vs ts = true) rows ->
  forall vs, In vs (fold_left (apply_text r ts) (map (encode (del_name r)) rows) rho) <->
             In vs rho /\ ~ In vs rows.
Proof.
  intros r ts rows. induction rows as [|w rows IH]; intros rho Hw Hf vs; simpl; [tauto |].
  inversion Hf as [|w' rows' Hw0 Hrows]; subst.
  rewrite IH by auto. unfold apply_text. rewrite decode_del by auto.
  rewrite add_del_differ. rewrite filter_In.
  split.
  - intros [[H Hn] Hr]. apply negb_true_iff in Hn.
    split; [exact H |]. intros [<- | Hin]; [| contradiction].
    rewrite (proj2 (vals_eqb_iff w w) eq_refl) in Hn. discriminate.
  - intros [H Hn]. split; [split; [exact H |] | tauto].
    apply negb_true_iff. destruct (vals_eqb vs w) eqn:E; auto.
    apply vals_eqb_iff in E. subst. exfalso. apply Hn. left. reflexivity.
Qed.

Lemma map_encode : forall n (d : db),
  map (fun f => encode n (snd f)) d = map (encode n) (map snd d).
Proof. intros n d. rewrite map_map. reflexivity. Qed.

Lemma rows_typed_forall : forall r ts d (sel : db),
  rows_typed r ts d -> (forall f, In f sel -> In f d /\ fst f = r) ->
  Forall (fun vs => check_values vs ts = true) (map snd sel).
Proof.
  intros r ts d sel Ht Hs. apply Forall_forall. intros vs Hin.
  apply in_map_iff in Hin as [[r' vs'] [Heq Hin]]. simpl in Heq. subst vs'.
  destruct (Hs _ Hin) as [Hd Hr]. simpl in Hr. subst r'. apply Ht, Hd.
Qed.

Lemma in_snd_rows : forall r (sel : db) vs, (forall f, In f sel -> fst f = r) ->
  (In vs (map snd sel) <-> In (r, vs) sel).
Proof.
  intros r sel vs Hs. rewrite in_map_iff. split.
  - intros [[r' vs'] [Heq Hin]]. simpl in Heq. subst vs'. rewrite <- (Hs _ Hin). exact Hin.
  - intros H. exists (r, vs). auto.
Qed.

(** One tick's messages take a copy of the old facts to a copy of the new. *)
Theorem sync_correct : forall r ts old new rho, wire_ok r ts = true ->
  rows_typed r ts old -> rows_typed r ts new ->
  (forall vs, In vs rho <-> In (r, vs) old) ->
  forall vs, In vs (fold_left (apply_text r ts) (sync_texts r old new) rho) <-> In (r, vs) new.
Proof.
  intros r ts old new rho Hw Hto Htn Hrho vs. unfold sync_texts.
  rewrite fold_left_app, !map_encode.
  assert (Hrem : forall f, In f (removed r old new) <-> In f old /\ fst f = r /\ ~ In f new).
  { intros f. unfold removed. rewrite filter_In, negb_true_iff. split.
    - intros [H Hn]. apply fresh_incl, rows_of_iff in H as [H Hr]. split; [exact H |]. split; [exact Hr |].
      intros Hin. apply fact_in_iff in Hin. congruence.
    - intros [H [Hr Hn]]. split.
      + apply fresh_complete; [apply rows_of_iff; auto |]. intros Hin. apply rows_of_iff in Hin. tauto.
      + destruct (fact_in f new) eqn:E; auto. apply fact_in_iff in E. contradiction. }
  assert (Hadd : forall f, In f (added r old new) <-> In f new /\ fst f = r /\ ~ In f old).
  { intros f. unfold added. rewrite filter_In, negb_true_iff. split.
    - intros [H Hn]. apply fresh_incl, rows_of_iff in H as [H Hr]. split; [exact H |]. split; [exact Hr |].
      intros Hin. apply fact_in_iff in Hin. congruence.
    - intros [H [Hr Hn]]. split.
      + apply fresh_complete; [apply rows_of_iff; auto |]. intros Hin. apply rows_of_iff in Hin. tauto.
      + destruct (fact_in f old) eqn:E; auto. apply fact_in_iff in E. contradiction. }
  assert (Fr : Forall (fun vs => check_values vs ts = true) (map snd (removed r old new)))
    by (eapply rows_typed_forall; [exact Hto | intros f Hf; apply Hrem in Hf; tauto]).
  assert (Fa : Forall (fun vs => check_values vs ts = true) (map snd (added r old new)))
    by (eapply rows_typed_forall; [exact Htn | intros f Hf; apply Hadd in Hf; tauto]).
  rewrite (apply_adds _ _ _ _ Hw Fa), (apply_dels _ _ _ _ Hw Fr), Hrho.
  rewrite (in_snd_rows r) by (intros f Hf; apply Hrem in Hf; tauto).
  rewrite (in_snd_rows r) by (intros f Hf; apply Hadd in Hf; tauto).
  rewrite Hrem, Hadd. simpl.
  destruct (In_dec fact_eq_dec (r, vs) new) as [Hn | Hn];
    destruct (In_dec fact_eq_dec (r, vs) old) as [Ho | Ho]; tauto.
Qed.

Theorem snapshot_correct : forall r ts st, wire_ok r ts = true -> rows_typed r ts st ->
  forall vs, In vs (replica r ts (snapshot_texts r st)) <-> In (r, vs) st.
Proof.
  intros r ts st Hw Ht vs. unfold replica, snapshot_texts. rewrite map_encode.
  rewrite (apply_adds _ _ _ _ Hw).
  - rewrite (in_snd_rows r) by (intros f Hf; apply rows_of_iff in Hf; tauto).
    rewrite rows_of_iff. simpl. tauto.
  - eapply rows_typed_forall; [exact Ht | intros f Hf; apply rows_of_iff in Hf; tauto].
Qed.

(** ** Whole runs *)

(** The messages a client connected at state [st] receives while the server
    handles [evs], one event per tick, and the state the server ends in. *)
Fixpoint client_texts (r : rel) (fuel : nat) (p : prog) (S : schema)
    (st : db) (evs : list event) : option (db * list string) :=
  match evs with
  | [] => Some (st, [])
  | ev :: evs' =>
      match tick fuel p st (inputs_of (decls p) S ev) with
      | Some (st', _) =>
          match client_texts r fuel p S st' evs' with
          | Some (stn, ts) => Some (stn, (sync_texts r st st' ++ ts)%list)
          | None => None
          end
      | None => None
      end
  end.

Lemma rows_typed_db : forall D r ts d, cols D r = Some ts -> db_ok D d -> rows_typed r ts d.
Proof.
  intros D r ts d Hc Hd vs Hin. destruct (Hd _ Hin) as [ts' [Hc' Hv]]. simpl in Hc'.
  rewrite Hc in Hc'. inversion Hc'; subst. exact Hv.
Qed.

(** Ticks keep a state well typed ([Safety.tick_sound]), so every state
    reachable from well-typed initial facts is well typed. This is all the
    replication theorems need of the server: no properties, contracts or
    invariants. *)
Lemma reach_ev_typed : forall fuel p S init st,
  wf_prog p = true -> db_ok (decls p) init -> reach_ev fuel p S init st -> db_ok (decls p) st.
Proof.
  intros fuel p S init st Hwf Hdb Hr. induction Hr as [| st ev st' out Hr IH Ht]; [exact Hdb |].
  exact (proj1 (tick_sound fuel p st _ st' out Hwf IH (inputs_db_ok _ S ev) Ht)).
Qed.

(** A client that connects while the server is in any well-typed state
    [st0] (every reachable one is: [reach_ev_typed]), and then receives, in
    order, every message the server sends it, holds exactly the server's
    facts of [r] at every point. This holds for every well-formed program:
    it needs no properties of the server. *)
Theorem replica_correct : forall fuel p S st0 r ts evs stn texts,
  wf_prog p = true -> db_ok (decls p) st0 ->
  cols (decls p) r = Some ts -> wire_ok r ts = true ->
  client_texts r fuel p S st0 evs = Some (stn, texts) ->
  forall vs, In vs (replica r ts (snapshot_texts r st0 ++ texts)) <-> In (r, vs) stn.
Proof.
  intros fuel p S st0 r ts evs stn texts Hwf Hst0 Hc Hw Hct.
  unfold replica. rewrite fold_left_app.
  assert (Hgen : forall evs st texts rho, db_ok (decls p) st ->
            client_texts r fuel p S st evs = Some (stn, texts) ->
            (forall vs, In vs rho <-> In (r, vs) st) ->
            forall vs, In vs (fold_left (apply_text r ts) texts rho) <-> In (r, vs) stn).
  { induction evs0 as [|ev evs' IH]; intros st texts0 rho Hst Hct0 Hrho vs; simpl in Hct0.
    - inversion Hct0; subst. simpl. apply Hrho.
    - destruct (tick fuel p st (inputs_of (decls p) S ev)) as [[st' out]|] eqn:Ht; try discriminate.
      destruct (client_texts r fuel p S st' evs') as [[stn' ts']|] eqn:Hrest; try discriminate.
      inversion Hct0; subst stn' texts0. rewrite fold_left_app.
      pose proof (proj1 (tick_sound fuel p st _ st' out Hwf Hst (inputs_db_ok _ S ev) Ht)) as Hst'.
      eapply IH; [exact Hst' | exact Hrest |].
      apply sync_correct; auto; eapply rows_typed_db; eauto. }
  apply (Hgen evs st0 texts); [exact Hst0 | exact Hct |].
  apply snapshot_correct; [exact Hw | eapply rows_typed_db; eauto].
Qed.

(** Every fact of the copy satisfies what the server proves of [r]. *)
Theorem replica_props : forall fuel p S U init st0 r ts evs stn texts,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach_ev fuel p S init st0 -> cols (decls p) r = Some ts -> wire_ok r ts = true ->
  client_texts r fuel p S st0 evs = Some (stn, texts) ->
  forall vs, In vs (replica r ts (snapshot_texts r st0 ++ texts)) -> inv_fact I (in_db stn) (r, vs).
Proof.
  intros fuel p S U init st0 r ts evs stn texts I Hwf Hok HU Hdb Hinit Hr Hc Hw Hct vs Hin.
  apply (replica_correct fuel p S st0 r ts evs stn texts Hwf
           (proj1 (reach_ev_props fuel p S U init st0 Hwf Hok HU Hdb Hinit Hr)) Hc Hw Hct) in Hin.
  assert (Hrn : reach_ev fuel p S init stn).
  { clear Hin. revert st0 texts Hr Hct. induction evs as [|ev evs IH]; intros st0 texts Hr Hct; simpl in Hct.
    - inversion Hct; subst. exact Hr.
    - destruct (tick fuel p st0 (inputs_of (decls p) S ev)) as [[st' out]|] eqn:Ht; try discriminate.
      destruct (client_texts r fuel p S st' evs) as [[stn' ts']|] eqn:Hrest; try discriminate.
      inversion Hct; subst. eapply IH; [eapply rev_step; eauto | exact Hrest]. }
  exact (proj2 (reach_ev_props fuel p S U init stn Hwf Hok HU Hdb Hinit Hrn) _ Hin).
Qed.

(** ** The copy as a set

    [apply_text] looks a row up in the copy, and removes one, by a pass over
    it: filling a copy of [n] rows one message at a time costs [n^2] steps.
    The browser (ol.js) keeps its copy as a set of facts of [r] instead
    ([FactSet], a red-black tree): [apply_set] takes it, message by message,
    to the same rows as [apply_text] ([apply_set_spec], [replica_set_spec]),
    in [log n] steps each; and [FactSet.elements] lists them strictly sorted
    ([set_rows]), as a tick takes its facts, with no sort. *)

Definition apply_set (r : rel) (ts : list ty) (s : FactSet.t) (t : string) : FactSet.t :=
  match decode [(add_name r, ts); (del_name r, ts)] t with
  | Some (n, vs) => if String.eqb n (add_name r) then FactSet.add (r, vs) s else FactSet.remove (r, vs) s
  | None => s
  end.

Definition replica_set (r : rel) (ts : list ty) (texts : list string) : FactSet.t :=
  fold_left (apply_set r ts) texts FactSet.empty.

(** A set stands for a copy when it holds just the copy's rows, as facts of [r]. *)
Definition set_copy (r : rel) (s : FactSet.t) (rho : list (list value)) : Prop :=
  forall f, FactSet.In f s <-> fst f = r /\ In (snd f) rho.

Theorem apply_set_spec : forall r ts s rho t,
  set_copy r s rho -> set_copy r (apply_set r ts s t) (apply_text r ts rho t).
Proof.
  intros r ts s rho t H [r' vs]. unfold apply_set, apply_text. cbn [fst snd].
  destruct (decode [(add_name r, ts); (del_name r, ts)] t) as [[n ws]|]; [| apply (H (r', vs))].
  destruct (String.eqb n (add_name r)).
  - rewrite FactSet.add_spec. change ((r', vs) = (r, ws) \/ FactSet.In (r', vs) s <-> r' = r /\ In vs (if vals_in ws rho then rho else ws :: rho)).
    rewrite (H (r', vs)). cbn [fst snd]. destruct (vals_in ws rho) eqn:E.
    + apply vals_in_iff in E. split; [| tauto].
      intros [Heq | Hin]; [injection Heq as -> ->; auto | exact Hin].
    + cbn [In]. split.
      * intros [Heq | [-> Hin]]; [injection Heq as -> ->; auto | auto].
      * intros [-> [-> | Hin]]; auto.
  - rewrite FactSet.remove_spec. change (FactSet.In (r', vs) s /\ (r', vs) <> (r, ws) <-> r' = r /\ In vs (filter (fun w => negb (vals_eqb w ws)) rho)).
    rewrite (H (r', vs)), filter_In. cbn [fst snd]. rewrite Bool.negb_true_iff. split.
    + intros [[-> Hin] Hne]. split; [reflexivity |]. split; [exact Hin |].
      destruct (vals_eqb vs ws) eqn:E; [| reflexivity]. exfalso. apply Hne. apply vals_eqb_iff in E. rewrite E. reflexivity.
    + intros [-> [Hin Hne]]. split; [auto |]. intros Heq. apply (f_equal snd) in Heq. cbn [snd] in Heq. subst ws.
      rewrite (proj2 (vals_eqb_iff vs vs) eq_refl) in Hne. discriminate.
Qed.

Theorem replica_set_spec : forall r ts texts, set_copy r (replica_set r ts texts) (replica r ts texts).
Proof.
  intros r ts texts. unfold replica_set, replica.
  assert (G : forall texts s rho, set_copy r s rho ->
            set_copy r (fold_left (apply_set r ts) texts s) (fold_left (apply_text r ts) texts rho)).
  { induction texts0 as [|t texts0 IH]; intros s rho H; [exact H |]. apply IH, apply_set_spec, H. }
  apply G. intros f. split; [intros Hf; exfalso; exact (FactSet.empty_spec Hf) | intros [_ []]].
Qed.

(** The facts of a set that stands for a copy: the copy's rows, as facts of
    [r], strictly sorted. *)
Theorem set_rows : forall r s rho, set_copy r s rho ->
  (forall f, In f (FactSet.elements s) <-> fst f = r /\ In (snd f) rho) /\ StronglySorted flt (FactSet.elements s).
Proof.
  intros r s rho H. split.
  - intros f. rewrite <- (H f), <- FactSet.elements_spec1, InA_alt. split.
    + intros Hf. exists f. split; [reflexivity | exact Hf].
    + intros [y [E Hy]]. change (f = y) in E. subst y. exact Hy.
  - apply Sorted_StronglySorted; [intros a b c; apply flt_trans | apply FactSet.elements_spec2].
Qed.

(** So a client that fills its copy as a set, from the messages of
    [replica_correct], holds exactly the server's facts of [r]. *)
Corollary replica_set_correct : forall fuel p S st0 r ts evs stn texts,
  wf_prog p = true -> db_ok (decls p) st0 ->
  cols (decls p) r = Some ts -> wire_ok r ts = true ->
  client_texts r fuel p S st0 evs = Some (stn, texts) ->
  forall f, In f (FactSet.elements (replica_set r ts (snapshot_texts r st0 ++ texts))) <-> In f stn /\ fst f = r.
Proof.
  intros fuel p S st0 r ts evs stn texts Hwf Hst0 Hc Hw Hct [r' vs].
  rewrite (proj1 (set_rows r _ _ (replica_set_spec r ts (snapshot_texts r st0 ++ texts)))). cbn [fst snd].
  rewrite (replica_correct fuel p S st0 r ts evs stn texts Hwf Hst0 Hc Hw Hct vs).
  split; [intros [-> H]; auto | intros [H ->]; auto].
Qed.

(** ** Shared by scope

    [share player to viewer by lobby.]: connection [c] is sent only the
    [player] facts whose column [i] ([lobby]) holds a value [x] with a fact
    [viewer(c, x)] in the server's state. Its copy is then exactly that slice
    of the server's facts ([scoped_correct]), recomputed after every tick: a
    connection that starts or stops viewing a lobby is sent the facts that
    came into or left its view, by the same messages as above. *)

Definition scope_vals (v : rel) (c : Z) (st : db) : list value :=
  flat_map (fun f => match f with
                     | (v', [VInt c'; x]) => if String.eqb v' v && Z.eqb c' c then [x] else []
                     | _ => []
                     end) st.

Definition sees_in (xs : list value) (i : nat) (vs : list value) : bool :=
  match nth_error vs i with
  | Some x => existsb (value_eqb x) xs
  | None => false
  end.

Definition scoped (r v : rel) (i : nat) (c : Z) (st : db) : db :=
  let xs := scope_vals v c st in
  filter (fun f => sees_in xs i (snd f)) (rows_of r st).

(** The view, stated without the computation: [c] sees [vs] when [vs]'s
    column [i] is some [x] with [viewer(c, x)]. *)
Definition sees (v : rel) (i : nat) (c : Z) (st : db) (vs : list value) : Prop :=
  exists x, nth_error vs i = Some x /\ In (v, [VInt c; x]) st.

Lemma scope_vals_iff : forall v c st x, In x (scope_vals v c st) <-> In (v, [VInt c; x]) st.
Proof.
  intros v c st x. unfold scope_vals. rewrite in_flat_map. split.
  - intros [[v' vs] [Hin Hx]].
    destruct vs as [|y vs]; [contradiction |]. destruct y; try contradiction.
    destruct vs as [|x' vs]; [contradiction |]. destruct vs; [| contradiction].
    destruct (String.eqb v' v && Z.eqb z c) eqn:E; [| contradiction].
    apply andb_true_iff in E as [E1 E2]. apply String.eqb_eq in E1. apply Z.eqb_eq in E2.
    subst. destruct Hx as [<- | []]. exact Hin.
  - intros H. exists (v, [VInt c; x]). split; [exact H |].
    rewrite String.eqb_refl, Z.eqb_refl. left. reflexivity.
Qed.

Lemma scoped_iff : forall r v i c st vs,
  In (r, vs) (scoped r v i c st) <-> In (r, vs) st /\ sees v i c st vs.
Proof.
  intros r v i c st vs. unfold scoped, sees, sees_in. rewrite filter_In, rows_of_iff. simpl. split.
  - intros [[H _] E]. split; [exact H |].
    destruct (nth_error vs i) as [x|]; [| discriminate].
    apply existsb_exists in E as [y [Hy E]]. apply value_eqb_eq in E. subst y.
    exists x. split; [reflexivity | apply scope_vals_iff, Hy].
  - intros [H [x [Hx Hv]]]. split; [split; [exact H | reflexivity] |].
    rewrite Hx. apply existsb_exists. exists x. split; [apply scope_vals_iff, Hv |].
    unfold value_eqb. destruct (value_eq_dec x x); congruence.
Qed.

Lemma scoped_rel : forall r v i c st f, In f (scoped r v i c st) -> fst f = r.
Proof.
  intros r v i c st f H. unfold scoped in H. apply filter_In in H as [H _].
  apply rows_of_iff in H. tauto.
Qed.

Lemma scoped_typed : forall r v i c ts st, rows_typed r ts st -> rows_typed r ts (scoped r v i c st).
Proof.
  intros r v i c ts st Ht vs H. apply Ht. apply scoped_iff in H. tauto.
Qed.

(** The messages connection [c] receives while the server handles [evs]. *)
Fixpoint scoped_texts (r v : rel) (i : nat) (c : Z) (fuel : nat) (p : prog)
    (S : schema) (st : db) (evs : list event) : option (db * list string) :=
  match evs with
  | [] => Some (st, [])
  | ev :: evs' =>
      match tick fuel p st (inputs_of (decls p) S ev) with
      | Some (st', _) =>
          match scoped_texts r v i c fuel p S st' evs' with
          | Some (stn, ts) => Some (stn, (sync_texts r (scoped r v i c st) (scoped r v i c st') ++ ts)%list)
          | None => None
          end
      | None => None
      end
  end.

Lemma scoped_texts_reach : forall r v i c fuel p S init evs st stn texts,
  reach_ev fuel p S init st -> scoped_texts r v i c fuel p S st evs = Some (stn, texts) ->
  reach_ev fuel p S init stn.
Proof.
  intros r v i c fuel p S init evs. induction evs as [|ev evs IH]; intros st stn texts Hr Hct; simpl in Hct.
  - inversion Hct; subst. exact Hr.
  - destruct (tick fuel p st (inputs_of (decls p) S ev)) as [[st' out]|] eqn:Ht; try discriminate.
    destruct (scoped_texts r v i c fuel p S st' evs) as [[stn' ts']|] eqn:Hrest; try discriminate.
    inversion Hct; subst. eapply IH; [eapply rev_step; eauto | exact Hrest].
Qed.

(** A connection that receives, in order, the snapshot of its view and then
    every message the server sends it, holds exactly its view of the server's
    current facts of [r]. Like [replica_correct], for every well-formed
    program and well-typed starting state. *)
Theorem scoped_correct : forall fuel p S st0 r v i c ts evs stn texts,
  wf_prog p = true -> db_ok (decls p) st0 ->
  cols (decls p) r = Some ts -> wire_ok r ts = true ->
  scoped_texts r v i c fuel p S st0 evs = Some (stn, texts) ->
  forall vs, In vs (replica r ts (snapshot_texts r (scoped r v i c st0) ++ texts)) <->
             In (r, vs) stn /\ sees v i c stn vs.
Proof.
  intros fuel p S st0 r v i c ts evs stn texts Hwf Hst0 Hc Hw Hct.
  unfold replica. rewrite fold_left_app.
  assert (Hgen : forall evs st texts rho, db_ok (decls p) st ->
            scoped_texts r v i c fuel p S st evs = Some (stn, texts) ->
            (forall vs, In vs rho <-> In (r, vs) (scoped r v i c st)) ->
            forall vs, In vs (fold_left (apply_text r ts) texts rho) <-> In (r, vs) (scoped r v i c stn)).
  { induction evs0 as [|ev evs' IH]; intros st texts0 rho Hst Hct0 Hrho vs; simpl in Hct0.
    - inversion Hct0; subst. simpl. apply Hrho.
    - destruct (tick fuel p st (inputs_of (decls p) S ev)) as [[st' out]|] eqn:Ht; try discriminate.
      destruct (scoped_texts r v i c fuel p S st' evs') as [[stn' ts']|] eqn:Hrest; try discriminate.
      inversion Hct0; subst stn' texts0. rewrite fold_left_app.
      pose proof (proj1 (tick_sound fuel p st _ st' out Hwf Hst (inputs_db_ok _ S ev) Ht)) as Hst'.
      eapply IH; [exact Hst' | exact Hrest |].
      apply sync_correct; auto; apply scoped_typed; eapply rows_typed_db; eauto. }
  intros vs. rewrite <- scoped_iff.
  apply (Hgen evs st0 texts); [exact Hst0 | exact Hct |].
  intros w. exact (snapshot_correct r ts (scoped r v i c st0) Hw
                    (scoped_typed r v i c ts st0 (rows_typed_db _ _ _ _ Hc Hst0)) w).
Qed.

(** Every fact of a scoped copy satisfies what the server proves of [r]. *)
Theorem scoped_props : forall fuel p S U init st0 r v i c ts evs stn texts,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach_ev fuel p S init st0 -> cols (decls p) r = Some ts -> wire_ok r ts = true ->
  scoped_texts r v i c fuel p S st0 evs = Some (stn, texts) ->
  forall vs, In vs (replica r ts (snapshot_texts r (scoped r v i c st0) ++ texts)) ->
             inv_fact I (in_db stn) (r, vs).
Proof.
  intros fuel p S U init st0 r v i c ts evs stn texts I Hwf Hok HU Hdb Hinit Hr Hc Hw Hct vs Hin.
  apply (scoped_correct fuel p S st0 r v i c ts evs stn texts Hwf
           (proj1 (reach_ev_props fuel p S U init st0 Hwf Hok HU Hdb Hinit Hr)) Hc Hw Hct) in Hin.
  pose proof (scoped_texts_reach _ _ _ _ _ _ _ _ _ _ _ _ Hr Hct) as Hrn.
  exact (proj2 (reach_ev_props fuel p S U init stn Hwf Hok HU Hdb Hinit Hrn) _ (proj1 Hin)).
Qed.

(** ** Every connection's messages in one pass

    Computing [sync_texts r (scoped r v i c old) (scoped r v i c new)] for
    each connection [c] reads the whole state per connection, which is
    quadratic in the number of connections when each has its own slice
    (one lobby each). The same messages come from work shared by all
    connections: [rel_prep] diffs [r] once per tick, [conn_scope] finds a
    connection's scope values once per tick from the [v] facts alone, and
    [conn_sync] then routes the diff to the connection by its scope when the
    scope did not change ([same_vals]), or diffs its view among the [r] facts
    alone when it did. [conn_sync_correct]: the messages are exactly those of
    the definition, in the same order, on (strictly) sorted states, which
    [sorted_b] checks. *)

Definition same_vals (xs ys : list value) : bool :=
  forallb (fun x => existsb (value_eqb x) ys) xs && forallb (fun y => existsb (value_eqb y) xs) ys.

Definition view_rows (i : nat) (xs : list value) (d : db) : db :=
  filter (fun f => sees_in xs i (snd f)) d.

(** Once per tick and relation [r]: its rows before and after, what left and
    what came. *)
Definition rel_prep (r : rel) (old new : db) : db * db * db * db :=
  (rows_of r old, rows_of r new, removed r old new, added r old new).

(** Once per tick and connection: its scope values before and after (from
    the [v] facts [vo] and [vn]), and whether they are the same. *)
Definition conn_scope (v : rel) (c : Z) (vo vn : db) : list value * list value * bool :=
  let xo := scope_vals v c vo in
  let xn := scope_vals v c vn in
  (xo, xn, same_vals xo xn).

Definition conn_sync (r : rel) (i : nat) (sc : list value * list value * bool)
    (prep : db * db * db * db) : list string :=
  match sc, prep with
  | (xo, xn, same), (ro, rn, rem, add) =>
      if same then
        match rem, add with
        | [], [] => []
        | _, _ => map (fun f => encode (del_name r) (snd f)) (view_rows i xn rem)
                  ++ map (fun f => encode (add_name r) (snd f)) (view_rows i xn add)
        end
      else sync_texts r (view_rows i xo ro) (view_rows i xn rn)
  end.

Lemma removed_iff : forall r old new f,
  In f (removed r old new) <-> In f old /\ fst f = r /\ ~ In f new.
Proof.
  intros r old new f. unfold removed. rewrite filter_In, negb_true_iff. split.
  - intros [H Hn]. apply fresh_incl, rows_of_iff in H as [H Hr]. split; [exact H |]. split; [exact Hr |].
    intros Hin. apply fact_in_iff in Hin. congruence.
  - intros [H [Hr Hn]]. split.
    + apply fresh_complete; [apply rows_of_iff; auto |]. intros Hin. apply rows_of_iff in Hin. tauto.
    + destruct (fact_in f new) eqn:E; auto. apply fact_in_iff in E. contradiction.
Qed.

Lemma added_iff : forall r old new f,
  In f (added r old new) <-> In f new /\ fst f = r /\ ~ In f old.
Proof.
  intros r old new f. unfold added. rewrite filter_In, negb_true_iff. split.
  - intros [H Hn]. apply fresh_incl, rows_of_iff in H as [H Hr]. split; [exact H |]. split; [exact Hr |].
    intros Hin. apply fact_in_iff in Hin. congruence.
  - intros [H [Hr Hn]]. split.
    + apply fresh_complete; [apply rows_of_iff; auto |]. intros Hin. apply rows_of_iff in Hin. tauto.
    + destruct (fact_in f old) eqn:E; auto. apply fact_in_iff in E. contradiction.
Qed.

Lemma fresh_sorted : forall a b, StronglySorted flt a -> StronglySorted flt (fresh a b).
Proof.
  induction a as [|x a IHa]; intros b Sa; [constructor |].
  inversion Sa as [|x' a' Sa' Fa]; subst. rewrite Forall_forall in Fa.
  induction b as [|y b IHb]; [exact Sa |].
  rewrite fresh_cons_cons.
  destruct (fact_cmp x y).
  - apply IHa, Sa'.
  - constructor; [apply IHa, Sa' |]. apply Forall_forall. intros z Hz. apply Fa. eapply fresh_incl. exact Hz.
  - exact IHb.
Qed.

Lemma removed_sorted : forall r old new, StronglySorted flt old -> StronglySorted flt (removed r old new).
Proof. intros r old new S. apply sorted_filter, fresh_sorted, sorted_filter, S. Qed.

Lemma added_sorted : forall r old new, StronglySorted flt new -> StronglySorted flt (added r old new).
Proof. intros r old new S. apply sorted_filter, fresh_sorted, sorted_filter, S. Qed.

Lemma value_in_iff : forall x xs, existsb (value_eqb x) xs = true <-> In x xs.
Proof.
  intros x xs. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply value_eqb_eq in E. subst y. exact Hy.
  - intros H. exists x. split; [exact H |]. unfold value_eqb. destruct (value_eq_dec x x); congruence.
Qed.

Lemma sees_in_ext : forall xs ys i vs, (forall x, In x xs <-> In x ys) -> sees_in xs i vs = sees_in ys i vs.
Proof.
  intros xs ys i vs H. unfold sees_in. destruct (nth_error vs i) as [x|]; [| reflexivity].
  destruct (existsb (value_eqb x) xs) eqn:E1, (existsb (value_eqb x) ys) eqn:E2; auto.
  - apply value_in_iff, H, value_in_iff in E1. congruence.
  - apply value_in_iff, H, value_in_iff in E2. congruence.
Qed.

Lemma same_vals_iff : forall xs ys, same_vals xs ys = true -> forall x, In x xs <-> In x ys.
Proof.
  unfold same_vals. intros xs ys H x. apply andb_true_iff in H as [H1 H2].
  rewrite forallb_forall in H1, H2. split; intros Hx.
  - apply value_in_iff, H1, Hx.
  - apply value_in_iff, H2, Hx.
Qed.

Lemma scope_vals_rows : forall v c st x, In x (scope_vals v c (rows_of v st)) <-> In x (scope_vals v c st).
Proof. intros v c st x. rewrite !scope_vals_iff, rows_of_iff. simpl. tauto. Qed.

Lemma scoped_in : forall r v i c st f,
  In f (scoped r v i c st) <-> In f st /\ fst f = r /\ sees_in (scope_vals v c st) i (snd f) = true.
Proof. intros. unfold scoped. rewrite filter_In, rows_of_iff. tauto. Qed.

Lemma scoped_sorted : forall r v i c st, StronglySorted flt st -> StronglySorted flt (scoped r v i c st).
Proof. intros r v i c st S. apply sorted_filter, sorted_filter, S. Qed.

Lemma scoped_view : forall r v i c st xs, (forall x, In x xs <-> In x (scope_vals v c st)) ->
  view_rows i xs (rows_of r st) = scoped r v i c st.
Proof.
  intros r v i c st xs H. unfold view_rows, scoped. apply filter_ext. intros f. apply sees_in_ext, H.
Qed.

Theorem conn_sync_correct : forall r v i c old new,
  sorted_b old = true -> sorted_b new = true ->
  conn_sync r i (conn_scope v c (rows_of v old) (rows_of v new)) (rel_prep r old new)
  = sync_texts r (scoped r v i c old) (scoped r v i c new).
Proof.
  intros r v i c old new So Sn. apply sorted_b_sorted in So, Sn.
  unfold conn_sync, conn_scope, rel_prep.
  set (xo := scope_vals v c (rows_of v old)). set (xn := scope_vals v c (rows_of v new)).
  assert (Ho : forall x, In x xo <-> In x (scope_vals v c old)) by apply scope_vals_rows.
  assert (Hn : forall x, In x xn <-> In x (scope_vals v c new)) by apply scope_vals_rows.
  destruct (same_vals xo xn) eqn:Hs.
  - pose proof (same_vals_iff _ _ Hs) as Hon.
    assert (E : forall f : fact, sees_in (scope_vals v c old) i (snd f) = sees_in xn i (snd f)
                       /\ sees_in (scope_vals v c new) i (snd f) = sees_in xn i (snd f)).
    { intros f. split; apply sees_in_ext; intros x.
      - rewrite <- Ho. apply Hon.
      - rewrite <- Hn. reflexivity. }
    assert (Hrem : view_rows i xn (removed r old new) = removed r (scoped r v i c old) (scoped r v i c new)).
    { apply fsorted_unique.
      - apply sorted_filter, removed_sorted, So.
      - apply removed_sorted, scoped_sorted, So.
      - intros f. unfold view_rows. rewrite filter_In, !removed_iff, !scoped_in.
        destruct (E f) as [E1 E2]. rewrite E1, E2. tauto. }
    assert (Hadd : view_rows i xn (added r old new) = added r (scoped r v i c old) (scoped r v i c new)).
    { apply fsorted_unique.
      - apply sorted_filter, added_sorted, Sn.
      - apply added_sorted, scoped_sorted, Sn.
      - intros f. unfold view_rows. rewrite filter_In, !added_iff, !scoped_in.
        destruct (E f) as [E1 E2]. rewrite E1, E2. tauto. }
    unfold sync_texts. rewrite <- Hrem, <- Hadd.
    destruct (removed r old new), (added r old new); reflexivity.
  - rewrite (scoped_view r v i c old xo Ho), (scoped_view r v i c new xn Hn). reflexivity.
Qed.

(** ** What the client may rely on

    The client states properties of its copy of [r]; the compiler proves they
    follow from the server's: the rule [imp(xs) :- r(xs)], over the server's
    relations and a relation [imp] with [r]'s columns, must keep [imp]'s
    properties (the client's claims) given [r]'s (the server's). *)

Definition import_rule (imp r : rel) (xs : list string) : rule :=
  mkRule imp (map EVar xs) Now [LPos r (map PVar xs)].

Lemma lookup_combine_distinct : forall (xs : list string) (vs : list value) i x v,
  distinct xs = true -> length xs = length vs ->
  nth_error xs i = Some x -> nth_error vs i = Some v -> lookup (combine xs vs) x = Some v.
Proof.
  induction xs as [|y xs IH]; intros vs i x v Hd Hl Hx Hv; [destruct i; discriminate |].
  destruct vs as [|w vs]; [discriminate |]. simpl in Hd. apply andb_true_iff in Hd as [Hn Hd].
  simpl in Hl. injection Hl as Hl. simpl.
  destruct i as [|i]; simpl in Hx, Hv.
  - injection Hx as <-. injection Hv as <-. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb x y) eqn:E.
    + apply String.eqb_eq in E. subst y. exfalso.
      apply negb_true_iff in Hn. assert (In x xs) by (eapply nth_error_In; eauto).
      assert (existsb (String.eqb x) xs = true) by (apply existsb_exists; exists x; split; auto; apply String.eqb_refl).
      congruence.
    + eapply IH; eauto.
Qed.

Lemma skipn_S_cons : forall {A} k (l : list A) x r, skipn k l = x :: r -> skipn (S k) l = r.
Proof.
  intros A k. induction k as [|k IH]; intros l x r H; destruct l as [|y l]; simpl in *; try discriminate.
  - injection H as _ ->. reflexivity.
  - eapply IH. exact H.
Qed.

Lemma vars_match : forall xs0 vs0, distinct xs0 = true -> length xs0 = length vs0 ->
  Forall2 (pmatch (combine xs0 vs0)) (map PVar xs0) vs0 /\
  eval_exprs (combine xs0 vs0) (map EVar xs0) = Some vs0.
Proof.
  intros xs0 vs0 Hd Hl.
  assert (Hgen : forall xs vs k, skipn k xs0 = xs -> skipn k vs0 = vs ->
            Forall2 (pmatch (combine xs0 vs0)) (map PVar xs) vs /\
            eval_exprs (combine xs0 vs0) (map EVar xs) = Some vs).
  { induction xs as [|x xs IH]; intros vs k Hx Hv.
    - assert (Hk : length xs0 <= k).
      { pose proof (length_skipn k xs0) as E. rewrite Hx in E. simpl in E. lia. }
      rewrite <- Hv, skipn_all2 by lia. split; [constructor | reflexivity].
    - pose proof (length_skipn k xs0) as E1. rewrite Hx in E1. simpl in E1.
      pose proof (length_skipn k vs0) as E2.
      destruct vs as [|v vs]; [rewrite Hv in E2; simpl in E2; lia |].
      assert (Hxk : nth_error xs0 k = Some x).
      { rewrite <- (Nat.add_0_r k), <- nth_error_skipn, Hx. reflexivity. }
      assert (Hvk : nth_error vs0 k = Some v).
      { rewrite <- (Nat.add_0_r k), <- nth_error_skipn, Hv. reflexivity. }
      assert (Hlk : lookup (combine xs0 vs0) x = Some v) by (eapply lookup_combine_distinct; eauto).
      destruct (IH vs (S k) (skipn_S_cons _ _ _ _ Hx) (skipn_S_cons _ _ _ _ Hv)) as [H1 H2].
      split.
      + constructor; [exact Hlk | exact H1].
      + simpl. rewrite Hlk, H2. reflexivity. }
  exact (Hgen xs0 vs0 0 eq_refl eq_refl).
Qed.

Lemma inv_fact_pure : forall I f P Q,
  (forall pr, In (fst f, pr) I -> pf_pure (pbody pr) = true) ->
  inv_fact I P f -> inv_fact I Q f.
Proof.
  unfold inv_fact, prop_holds. intros I f P Q Hp H pr Hpr.
  eapply pf_pure_indep; [apply Hp, Hpr | apply H, Hpr].
Qed.

(** The client's claims about [r] hold of every fact that satisfies the
    server's properties of [r]. (Properties of state are conditions on the
    fact's own columns, so where the fact sits does not matter.) *)
Theorem import_sound : forall D I imp r xs vs ts,
  forallb (prop_wf D) I = true -> rule_props_ok D I (import_rule imp r xs) = true ->
  distinct xs = true -> length xs = length vs ->
  cols D r = Some ts -> cols D imp = Some ts -> check_values vs ts = true ->
  (forall pr, In (r, pr) I -> pf_pure (pbody pr) = true) ->
  (forall pr, In (imp, pr) I -> pf_pure (pbody pr) = true) ->
  forall P P', inv_fact I P (r, vs) -> inv_fact I P' (imp, vs).
Proof.
  intros D I imp r xs vs ts Hwf Hok Hd Hl Hcr Hci Hv Hpr Hpi P P' Hinv.
  destruct (vars_match xs vs Hd Hl) as [Hm He].
  set (Q := fun f => f = (r, vs) \/ f = (imp, vs)).
  assert (HQ : typed D Q).
  { intros f [-> | ->]; exists ts; simpl; split; auto. }
  assert (Hiq : inv_fact I Q (imp, vs)).
  { apply (rule_props_sound D I (import_rule imp r xs) Q Q (combine xs vs) vs Hwf Hok).
    - intros f H; exact H.
    - exact HQ.
    - constructor; [| constructor]. simpl. exists vs. split; [left; reflexivity | exact Hm].
    - intros x ps ws Hl' Hq _. simpl in Hl'. destruct Hl' as [Hl' | []]. injection Hl' as <- <-.
      assert (ws = vs) as -> by (destruct Hq as [Hq | Hq]; injection Hq; auto).
      apply (inv_fact_pure I (r, vs) P Q); [exact Hpr | exact Hinv].
    - unfold head_val. simpl. exact He.
    - unfold agg_elems. simpl. trivial.
    - exists ts. split; assumption. }
  apply (inv_fact_pure I (imp, vs) Q P'); [exact Hpi | exact Hiq].
Qed.

(** ** The client's ticks

    A client program states properties of its own relations, and of its copy
    of [r] (the imports above). Its other inputs come from the page and have
    no properties. Then each tick keeps the client's properties: the chain is
    [reach_ev_props] (the server), [replica_correct] and [replica_props] (the
    copy is the server's state), [import_sound] (the client's claims follow),
    and this. *)
Theorem client_tick : forall fuel pc I st inp st' out r,
  wf_prog pc = true -> props_ok pc I = true ->
  db_ok (decls pc) st -> db_ok (decls pc) inp ->
  (forall f, In f st -> inv_fact I (in_db st) f) ->
  (forall f pr, In f inp -> fst f <> r -> ~ In (fst f, pr) I) ->
  (forall vs P, In (r, vs) inp -> inv_fact I P (r, vs)) ->
  tick fuel pc st inp = Some (st', out) ->
  (forall f, In f st' -> inv_fact I (in_db st') f) /\
  exists d, run_strata fuel (strata pc) (add_facts inp st) = Some d /\
    (forall f, In f out -> In f d) /\ (forall f, In f d -> inv_fact I (in_db d) f).
Proof.
  intros fuel pc I st inp st' out r Hwf Hok Hst Hinp Hist Hpage Hcopy Ht.
  apply (tick_props fuel pc I st inp st' out Hwf Hok Hst Hinp Hist); [| exact Ht].
  intros [x vs] Hf. destruct (String.eqb x r) eqn:E.
  - apply String.eqb_eq in E. subst x. apply Hcopy, Hf.
  - apply String.eqb_neq in E. intros pr Hpr. exfalso. exact (Hpage _ pr Hf E Hpr).
Qed.
