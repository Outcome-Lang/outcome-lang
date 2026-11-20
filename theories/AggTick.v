(** * Maintained aggregates on the incremental tick

    [AggMaint] keeps an aggregate's group store up to date from a database
    change. Here the store rides along with the default tick ([IncrState],
    on relation ids): a collect stratum the plan recognises ([arecog]) is
    served from its store ([render_a]) instead of being evaluated, the fold
    stratum after it is served from the store's summaries ([render_f]), and
    at the end of a tick the stores follow the state's delta ([apatch]).

    Every served stratum gives exactly the facts the evaluator would
    ([irun_agg_eq]: the run is the same as [IdMap.irun]); the stores count
    the current state ([agg_ok], carried in [IncrState.id_ok]). A store is
    built the first time its stratum is evaluated, within a row budget.

    Nothing a served stratum answers is listed until a rule reads it: the
    head's entry holds deferred rows ([a_put], [f_put]), and whether its
    facts changed is read off the store and the snapshot the map's rows were
    listed from, at the group keys the deltas touched since ([a_eq], [h_eq];
    the snapshots are [sync_all], kept by every step of the tick). A fold
    head with one group column keeps its first-key index, patched at the
    touched groups ([hix], [AggIndex.kpatch_ok]), and the strata that look
    it up by group take it instead of building it ([ahint],
    [istratum_secondary_h]): a read after a one-row change costs a few map
    operations whatever the number or size of the groups. *)

From Stdlib Require Import List String Bool Arith Lia ZArith Permutation Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan Ivm IvmTick IdMap IncrMemo
  SecondaryIndex RecIndex SecondaryTick AggMaint AggRows AggIndex.
Import ListNotations.
Open Scope list_scope.

(** ** What the plan offers *)

Record fstatic := mk_fstatic {
  fs_pos : nat;            (* the fold stratum *)
  fs_rules : list rule;    (* its rules: the fold rule, and the zero rule if any *)
  fs_head : rel;
  fs_kind : fkind;
  fs_zero : option value;
  fs_hid : nat             (* the fold head's id *)
}.

Record astatic := mk_astatic {
  as_pos : nat;            (* the collect stratum *)
  as_rule : rule;
  as_sh : ashape;
  as_pid : nat;            (* the positive atom's relation's id *)
  as_aid : nat;            (* the collect head's id *)
  as_f : option fstatic
}.

Definition as_head (st : astatic) : rel := head (as_rule st).
Definition as_proj (st : astatic) : bool := match as_f st with Some fs => fk_proj (fs_kind fs) | None => false end.

Definition recog_fstratum (A : rel) (n : nat) (rs : list rule) : option (rel * fkind * option value) :=
  match rs with
  | [rF] => match recog_frule A n rF with Some (h, fk) => Some (h, fk, None) | None => None end
  | [rF; rZ] =>
      match recog_frule A n rF, recog_zero A rZ with
      | Some (h, fk), Some c => if String.eqb (head rZ) h && Nat.eqb n 0 then Some (h, fk, Some c) else None
      | _, _ => None
      end
  | _ => None
  end.

(** A head a store may stand for: a relation the strata define (so no
    input writes it), not one the next rules define. *)
Definition nh_of (ic : icplan) : list rel := ip_nh (cp_ip (ic_cp ic)).

Definition hd_ok (ic : icplan) (x : rel) : bool := rs_mem x (cp_hset (ic_cp ic)) && negb (mem x (nh_of ic)).

Definition hid_of (ic : icplan) (x : rel) : option nat := if hd_ok ic x then tid (ic_T0 ic) x else None.

Lemma hid_of_spec : forall ic x j, hid_of ic x = Some j -> hd_ok ic x = true /\ tid (ic_T0 ic) x = Some j.
Proof. intros ic x j H. unfold hid_of in H. destruct (hd_ok ic x); [auto | discriminate]. Qed.

Fixpoint find_f (hid : rel -> option nat) (A : rel) (n : nat) (j : nat) (isps : list isplan) : option fstatic :=
  match isps with
  | [] => None
  | isp :: rest =>
      match (if sp_own (is_sp isp) then None else recog_fstratum A n (sp_rules (is_sp isp))) with
      | Some (h, fk, z) => match hid h with Some k => Some (mk_fstatic j (sp_rules (is_sp isp)) h fk z k) | None => None end
      | None => find_f hid A n (S j) rest
      end
  end.

Definition shape_ok (ic : icplan) (sh : ashape) : bool :=
  lets_fresh (sh_pats sh) (sh_rest sh) && mem (sh_rel sh) (nh_of ic) &&
  forallb (fun nn => mem (fst nn) (nh_of ic)) (negs (sh_rest sh)).

Definition arecog (ic : icplan) (i : nat) : option astatic :=
  match nth_error (ic_isps ic) i with
  | Some isp =>
      if sp_own (is_sp isp) then None else
      match sp_rules (is_sp isp) with
      | [rA] =>
          match shape_of rA with
          | Some sh =>
              if shape_ok ic sh then
                match tid (ic_T0 ic) (sh_rel sh), hid_of ic (head rA) with
                | Some pid, Some aid =>
                    Some (mk_astatic i rA sh pid aid (find_f (hid_of ic) (head rA) (List.length (sh_args sh)) 0 (ic_isps ic)))
                | _, _ => None
                end
              else None
          | None => None
          end
      | _ => None
      end
  | None => None
  end.

Lemma arecog_spec : forall ic i st, arecog ic i = Some st ->
  as_pos st = i /\ exists isp, nth_error (ic_isps ic) i = Some isp /\ sp_own (is_sp isp) = false /\
    sp_rules (is_sp isp) = [as_rule st] /\ shape_of (as_rule st) = Some (as_sh st) /\ shape_ok ic (as_sh st) = true /\
    tid (ic_T0 ic) (sh_rel (as_sh st)) = Some (as_pid st) /\
    as_f st = find_f (hid_of ic) (as_head st) (List.length (sh_args (as_sh st))) 0 (ic_isps ic) /\
    hid_of ic (as_head st) = Some (as_aid st).
Proof.
  intros ic i st H. unfold arecog in H.
  destruct (nth_error (ic_isps ic) i) as [isp|] eqn:Ei; [| discriminate].
  destruct (sp_own (is_sp isp)) eqn:Eo; [discriminate |].
  destruct (sp_rules (is_sp isp)) as [|rA [|]] eqn:Er; try discriminate.
  destruct (shape_of rA) as [sh|] eqn:Es; [| discriminate].
  destruct (shape_ok ic sh) eqn:Eok; [| discriminate].
  destruct (tid (ic_T0 ic) (sh_rel sh)) as [pid|] eqn:Et; [| discriminate].
  destruct (hid_of ic (head rA)) as [aid|] eqn:Ea; [| discriminate].
  injection H as <-. cbn. split; [reflexivity |]. exists isp. auto 10.
Qed.

Lemma find_f_spec : forall hid A n isps j fs, find_f hid A n j isps = Some fs ->
  exists k isp, nth_error isps k = Some isp /\ fs_pos fs = j + k /\ sp_own (is_sp isp) = false /\
    fs_rules fs = sp_rules (is_sp isp) /\
    recog_fstratum A n (sp_rules (is_sp isp)) = Some (fs_head fs, fs_kind fs, fs_zero fs) /\
    hid (fs_head fs) = Some (fs_hid fs).
Proof.
  intros hid A n isps. induction isps as [|isp isps IH]; intros j fs H; [discriminate |].
  cbn [find_f] in H. destruct (sp_own (is_sp isp)) eqn:Eo.
  - destruct (IH (S j) fs H) as [k [isp' [Hk [Hp R]]]]. exists (S k), isp'. split; [exact Hk |].
    split; [rewrite Hp; lia | exact R].
  - destruct (recog_fstratum A n (sp_rules (is_sp isp))) as [[[h fk] z]|] eqn:Er.
    + destruct (hid h) as [kk|] eqn:Eh; [| discriminate].
      injection H as <-. exists 0, isp. cbn. split; [reflexivity |]. split; [lia |]. auto.
    + destruct (IH (S j) fs H) as [k [isp' [Hk [Hp R]]]]. exists (S k), isp'. split; [exact Hk |].
      split; [rewrite Hp; lia | exact R].
Qed.

Definition aplan_of (ic : icplan) : list nat :=
  filter (fun i => match arecog ic i with Some _ => true | None => false end) (seq 0 (List.length (ic_isps ic))).

(** ** Lookups through a relation's first-key index, on ids *)

Definition ecands (e : option rentry) (E : env) (r : rel) (ps : list pat) : list fact :=
  match ps with
  | p0 :: _ =>
      match bound_val E p0 with
      | Some v =>
          match e with
          | Some (_, Some ki) => kix_find (VPair (VStr r) v) ki
          | Some (fs, None) => filter (fun f => value_eqb (first_key f) (VPair (VStr r) v)) fs
          | None => []
          end
      | None => match e with Some e0 => rows_force (fst e0) | None => [] end
      end
  | [] => match e with Some e0 => rows_force (fst e0) | None => [] end
  end.

Lemma ecands_eq : forall m E r ps, ecands (RMap.find (VStr r) m) E r ps = cands_rm m E r ps.
Proof.
  intros m E r ps. unfold ecands, cands_rm, rm_first, rm_get.
  destruct ps as [|p0 ps]; [reflexivity |]. destruct (bound_val E p0); [| reflexivity].
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|]; reflexivity.
Qed.

Definition icands (T : itab) (M : imap) (E : env) (r : rel) (ps : list pat) : list fact := ecands (ifind T M r) E r ps.

Lemma icands_eq : forall T M m E r ps, iag T M m -> icands T M E r ps = cands_rm m E r ps.
Proof. intros T M m E r ps HA. unfold icands. rewrite (ifind_ag T M m r HA). apply ecands_eq. Qed.

Definition ioracle (T : itab) (M : imap) : oracle := fun E r ps => existsb (matches E r ps) (icands T M E r ps).

(** The old state's answer, from the new state's index and the delta. *)
Definition ioracle_old (T : itab) (M : imap) (adds dels : db) : oracle :=
  fun E r ps => existsb (fun g => matches E r ps g && negb (fin g adds)) (icands T M E r ps) || existsb (matches E r ps) dels.

Lemma matches_some : forall E r ps g, matches E r ps g = true ->
  fst g = r /\ exists E1, match_pats E ps (snd g) = Some E1.
Proof.
  intros E r ps g H. unfold matches in H. apply andb_true_iff in H as [Hr Hm]. split; [apply String.eqb_eq, Hr |].
  destruct (match_pats E ps (snd g)) as [E1|]; [exists E1; reflexivity | discriminate].
Qed.

Lemma ioracle_ok : forall T M m (s : db) E r ps, iag T M m -> rm_wf m -> agree_on (fun x => x = r) m s ->
  ioracle T M E r ps = db_oracle s E r ps.
Proof.
  intros T M m s E r ps HA W Ag. unfold ioracle, db_oracle. rewrite (icands_eq T M m E r ps HA).
  apply Bool.eq_iff_eq_true. rewrite !existsb_exists. split; intros [g [Hg Hm]]; exists g; split; try exact Hm.
  - apply (cands_rm_sound m E r ps g W) in Hg. apply (Ag r g eq_refl) in Hg. apply Hg.
  - destruct (matches_some E r ps g Hm) as [Hr [E1 Hm1]].
    apply (cands_rm_complete m E r ps g E1 W); [| exact Hr | exact Hm1]. apply (Ag r g eq_refl). split; assumption.
Qed.

Lemma ioracle_old_ok : forall T M m (s s' adds dels : db) E r ps, iag T M m -> rm_wf m ->
  agree_on (fun x => x = r) m s' -> StronglySorted flt s -> StronglySorted flt s' ->
  adds = fresh s' s -> dels = fresh s s' ->
  ioracle_old T M adds dels E r ps = db_oracle s E r ps.
Proof.
  intros T M m s s' adds dels E r ps HA W Ag Ss Ss' Ea Ed.
  assert (Ia : forall f, In f adds <-> In f s' /\ ~ In f s) by (intros f; subst adds; apply fresh_iff; assumption).
  assert (Id : forall f, In f dels <-> In f s /\ ~ In f s') by (intros f; subst dels; apply fresh_iff; assumption).
  unfold ioracle_old, db_oracle. rewrite (icands_eq T M m E r ps HA).
  apply Bool.eq_iff_eq_true. rewrite orb_true_iff, !existsb_exists. split.
  - intros [[g [Hg Hm]] | [g [Hg Hm]]].
    + apply andb_true_iff in Hm as [Hm Hn]. exists g. split; [| exact Hm].
      apply (cands_rm_sound m E r ps g W) in Hg. apply (Ag r g eq_refl) in Hg as [Hg _].
      destruct (in_dec fact_eq_dec g s) as [H | H]; [exact H |]. exfalso.
      assert (fin g adds = true) by (apply fin_iff, Ia; split; assumption). rewrite H0 in Hn. discriminate.
    + exists g. split; [apply Id, Hg | exact Hm].
  - intros [g [Hg Hm]]. destruct (in_dec fact_eq_dec g s') as [H | H].
    + left. exists g. destruct (matches_some E r ps g Hm) as [Hr [E1 Hm1]]. split.
      * apply (cands_rm_complete m E r ps g E1 W); [| exact Hr | exact Hm1]. apply (Ag r g eq_refl). split; assumption.
      * rewrite Hm. cbn [andb]. destruct (fin g adds) eqn:F; [| reflexivity].
        apply fin_iff, Ia in F as [_ N]. contradiction.
    + right. exists g. split; [apply Id; split; assumption | exact Hm].
Qed.

(** *** The facts a changed fact reaches through a negated atom *)

Lemma match_pats_ext : forall ps vs E E' y v, match_pats E ps vs = Some E' -> lookup E y = Some v -> lookup E' y = Some v.
Proof.
  induction ps as [|p ps IH]; intros vs E E' y v H Hy.
  - destruct vs; [| discriminate]. injection H as <-. exact Hy.
  - destruct vs as [|w vs]; [destruct p; discriminate |]. destruct p as [x | | c]; cbn [match_pats] in H.
    + destruct (lookup E x) as [w0|] eqn:L.
      * destruct (value_eqb w0 w); [exact (IH vs E E' y v H Hy) | discriminate].
      * apply (IH vs ((x, w) :: E) E' y v H). cbn [lookup].
        destruct (String.eqb y x) eqn:Ey; [| exact Hy]. apply String.eqb_eq in Ey. subst y.
        rewrite L in Hy. discriminate.
    + exact (IH vs E E' y v H Hy).
    + destruct (value_eqb c w); [exact (IH vs E E' y v H Hy) | discriminate].
Qed.

Lemma match_pats_agree : forall ns vs E1 E2 E1' E2', match_pats E1 ns vs = Some E1' -> match_pats E2 ns vs = Some E2' ->
  forall y, In y (pat_vars ns) -> lookup E1' y = lookup E2' y.
Proof.
  induction ns as [|p ns IH]; intros vs E1 E2 E1' E2' H1 H2 y Hy; [destruct Hy |].
  destruct vs as [|w vs]; [destruct p; discriminate |].
  destruct p as [x | | c]; cbn [match_pats pat_vars] in H1, H2, Hy.
  - assert (Step : forall E E', match_pats E (PVar x :: ns) (w :: vs) = Some E' -> lookup E' x = Some w).
    { intros E E' H. cbn [match_pats] in H. destruct (lookup E x) as [w0|] eqn:L.
      - destruct (value_eqb w0 w) eqn:Ew; [| discriminate]. apply value_eqb_eq in Ew. subst w0.
        exact (match_pats_ext ns vs E E' x w H L).
      - apply (match_pats_ext ns vs ((x, w) :: E) E' x w H). cbn [lookup]. rewrite String.eqb_refl. reflexivity. }
    destruct Hy as [<- | Hy].
    + rewrite (Step E1 E1'), (Step E2 E2'); [reflexivity | |]; cbn [match_pats]; assumption.
    + destruct (lookup E1 x) as [a1|]; [destruct (value_eqb a1 w); [| discriminate] |];
      (destruct (lookup E2 x) as [a2|]; [destruct (value_eqb a2 w); [| discriminate] |]);
      eapply IH; eassumption.
  - exact (IH vs E1 E2 E1' E2' H1 H2 y Hy).
  - destruct (value_eqb c w); [| discriminate]. exact (IH vs E1 E2 E1' E2' H1 H2 y Hy).
Qed.

Definition acands (T : itab) (M : imap) (sh : ashape) (dl : db) : list fact :=
  flat_map (fun nn : rel * list pat =>
    flat_map (fun g : fact =>
      match match_pats [] (snd nn) (snd g) with
      | Some E0 => filter (fun f : fact => String.eqb (fst f) (sh_rel sh)) (icands T M E0 (sh_rel sh) (sh_pats sh))
      | None => []
      end) (rrows (fst nn) dl)) (negs (sh_rest sh)).

Lemma cands_rm_first : forall m E r ps f, rm_wf m -> In f (rm_get m (VStr r)) -> fst f = r ->
  (forall p0 rest v, ps = p0 :: rest -> bound_val E p0 = Some v -> (match snd f with w :: _ => w | [] => VUnit end) = v) ->
  In f (cands_rm m E r ps).
Proof.
  intros m E r ps f W Hf Hr H. unfold cands_rm. destruct ps as [|p0 rest]; [exact Hf |].
  destruct (bound_val E p0) as [v|] eqn:Hb; [| exact Hf].
  apply (rm_first_spec m r v f W). split; [exact Hf |]. unfold first_key. rewrite Hr, (H p0 rest v eq_refl Hb). reflexivity.
Qed.

Lemma acands_ok : forall T M m (s' : db) sh dl, iag T M m -> rm_wf m -> agree_on (fun x => x = sh_rel sh) m s' ->
  (forall f, In f (acands T M sh dl) -> In f s' /\ fst f = sh_rel sh) /\
  (forall f, In f s' -> fst f = sh_rel sh -> crit sh dl f = true -> In f (acands T M sh dl)).
Proof.
  intros T M m s' sh dl HA W Ag. split.
  - intros f Hf. unfold acands in Hf. apply in_flat_map in Hf as [nn [_ Hf]]. apply in_flat_map in Hf as [g [_ Hf]].
    destruct (match_pats [] (snd nn) (snd g)) as [E0|]; [| destruct Hf].
    apply filter_In in Hf as [Hf Hr]. apply String.eqb_eq in Hr. rewrite (icands_eq T M m E0 _ _ HA) in Hf.
    apply (cands_rm_sound m E0 _ _ f W) in Hf. apply (Ag _ f eq_refl) in Hf. exact Hf.
  - intros f Hs Hr Hc. unfold crit in Hc. destruct (match_pats [] (sh_pats sh) (snd f)) as [Ef|] eqn:Ef0; [| discriminate].
    apply existsb_exists in Hc as [nn [Hnn Hh]]. unfold hits in Hh. apply existsb_exists in Hh as [g [Hg Hgm]].
    apply andb_true_iff in Hgm as [Hgr Hgm]. apply String.eqb_eq in Hgr.
    destruct (match_pats Ef (snd nn) (snd g)) as [E2|] eqn:E2e; [| discriminate].
    destruct (match_pats_weaken (snd nn) (snd g) [] Ef E2 E2e (fun y v H => ltac:(discriminate H))) as [E0 [E0e _]].
    unfold acands. apply in_flat_map. exists nn. split; [exact Hnn |]. apply in_flat_map. exists g.
    split; [apply rrows_in; split; assumption |]. rewrite E0e. apply filter_In. split; [| apply String.eqb_eq, Hr].
    rewrite (icands_eq T M m E0 _ _ HA). apply (cands_rm_first m E0 _ _ f W); [apply (Ag _ f eq_refl); split; assumption | exact Hr |].
    intros p0 rest v Hps Hb. rewrite Hps in Ef0. destruct (snd f) as [|w ws] eqn:Hsf; [destruct p0; discriminate |].
    destruct p0 as [y | | c]; cbn [bound_val] in Hb; [| discriminate |].
    + cbn [match_pats] in Ef0.
      assert (Ly : lookup Ef y = Some w) by (apply (match_pats_ext rest ws [(y, w)] Ef y w Ef0); cbn; rewrite String.eqb_refl; reflexivity).
      assert (Ly2 : lookup E2 y = Some w) by exact (match_pats_ext _ _ _ _ y w E2e Ly).
      assert (Hy : In y (pat_vars (snd nn))).
      { destruct (match_pats_dom (snd nn) (snd g) [] E0 y v E0e Hb) as [L | L]; [discriminate | exact L]. }
      rewrite (match_pats_agree (snd nn) (snd g) [] Ef E0 E2 E0e E2e y Hy) in Hb. congruence.
    + cbn [match_pats] in Ef0. injection Hb as <-. destruct (value_eqb c w) eqn:Ec; [| discriminate].
      symmetry. apply value_eqb_eq, Ec.
Qed.

(** ** The cache *)

(** A store, and what the map's rows of the collect head ([ae_async]) and
    of the fold head ([ae_hsync]) were listed from: an earlier store, the
    group keys a tick's delta has touched since, and (for the fold head)
    the rows' first-key index. *)
Record aentry := mk_aentry {
  ae_st : astatic;
  ae_groups : gmap;
  ae_size : nat;
  ae_async : option (gmap * list value);
  ae_hsync : option (gmap * list value * option kindex)
}.

(** The stores, and the collect strata whose relation was too large for the budget. *)
Record acache := mk_acache { ac_entries : list aentry; ac_refused : list nat }.

Definition acache_empty : acache := mk_acache [] [].

(** The collect strata the plan offers, and the most values the stores may hold. *)
Record aconf := mk_aconf { cf_hints : list nat; cf_budget : nat }.

Definition aconf_of (ic : icplan) (budget : nat) : aconf := mk_aconf (if Nat.eqb budget 0 then [] else aplan_of ic) budget.

Definition aused (es : list aentry) : nat := fold_right (fun e n => ae_size e + n) 0 es.

Definition mem_nat (i : nat) (l : list nat) : bool := existsb (Nat.eqb i) l.

Definition sel_a (i : nat) (e : aentry) : bool := Nat.eqb (as_pos (ae_st e)) i.

Definition sel_f (j : nat) (e : aentry) : bool :=
  match as_f (ae_st e) with Some fs => Nat.eqb (fs_pos fs) j | None => false end.

Definition find_a (i : nat) (es : list aentry) : option aentry := find (sel_a i) es.

Definition find_fe (j : nat) (es : list aentry) : option aentry := find (sel_f j) es.

(** The first entry [sel] picks becomes [f] of it, every other [g] of it. *)
Fixpoint aupd (sel : aentry -> bool) (f g : aentry -> aentry) (es : list aentry) : list aentry :=
  match es with
  | [] => []
  | e :: rest => if sel e then f e :: map g rest else g e :: aupd sel f g rest
  end.

Lemma aupd_in : forall sel f g es x, In x (aupd sel f g es) ->
  (exists e, find sel es = Some e /\ x = f e) \/ (exists e, In e es /\ x = g e).
Proof.
  intros sel f g es. induction es as [|e es IH]; intros x H; [destruct H |].
  cbn [aupd find] in *. destruct (sel e).
  - destruct H as [<- | H]; [left; exists e; split; reflexivity |]. right. apply in_map_iff in H as [e' [<- He']].
    exists e'. split; [right; exact He' | reflexivity].
  - destruct H as [<- | H]; [right; exists e; split; [left; reflexivity | reflexivity] |].
    destruct (IH x H) as [L | [e' [He' Ex]]]; [left; exact L | right; exists e'; split; [right; exact He' | exact Ex]].
Qed.

Definition a_out (e : aentry) : db := render_c (as_head (ae_st e)) (ae_groups e).

(** The fold stratum's facts from a store. *)
Definition fo (fs : fstatic) (G : gmap) : db :=
  render_f (fs_head fs) (fs_kind fs) G ++ match fs_zero fs with Some c => zero_out (fs_head fs) c G | None => [] end.

Definition f_out (fs : fstatic) (e : aentry) : db := fo fs (ae_groups e).

(** Whether a store gives no fold fact, without listing it (a zero rule
    has no group columns: one group at most). *)
Definition fo_nil (fs : fstatic) (G : gmap) : bool :=
  match fs_zero fs with
  | Some _ => match fo fs G with [] => true | _ :: _ => false end
  | None => negb (rsome (fs_kind fs) (VMap.this G))
  end.

Lemma fo_nil_iff : forall fs G, fo_nil fs G = true <-> fo fs G = [].
Proof.
  intros fs G. unfold fo_nil. destruct (fs_zero fs) as [c|] eqn:Ez.
  - destruct (fo fs G) as [|f l]; split; intros H; first [reflexivity | discriminate].
  - unfold fo. rewrite Ez, app_nil_r, negb_true_iff, render_f_nil. reflexivity.
Qed.

Lemma fo_rel : forall fs G f, In f (fo fs G) -> fst f = fs_head fs.
Proof.
  intros fs G f H. unfold fo in H. apply in_app_iff in H as [H | H].
  - apply in_render_f in H as [kv [g [z [_ [_ ->]]]]]. reflexivity.
  - destruct (fs_zero fs) as [c|]; [| destruct H]. unfold zero_out in H.
    destruct (VMap.elements G); [destruct H as [<- | []]; reflexivity | destruct H].
Qed.

(** A served stratum's head, put in the map as [iadd] would, its rows
    listed only when read. The head's old rows ([old], the cleared entry's)
    are read before: the deferred list then holds the store, not the map
    (a list never read would otherwise keep every earlier map alive). *)
Definition a_put_rows (T : itab) (M1 : imap) (A : rel) (G : gmap) (old : db) : itab * imap :=
  iset T M1 A (Rows (fst (merge (norm (render_c A G)) old)), None).

Definition a_put (T : itab) (M1 : imap) (A : rel) (G : gmap) : itab * imap :=
  if VMap.is_empty G then (T, M1) else a_put_rows T M1 A G (ientry_facts (ifind T M1 A)).

Definition f_put_rows (T : itab) (M1 : imap) (fs : fstatic) (G : gmap) (old : db) : itab * imap :=
  iset T M1 (fs_head fs) (Rows (fst (merge (norm (fo fs G)) old)), None).

Definition f_put (T : itab) (M1 : imap) (fs : fstatic) (G : gmap) : itab * imap :=
  if fo_nil fs G then (T, M1) else f_put_rows T M1 fs G (ientry_facts (ifind T M1 (fs_head fs))).

Lemma a_put_eq : forall T M1 A G, afacts_ok A G -> a_put T M1 A G = iadd (render_c A G) (T, M1).
Proof.
  intros T M1 A G Hf. unfold a_put, a_put_rows. rewrite (render_c_eq A G Hf).
  destruct (VMap.is_empty G) eqn:E.
  - apply (render_a_nil A G) in E. rewrite E. reflexivity.
  - rewrite (iadd_one (render_a A G) A T M1); [reflexivity | |].
    + intros C. apply render_a_nil in C. congruence.
    + intros f Hf'. apply in_render_a in Hf' as [kv [g [_ ->]]]. reflexivity.
Qed.

Lemma f_put_eq : forall T M1 fs G, f_put T M1 fs G = iadd (fo fs G) (T, M1).
Proof.
  intros T M1 fs G. unfold f_put, f_put_rows. destruct (fo_nil fs G) eqn:E.
  - apply fo_nil_iff in E. rewrite E. reflexivity.
  - rewrite (iadd_one (fo fs G) (fs_head fs) T M1); [reflexivity | | apply fo_rel].
    intros C. apply fo_nil_iff in C. congruence.
Qed.

Lemma iget_iset_at : forall T M r e a j, tid T r = Some a ->
  iget (snd (iset T M r e)) j = if Nat.eqb j a then rows_force (fst e) else iget M j.
Proof.
  intros T M r e a j Ha. unfold iset, tget. rewrite Ha. cbn [snd].
  destruct (Nat.eqb j a) eqn:Ej.
  - apply Nat.eqb_eq in Ej. subst j. apply iget_add_eq.
  - apply iget_add_neq. apply Nat.eqb_neq in Ej. congruence.
Qed.

Lemma iget_a_put : forall T M1 A G a j, tid T A = Some a -> iget M1 a = [] -> afacts_ok A G ->
  iget (snd (a_put T M1 A G)) j = if Nat.eqb j a then norm (render_a A G) else iget M1 j.
Proof.
  intros T M1 A G a j Ha H0 Hf. unfold a_put, a_put_rows.
  destruct (VMap.is_empty G) eqn:E.
  - cbn [snd]. destruct (Nat.eqb j a) eqn:Ej; [| reflexivity]. apply Nat.eqb_eq in Ej. subst j.
    rewrite H0. apply (render_a_nil A G) in E. rewrite E. reflexivity.
  - rewrite (iget_iset_at T M1 A _ a j Ha). destruct (Nat.eqb j a); [| reflexivity].
    cbn [fst rows_force]. unfold ifind. rewrite Ha. change (ientry_facts (NMap.find a M1)) with (iget M1 a).
    rewrite H0, merge_nil_r, (render_c_eq A G Hf). reflexivity.
Qed.

Lemma iget_f_put : forall T M1 fs G a j, tid T (fs_head fs) = Some a -> iget M1 a = [] ->
  iget (snd (f_put T M1 fs G)) j = if Nat.eqb j a then norm (fo fs G) else iget M1 j.
Proof.
  intros T M1 fs G a j Ha H0. unfold f_put, f_put_rows.
  destruct (fo_nil fs G) eqn:E.
  - cbn [snd]. destruct (Nat.eqb j a) eqn:Ej; [| reflexivity]. apply Nat.eqb_eq in Ej. subst j.
    rewrite H0. apply fo_nil_iff in E. rewrite E. reflexivity.
  - rewrite (iget_iset_at T M1 (fs_head fs) _ a j Ha). destruct (Nat.eqb j a); [| reflexivity].
    cbn [fst rows_force]. unfold ifind. rewrite Ha. change (ientry_facts (NMap.find a M1)) with (iget M1 a).
    rewrite H0, merge_nil_r. reflexivity.
Qed.

(** Whether the head's facts are as before: from the stores, at the keys
    touched since the map's rows were listed, when that is known. *)
Definition a_eq (e : aentry) (M M2 : imap) (j : nat) : bool :=
  if Nat.eqb j (as_aid (ae_st e)) then
    match ae_async e with
    | Some (g, keys) => a_same g (ae_groups e) keys
    | None => facts_eqb (iget M j) (iget M2 j)
    end
  else facts_eqb (iget M j) (iget M2 j).

Definition h_eq (fs : fstatic) (e : aentry) (M M2 : imap) (j : nat) : bool :=
  if Nat.eqb j (fs_hid fs) then
    match fs_zero fs, ae_hsync e with
    | None, Some (g, keys, _) => f_same (fs_kind fs) g (ae_groups e) keys
    | _, _ => facts_eqb (iget M j) (iget M2 j)
    end
  else facts_eqb (iget M j) (iget M2 j).

(** Forget what was listed of the heads [js]. *)
Definition e_inval (js : list nat) (e : aentry) : aentry :=
  mk_aentry (ae_st e) (ae_groups e) (ae_size e)
    (if mem_nat (as_aid (ae_st e)) js then None else ae_async e)
    (match as_f (ae_st e) with Some fs => if mem_nat (fs_hid fs) js then None else ae_hsync e | None => None end).

(** Whether an entry claims the rows of one of the heads [js]. *)
Definition e_hits (js : list nat) (e : aentry) : bool :=
  match ae_async e with Some _ => mem_nat (as_aid (ae_st e)) js | None => false end ||
  match as_f (ae_st e), ae_hsync e with Some fs, Some _ => mem_nat (fs_hid fs) js | _, _ => false end.

(** Forget what was listed of the heads [js], when some entry claims one. *)
Definition ainval (js : list nat) (AC : acache) : acache :=
  if existsb (e_hits js) (ac_entries AC) then mk_acache (map (e_inval js) (ac_entries AC)) (ac_refused AC) else AC.

(** The collect head listed from the store now. *)
Definition e_seta (js : list nat) (e : aentry) : aentry :=
  mk_aentry (ae_st e) (ae_groups e) (ae_size e) (Some (ae_groups e, [])) (ae_hsync (e_inval js e)).

(** The fold head listed from the store now. *)
Definition e_seth (js : list nat) (ox : option kindex) (e : aentry) : aentry :=
  mk_aentry (ae_st e) (ae_groups e) (ae_size e) (ae_async (e_inval js e)) (Some (ae_groups e, [], ox)).

(** The new rows' first-key index, when it pays to keep one: patched from
    the old where the same groups give facts ([AggIndex.kpatch_ok]). *)
Definition hix (fs : fstatic) (n : nat) (y : option (gmap * list value * option kindex)) (G : gmap) : option kindex :=
  match n with
  | 0 => Some (build_kindex first_key (norm (fo fs G)))
  | 1 =>
      match fs_zero fs, y with
      | None, Some (g, keys, Some ki) =>
          if pres_same (fs_kind fs) g G keys then Some (kpatch (fs_head fs) (fs_kind fs) G keys ki)
          else Some (build_kindex first_key (norm (fo fs G)))
      | _, _ => Some (build_kindex first_key (norm (fo fs G)))
      end
  | _ => None
  end.

Definition abuild (budget used : nat) (st : astatic) (T : itab) (M : imap) : option aentry :=
  let rows := norm (iget M (as_pid st)) in
  match secondary_size (budget - used) rows with
  | Some n => Some (mk_aentry st (gadd (ioracle T M) (as_sh st) (as_proj st) (VMap.empty grp) rows) n None None)
  | None => None
  end.

Definition sp_ix_of (isp : isplan) (M0 : imap) : imap := iindex_cols (is_cix isp) (iindex (is_ix isp) M0).

(** A dirty non-recursive stratum, served from the cache when it can be:
    the map after it, whether each head's facts are as in [M], and the
    collect strata served so far. [M0] is [M] with the stratum's heads
    cleared. *)
Definition aserve (cf : aconf) (ic : icplan) (i : nat) (isp : isplan) (T : itab) (M M0 : imap) (AC : acache)
    (served : list nat) : option (itab * imap * (nat -> bool) * list nat) * acache :=
  match find_a i (ac_entries AC) with
  | Some e =>
      let js := as_aid (ae_st e) :: is_heads isp in
      let st2 := a_put T (sp_ix_of isp M0) (as_head (ae_st e)) (ae_groups e) in
      (Some (st2, a_eq e M (snd st2), i :: served),
       mk_acache (aupd (sel_a i) (e_seta js) (e_inval js) (ac_entries AC)) (ac_refused AC))
  | None =>
      if mem_nat i (cf_hints cf) then
        if mem_nat i (ac_refused AC) then (None, AC) else
        match arecog ic i with
        | Some st =>
            let M1 := sp_ix_of isp M0 in
            match abuild (cf_budget cf) (aused (ac_entries AC)) st T M1 with
            | Some e =>
                let js := as_aid st :: is_heads isp in
                let st2 := a_put T M1 (as_head st) (ae_groups e) in
                (Some (st2, a_eq e M (snd st2), i :: served),
                 mk_acache (e_seta js e :: map (e_inval js) (ac_entries AC)) (ac_refused AC))
            | None => (None, mk_acache (ac_entries AC) (i :: ac_refused AC))
            end
        | None => (None, AC)
        end
      else
        match find_fe i (ac_entries AC) with
        | Some e =>
            match as_f (ae_st e) with
            | Some fs =>
                if mem_nat (as_pos (ae_st e)) served then
                  let js := fs_hid fs :: is_heads isp in
                  let st2 := f_put T (sp_ix_of isp M0) fs (ae_groups e) in
                  let ox := hix fs (List.length (sh_args (as_sh (ae_st e)))) (ae_hsync e) (ae_groups e) in
                  (Some (st2, h_eq fs e M (snd st2), served),
                   mk_acache (aupd (sel_f i) (e_seth js ox) (e_inval js) (ac_entries AC)) (ac_refused AC))
                else (None, AC)
            | None => (None, AC)
            end
        | None => (None, AC)
        end
  end.

(** The first-key indexes the stores hold of their fold heads, by id (not
    of the heads [js] the stratum about to run defines). *)
Fixpoint ahint (es : list aentry) (js : list nat) (i : nat) : option kindex :=
  match es with
  | [] => None
  | e :: rest =>
      match as_f (ae_st e), ae_hsync e with
      | Some fs, Some (_, _, Some ki) => if Nat.eqb (fs_hid fs) i && negb (mem_nat i js) then Some ki else ahint rest js i
      | _, _ => ahint rest js i
      end
  end.

Definition iindex1_h (hint : nat -> option kindex) (M : imap) (i : nat) : imap :=
  match NMap.find i M with
  | Some (fs, None) => NMap.add i (fs, Some (match hint i with Some ki => ki | None => build_kindex first_key fs end)) M
  | _ => M
  end.

Definition iindex_h (hint : nat -> option kindex) (is : list nat) (M : imap) : imap := fold_left (iindex1_h hint) is M.

Definition hint_ok (hint : nat -> option kindex) (M : imap) : Prop :=
  forall i ki fs, hint i = Some ki -> NMap.find i M = Some (fs, None) -> ki = build_kindex first_key fs.

Lemma iindex_h_eq : forall hint is M, hint_ok hint M -> iindex_h hint is M = iindex is M.
Proof.
  intros hint is. unfold iindex_h, iindex. induction is as [|i is IH]; intros M H; [reflexivity |].
  cbn [fold_left].
  assert (E : iindex1_h hint M i = iindex1 M i).
  { unfold iindex1_h, iindex1. destruct (NMap.find i M) as [[fs [ki|]]|] eqn:F; try reflexivity.
    destruct (hint i) as [ki|] eqn:Hi; [| reflexivity]. rewrite (H i ki fs Hi F). reflexivity. }
  rewrite E. apply IH. intros j ki fs Hj F. unfold iindex1 in F.
  destruct (NMap.find i M) as [[fs0 [ki0|]]|] eqn:Fi; try exact (H j ki fs Hj F).
  destruct (Nat.eq_dec i j) as [<- | N].
  - rewrite NMapF.add_eq_o in F by reflexivity. discriminate.
  - rewrite NMapF.add_neq_o in F by exact N. exact (H j ki fs Hj F).
Qed.

Definition istratum_secondary_h (budget : nat) (allowed : rel -> bool) (fuel : nat) (isp : isplan)
  (T : itab) (M : imap) (K : rcache) (cache : secondary_cache) (R : rec_cache) (hint : nat -> option kindex)
  : ((option (itab * imap) * rcache) * secondary_cache) * rec_cache :=
  if sp_own (is_sp isp) then istratum_secondary budget allowed fuel isp T M K cache R
  else
  match fuel with
  | 0 => ((None, K), cache, R)
  | S _ =>
      let M1 := iindex_cols (is_cix isp) (iindex_h hint (is_ix isp) M) in
      let (fs, cache') := secondary_outputs budget allowed T M1 (is_iprs isp) cache in
      ((Some (iadd fs (T,M1)), K), cache', R)
  end.

Lemma istratum_secondary_h_eq : forall budget allowed fuel isp T M K cache R hint, hint_ok hint M ->
  istratum_secondary_h budget allowed fuel isp T M K cache R hint = istratum_secondary budget allowed fuel isp T M K cache R.
Proof.
  intros budget allowed fuel isp T M K cache R hint H. unfold istratum_secondary_h, istratum_secondary.
  destruct (sp_own (is_sp isp)); [reflexivity |]. destruct fuel; [reflexivity |]. rewrite (iindex_h_eq hint _ M H). reflexivity.
Qed.

(** How a stratum no store serves is run: with the first-key indexes the
    stores hold ([ahint]), and a cache of the runner's own ([X], carried
    along the strata). [run_sec] is [istratum_secondary_h], with none;
    [TopK.run_topk] keeps the lists of pages in it. *)
Definition srun (X : Type) : Type :=
  nat -> isplan -> itab -> imap -> rcache -> X -> secondary_cache -> rec_cache -> (nat -> option kindex) ->
  (((option (itab * imap) * rcache) * X) * secondary_cache) * rec_cache.

Definition run_sec (budget : nat) (allowed : rel -> bool) : srun unit :=
  fun fuel isp T M K u cache R hint =>
    let '(res, c', R') := istratum_secondary_h budget allowed fuel isp T M K cache R hint in (res, u, c', R').

Fixpoint irun_agg (X : Type) (run : srun X) (cf : aconf) (ic : icplan) (fuel i : nat) (isps : list isplan)
  (DS : NatSet.t) (T : itab) (M : imap) (K : rcache) (x : X) (cache : secondary_cache) (R : rec_cache) (AC : acache)
  (served : list nat)
  : ((((option (itab * imap) * rcache) * X) * secondary_cache) * rec_cache) * acache :=
  match isps with
  | [] => ((Some (T, M), K), x, cache, R, AC)
  | isp :: rest =>
      if NatSet.mem i DS then
        let M0 := iclear (is_heads isp) M in
        let (sv, AC1) := (if sp_own (is_sp isp) then (None, AC) else
                          match fuel with O => (None, AC) | S _ => aserve cf ic i isp T M M0 AC served end) in
        match sv with
        | Some (st2, heq, served1) =>
            let (T1, M2) := st2 in
            let changed := filter (fun hr => negb (heq (fst hr))) (is_hrd isp) in
            irun_agg X run cf ic fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
              T1 M2 K x cache R AC1 served1
        | None =>
            let '(result, K1, x1, c1, R1) := run fuel isp T M0 K x cache R (ahint (ac_entries AC1) (is_heads isp)) in
            match result with
            | Some (T1, M2) =>
                let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp) in
                irun_agg X run cf ic fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
                  T1 M2 K1 x1 c1 R1 (ainval (is_heads isp) AC1) served
            | None => ((None, K1), x1, c1, R1, AC1)
            end
        end
      else irun_agg X run cf ic fuel (S i) rest DS T M K x cache R AC served
  end.

Arguments irun_agg {X} run cf ic fuel i isps DS T M K x cache R AC served.

(** [irun_agg] with [run_sec], written out: the tick of a program with no
    pages runs this ([irun_agg_sec_run]), which builds no tuples to carry a
    cache it does not have (the generic loop cost ledger's reads 4%). *)
Fixpoint irun_agg_sec (cf : aconf) (ic : icplan) (budget : nat) (allowed : rel -> bool) (fuel i : nat) (isps : list isplan)
  (DS : NatSet.t) (T : itab) (M : imap) (K : rcache) (cache : secondary_cache) (R : rec_cache) (AC : acache) (served : list nat)
  : ((option (itab * imap) * rcache) * secondary_cache) * rec_cache * acache :=
  match isps with
  | [] => ((Some (T, M), K), cache, R, AC)
  | isp :: rest =>
      if NatSet.mem i DS then
        let M0 := iclear (is_heads isp) M in
        let (sv, AC1) := (if sp_own (is_sp isp) then (None, AC) else
                          match fuel with O => (None, AC) | S _ => aserve cf ic i isp T M M0 AC served end) in
        match sv with
        | Some (st2, heq, served1) =>
            let (T1, M2) := st2 in
            let changed := filter (fun hr => negb (heq (fst hr))) (is_hrd isp) in
            irun_agg_sec cf ic budget allowed fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
              T1 M2 K cache R AC1 served1
        | None =>
            let '(result, K1, c1, R1) := istratum_secondary_h budget allowed fuel isp T M0 K cache R
                                             (ahint (ac_entries AC1) (is_heads isp)) in
            match result with
            | Some (T1, M2) =>
                let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp) in
                irun_agg_sec cf ic budget allowed fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
                  T1 M2 K1 c1 R1 (ainval (is_heads isp) AC1) served
            | None => ((None, K1), c1, R1, AC1)
            end
        end
      else irun_agg_sec cf ic budget allowed fuel (S i) rest DS T M K cache R AC served
  end.

Lemma irun_agg_sec_run : forall cf ic budget allowed fuel i isps DS T M K cache R AC served,
  irun_agg_sec cf ic budget allowed fuel i isps DS T M K cache R AC served =
  let '(res, K', _, c', R', AC') := irun_agg (run_sec budget allowed) cf ic fuel i isps DS T M K tt cache R AC served in
  (res, K', c', R', AC').
Proof.
  intros cf ic budget allowed fuel i isps. revert i.
  induction isps as [|isp rest IH]; intros i DS T M K cache R AC served; [reflexivity |].
  cbn [irun_agg_sec irun_agg]. destruct (NatSet.mem i DS); [| apply IH].
  destruct (if sp_own (is_sp isp) then (None, AC) else
            match fuel with O => (None, AC) | S _ => aserve cf ic i isp T M (iclear (is_heads isp) M) AC served end)
    as [sv AC1].
  destruct sv as [[[[T1 M2] heq] served1]|]; [apply IH |].
  unfold run_sec.
  destruct (istratum_secondary_h budget allowed fuel isp T (iclear (is_heads isp) M) K cache R (ahint (ac_entries AC1) (is_heads isp)))
    as [[[result K1] c1] R1].
  destruct result as [[T1 M2]|]; [apply IH | reflexivity].
Qed.

(** ** What the cache stands for *)

Definition entry_ok (ic : icplan) (s : db) (e : aentry) : Prop :=
  arecog ic (as_pos (ae_st e)) = Some (ae_st e) /\ gmap_wf (as_proj (ae_st e)) (ae_groups e) /\
  (forall k v, gcount_of (ae_groups e) k v = ccount (db_oracle s) (as_sh (ae_st e)) s k v) /\
  afacts_ok (as_head (ae_st e)) (ae_groups e).

(** The map's rows of the heads, as listed from the earlier stores. *)
Definition sync_ok (M : imap) (e : aentry) : Prop :=
  (forall g keys, ae_async e = Some (g, keys) ->
     gmap_wf (as_proj (ae_st e)) g /\ (forall kv, ~ In kv keys -> VMap.find kv g = VMap.find kv (ae_groups e)) /\
     iget M (as_aid (ae_st e)) = norm (render_a (as_head (ae_st e)) g)) /\
  (forall g keys ox, ae_hsync e = Some (g, keys, ox) ->
     exists fs, as_f (ae_st e) = Some fs /\ gmap_wf (as_proj (ae_st e)) g /\
       (forall kv, ~ In kv keys -> VMap.find kv g = VMap.find kv (ae_groups e)) /\
       (forall kv x, VMap.find kv g = Some x -> List.length (elems kv) = List.length (sh_args (as_sh (ae_st e)))) /\
       iget M (fs_hid fs) = norm (fo fs g) /\
       (forall ki, ox = Some ki -> ki = build_kindex first_key (iget M (fs_hid fs)))).

Lemma a_out_eq : forall ic s e, entry_ok ic s e -> a_out e = render_a (as_head (ae_st e)) (ae_groups e).
Proof. intros ic s e [_ [_ [_ Hf]]]. apply render_c_eq, Hf. Qed.

Definition agg_ok (ic : icplan) (AC : acache) (s : db) : Prop := forall e, In e (ac_entries AC) -> entry_ok ic s e.

Definition sync_all (M : imap) (AC : acache) : Prop := forall e, In e (ac_entries AC) -> sync_ok M e.

Lemma agg_ok_empty : forall ic s, agg_ok ic acache_empty s.
Proof. intros ic s e []. Qed.

Lemma sync_all_empty : forall M, sync_all M acache_empty.
Proof. intros M e []. Qed.

(** The ids of the heads whose rows an entry claims. *)
Definition sync_ids (e : aentry) : list nat :=
  match ae_async e with Some _ => [as_aid (ae_st e)] | None => [] end ++
  match as_f (ae_st e), ae_hsync e with Some fs, Some _ => [fs_hid fs] | _, _ => [] end.

Lemma sync_frame : forall M M' e, sync_ok M e -> (forall j, In j (sync_ids e) -> iget M' j = iget M j) -> sync_ok M' e.
Proof.
  intros M M' e [Ha Hh] Hj. unfold sync_ids in Hj. split.
  - intros g keys E. destruct (Ha g keys E) as [W [U R]]. split; [exact W |]. split; [exact U |].
    rewrite Hj; [exact R |]. rewrite E. left. reflexivity.
  - intros g keys ox E. destruct (Hh g keys ox E) as [fs [Ef [W [U [Kl [R I]]]]]].
    assert (Hk : iget M' (fs_hid fs) = iget M (fs_hid fs)) by (apply Hj; rewrite Ef, E; apply in_or_app; right; left; reflexivity).
    exists fs. split; [exact Ef |]. split; [exact W |]. split; [exact U |]. split; [exact Kl |]. rewrite Hk. split; [exact R | exact I].
Qed.

Lemma mem_nat_iff : forall i l, mem_nat i l = true <-> In i l.
Proof.
  intros i l. unfold mem_nat. rewrite existsb_exists. split.
  - intros [j [Hj E]]. apply Nat.eqb_eq in E. subst. exact Hj.
  - intros H. exists i. split; [exact H | apply Nat.eqb_refl].
Qed.

Lemma sync_inval : forall js M e, sync_ok M e -> sync_ok M (e_inval js e) /\
  forall j, In j (sync_ids (e_inval js e)) -> In j (sync_ids e) /\ ~ In j js.
Proof.
  intros js M e [Ha Hh]. unfold e_inval, sync_ids. cbn [ae_st ae_groups ae_async ae_hsync].
  split; [split |].
  - intros g keys E. assert (E' : ae_async e = Some (g, keys)).
    { destruct (mem_nat (as_aid (ae_st e)) js); [discriminate | exact E]. }
    exact (Ha g keys E').
  - intros g keys ox E. assert (E' : ae_hsync e = Some (g, keys, ox)).
    { destruct (as_f (ae_st e)) as [fs|]; [| discriminate]. destruct (mem_nat (fs_hid fs) js); [discriminate | exact E]. }
    exact (Hh g keys ox E').
  - intros j Hj. apply in_app_iff in Hj as [Hj | Hj].
    + destruct (mem_nat (as_aid (ae_st e)) js) eqn:Em; [destruct Hj |].
      destruct (ae_async e); [| destruct Hj]. destruct Hj as [<- | []].
      split; [apply in_or_app; left; left; reflexivity |]. intros C. apply mem_nat_iff in C. congruence.
    + destruct (as_f (ae_st e)) as [fs|]; [| destruct Hj].
      destruct (mem_nat (fs_hid fs) js) eqn:Em; [destruct Hj |].
      destruct (ae_hsync e); [| destruct Hj]. destruct Hj as [<- | []].
      split; [apply in_or_app; right; left; reflexivity |]. intros C. apply mem_nat_iff in C. congruence.
Qed.

(** The collect relations of the strata served in this run: no stratum
    still to come defines them, and the map holds the store's facts. *)
Definition served_ok (AC : acache) (served : list nat) (m : rmap) (ss : list (list rule)) : Prop :=
  forall e, In e (ac_entries AC) -> In (as_pos (ae_st e)) served ->
    ~ In (as_head (ae_st e)) (flat_map heads ss) /\
    forall f, In f (rm_get m (VStr (as_head (ae_st e)))) <-> In f (a_out e).

(** Entries with the same store as one of another list's. *)
Definition core_in (es1 es2 : list aentry) : Prop :=
  forall e, In e es1 -> exists e0, In e0 es2 /\ ae_st e = ae_st e0 /\ ae_groups e = ae_groups e0.

Lemma agg_ok_core : forall ic AC AC' s, agg_ok ic AC s -> core_in (ac_entries AC') (ac_entries AC) -> agg_ok ic AC' s.
Proof.
  intros ic AC AC' s H C e He. destruct (C e He) as [e0 [He0 [Es Eg]]].
  destruct (H e0 He0) as [A [W [Hc Hf]]]. unfold entry_ok. rewrite Es, Eg. auto.
Qed.

Lemma served_ok_core : forall AC AC' served m ss, served_ok AC served m ss -> core_in (ac_entries AC') (ac_entries AC) ->
  served_ok AC' served m ss.
Proof.
  intros AC AC' served m ss H C e He Hp. destruct (C e He) as [e0 [He0 [Es Eg]]].
  rewrite Es in Hp |- *. destruct (H e0 He0 Hp) as [N R]. split; [exact N |].
  unfold a_out. rewrite Es, Eg. exact R.
Qed.

Lemma core_in_map_inval : forall js es, core_in (map (e_inval js) es) es.
Proof.
  intros js es e He. apply in_map_iff in He as [e0 [<- He0]]. exists e0. split; [exact He0 | split; reflexivity].
Qed.

Lemma ainval_spec : forall js M AC, sync_all M AC ->
  core_in (ac_entries (ainval js AC)) (ac_entries AC) /\
  forall x, In x (ac_entries (ainval js AC)) -> sync_ok M x /\
    exists e, In e (ac_entries AC) /\ forall j, In j (sync_ids x) -> In j (sync_ids e) /\ ~ In j js.
Proof.
  intros js M AC HS. unfold ainval. destruct (existsb (e_hits js) (ac_entries AC)) eqn:Ex.
  - split.
    + intros e He. cbn [ac_entries] in He. apply in_map_iff in He as [e0 [<- He0]]. exists e0. split; [exact He0 | split; reflexivity].
    + intros x Hx. cbn [ac_entries] in Hx. apply in_map_iff in Hx as [e [<- He]].
      destruct (sync_inval js M e (HS e He)) as [S I]. split; [exact S |]. exists e. split; [exact He | exact I].
  - split; [intros e He; exists e; split; [exact He | split; reflexivity] |].
    intros x Hx. split; [exact (HS x Hx) |]. exists x. split; [exact Hx |]. intros j Hj. split; [exact Hj |].
    intros Cj. assert (Hit : e_hits js x = true).
    { unfold sync_ids in Hj. unfold e_hits. apply in_app_iff in Hj as [Hj | Hj].
      - destruct (ae_async x); [| destruct Hj]. destruct Hj as [<- | []]. apply orb_true_iff. left. apply mem_nat_iff, Cj.
      - destruct (as_f (ae_st x)) as [fs|]; [| destruct Hj]. destruct (ae_hsync x); [| destruct Hj]. destruct Hj as [<- | []].
        apply orb_true_iff. right. apply mem_nat_iff, Cj. }
    assert (existsb (e_hits js) (ac_entries AC) = true) by (apply existsb_exists; exists x; split; assumption). congruence.
Qed.


(** *** Helpers *)

Lemma iadd_set : forall fs1 fs2 st, (forall f, In f fs1 <-> In f fs2) -> iadd fs1 st = iadd fs2 st.
Proof.
  intros fs1 fs2 st H. unfold iadd.
  assert (E : norm fs1 = norm fs2).
  { apply fsorted_unique; [apply norm_spec | apply norm_spec |]. intros f. rewrite !(proj1 (norm_spec _)). apply H. }
  rewrite E. reflexivity.
Qed.

Lemma istratum_plain : forall f isp T M0, sp_own (is_sp isp) = false ->
  istratum (S f) isp T M0 = Some (iadd (flat_map (plan_out_i T (sp_ix_of isp M0)) (is_iprs isp)) (T, sp_ix_of isp M0)).
Proof. intros f isp T M0 H. unfold istratum. rewrite H. reflexivity. Qed.

Lemma sp_ix_ag : forall Dl nh T0 rd sp prs isp T M m, isplan_of Dl nh T0 rd (sp, prs) = Some isp ->
  tab_ok T -> tab_ext T0 T -> iag T M m ->
  iag T (sp_ix_of isp (iclear (is_heads isp) M)) (sp_index sp (rm_clear (sp_heads sp) m)).
Proof.
  intros Dl nh T0 rd sp prs isp T M m Hi Ht Hx HA.
  destruct (isplan_of_spec Dl nh T0 rd sp prs isp Hi) as [Esp [Eprs [Eip [Eh [Eix [Eall [Ehrd Ecix]]]]]]].
  assert (HA0 : iag T (iclear (is_heads isp) M) (rm_clear (sp_heads sp) m))
    by (apply (iclear_ag T M m (sp_heads sp)); [exact Ht | exact HA | exact (tids_ext T0 T _ _ Hx Eh)]).
  assert (HA1 : iag T (iindex (is_ix isp) (iclear (is_heads isp) M)) (rm_index (sp_ix sp) (rm_clear (sp_heads sp) m)))
    by (apply (iindex_ag T _ _ (sp_ix sp)); [exact Ht | exact HA0 | exact (tids_ext T0 T _ _ Hx Eix)]).
  unfold sp_ix_of, sp_index. apply (iindex_cols_ag T _ _ (sp_cix sp)); [exact Ht | exact HA1 | exact (tcix_ext T0 T _ _ Hx Ecix)].
Qed.

Lemma body_rels_shape : forall r sh x, shape_of r = Some sh -> In x (body_rels (body r)) ->
  x = sh_rel sh \/ exists ns, In (x, ns) (negs (sh_rest sh)).
Proof.
  intros r sh x Hs Hx. destruct (shape_of_spec r sh Hs) as [_ [Hb [_ Hr]]]. rewrite Hb in Hx. cbn [body_rels] in Hx.
  destruct Hx as [<- | Hx]; [left; reflexivity | right].
  clear Hb. induction (sh_rest sh) as [|l ls IH]; [destruct Hx |].
  cbn [forallb] in Hr. apply andb_true_iff in Hr as [Hl Hr].
  destruct l as [r0 ps | r0 ps | | |]; cbn [rest_lit_ok] in Hl; try discriminate; cbn [body_rels negs flat_map] in Hx |- *.
  - destruct Hx as [<- | Hx]; [exists ps; left; reflexivity |].
    destruct (IH Hx Hr) as [ns Hns]. exists ns. right. exact Hns.
  - apply IH; assumption.
  - apply IH; assumption.
Qed.

Lemma shape_ok_nh : forall ic sh, shape_ok ic sh = true ->
  lets_fresh (sh_pats sh) (sh_rest sh) = true /\ In (sh_rel sh) (nh_of ic) /\
  forall r ps, In (r, ps) (negs (sh_rest sh)) -> In r (nh_of ic).
Proof.
  intros ic sh H. unfold shape_ok in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  split; [exact H1 |]. split; [apply mem_In, H2 |].
  intros r ps Hin. rewrite forallb_forall in H3. apply mem_In, (H3 (r, ps) Hin).
Qed.

Lemma find_a_spec : forall i es e, find_a i es = Some e -> In e es /\ as_pos (ae_st e) = i.
Proof.
  intros i es e H. unfold find_a, sel_a in H. apply find_some in H as [Hin H]. apply Nat.eqb_eq in H. auto.
Qed.

Lemma find_fe_spec : forall j es e, find_fe j es = Some e -> In e es /\ exists fs, as_f (ae_st e) = Some fs /\ fs_pos fs = j.
Proof.
  intros j es e H. unfold find_fe, sel_f in H. apply find_some in H as [Hin H]. split; [exact Hin |].
  destruct (as_f (ae_st e)) as [fs|]; [| discriminate]. exists fs. split; [reflexivity | apply Nat.eqb_eq, H].
Qed.

Lemma ss_nodup_local : forall l, StronglySorted flt l -> NoDup l.
Proof. exact ss_nodup. Qed.

(** *** A stratum's output, as its rules' meaning *)

Lemma stratum_out_iff : forall Dl nh T0 rd s0 isp T M m d,
  isplan_of Dl nh T0 rd (splan_of s0, map compile_rule s0) = Some isp ->
  tab_ok T -> tab_ext T0 T -> iag T M m -> rm_wf m ->
  (forall r x f, In r s0 -> In x (body_rels (body r)) -> ~ In x (heads s0) /\ (In f (rm_get m (VStr x)) <-> In f d /\ fst f = x)) ->
  forall f, In f (flat_map (plan_out_i T (sp_ix_of isp (iclear (is_heads isp) M))) (is_iprs isp)) <->
            In f (flat_map (apply_rule d) s0).
Proof.
  intros Dl nh T0 rd s0 isp T M m d Hi Ht Hx HA W Hd f.
  destruct (isplan_of_spec Dl nh T0 rd _ _ isp Hi) as [Esp [Eprs [Eip _]]].
  change (map compile_rule s0) with (map compile_rule (sp_rules (splan_of s0))) in Eip.
  rewrite sp_prs_ord in Eip. cbn [sp_rules splan_of] in Eip.
  pose proof (sp_ix_ag Dl nh T0 rd _ _ isp T M m Hi Ht Hx HA) as HA1.
  set (m1 := sp_index (splan_of s0) (rm_clear (sp_heads (splan_of s0)) m)) in *.
  assert (W1 : rm_wf m1) by (apply rm_wf_sp_index, rm_wf_clear, W).
  (* a rule as it runs on ids reads the same relations and has the same facts *)
  assert (G : forall r, In r s0 -> (In f (flat_out m1 (sp_ord Dl nh (splan_of s0) r)) <-> In f (apply_rule d r))).
  { intros r Hr. destruct (sp_ord_parts Dl nh (splan_of s0) r) as [_ [Rb Ra]].
    rewrite <- (Ra d f), <- rule_out_iff. apply (flat_out_agree m1 d _ f W1).
    intros x g Hxr. unfold rule_rels in Hxr. apply Rb in Hxr.
    unfold m1. rewrite rm_get_sp_index, rm_get_clear. cbn [sp_heads splan_of].
    destruct (Hd r x g Hr Hxr) as [Nh Hg].
    destruct (mem x (heads s0)) eqn:Em; [apply mem_In in Em; contradiction | exact Hg]. }
  rewrite Eip, flat_map_map, flat_map_map, !in_flat_map. split.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite (plan_out_i_ag T0 T _ m1 _ Hx HA1), plan_out_eq in Hf. apply (G r Hr), Hf.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite (plan_out_i_ag T0 T _ m1 _ Hx HA1), plan_out_eq. apply (G r Hr), Hf.
Qed.

(** The facts of a stratum's head after it is evaluated: its output's. *)
Lemma stratum_head_rows : forall f0 s0 m m1, reads_own s0 = false -> rm_wf m ->
  stratum_m (S f0) (splan_of s0) (rm_clear (heads s0) m) = Some m1 ->
  forall h g, In h (heads s0) ->
  (In g (rm_get m1 (VStr h)) <->
   In g (flat_map (flat_out (sp_index (splan_of s0) (rm_clear (heads s0) m))) s0) /\ fst g = h).
Proof.
  intros f0 s0 m m1 Ho W Hs h g Hh. unfold stratum_m in Hs. cbn [sp_own splan_of] in Hs. rewrite Ho in Hs.
  injection Hs as <-. rewrite (in_rm_add _ _ h g (rm_wf_sp_index _ _ (rm_wf_clear _ _ W))).
  rewrite rm_get_sp_index, rm_get_clear. destruct (mem h (heads s0)) eqn:Em; [| apply mem_In in Hh; congruence].
  cbn [sp_rules splan_of]. split; [intros [[] | H]; exact H | intros H; right; exact H].
Qed.

Lemma plan_outs_iff : forall Dl nh T0 rd s0 isp T M m, isplan_of Dl nh T0 rd (splan_of s0, map compile_rule s0) = Some isp ->
  tab_ok T -> tab_ext T0 T -> iag T M m -> rm_wf m -> keyed m ->
  forall f, In f (flat_map (plan_out_i T (sp_ix_of isp (iclear (is_heads isp) M))) (is_iprs isp)) <->
            In f (flat_map (flat_out (sp_index (splan_of s0) (rm_clear (heads s0) m))) s0).
Proof.
  intros Dl nh T0 rd s0 isp T M m Hi Ht Hx HA W K f.
  destruct (isplan_of_spec Dl nh T0 rd _ _ isp Hi) as [Esp [Eprs [Eip _]]].
  change (map compile_rule s0) with (map compile_rule (sp_rules (splan_of s0))) in Eip.
  rewrite sp_prs_ord in Eip. cbn [sp_rules splan_of] in Eip.
  pose proof (sp_ix_ag Dl nh T0 rd _ _ isp T M m Hi Ht Hx HA) as HA1.
  change (sp_heads (splan_of s0)) with (heads s0) in HA1.
  assert (W1 : rm_wf (sp_index (splan_of s0) (rm_clear (heads s0) m))) by (apply rm_wf_sp_index, rm_wf_clear, W).
  assert (K1 : keyed (sp_index (splan_of s0) (rm_clear (heads s0) m))) by (apply keyed_sp_index, keyed_clear, K).
  rewrite Eip, flat_map_map, flat_map_map, !in_flat_map. split.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite (plan_out_i_ag T0 T _ _ _ Hx HA1), plan_out_eq in Hf. apply (sp_ord_flat_iff Dl nh (splan_of s0) r _ f W1 K1), Hf.
  - intros [r [Hr Hf]]. exists r. split; [exact Hr |].
    rewrite (plan_out_i_ag T0 T _ _ _ Hx HA1), plan_out_eq. apply (sp_ord_flat_iff Dl nh (splan_of s0) r _ f W1 K1), Hf.
Qed.

(** *** A collect stratum *)

Lemma a_stratum_rules : forall ic Dl nh T0 rd s0 isp i st, ic_T0 ic = T0 ->
  nth_error (ic_isps ic) i = Some isp -> isplan_of Dl nh T0 rd (splan_of s0, map compile_rule s0) = Some isp ->
  arecog ic i = Some st -> s0 = [as_rule st] /\ reads_own s0 = false.
Proof.
  intros ic Dl nh T0 rd s0 isp i st E0 Hn Hi Ha. destruct (arecog_spec ic i st Ha) as [_ [isp' [Hn' [Ho [Hr _]]]]].
  rewrite Hn in Hn'. injection Hn' as <-.
  destruct (isplan_of_spec Dl nh T0 rd _ _ isp Hi) as [Esp _]. rewrite Esp in Ho, Hr. cbn [sp_own sp_rules splan_of] in Ho, Hr.
  split; [exact Hr | exact Ho].
Qed.

Lemma a_serve_set : forall ic s0 ss isp i T M m s e,
  icplan_ok ic -> nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  strata_sep (s0 :: ss) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> agree_on (fun x => In x (nh_of ic)) m s ->
  entry_ok ic s e -> as_pos (ae_st e) = i ->
  forall f, In f (a_out e) <-> In f (flat_map (plan_out_i T (sp_ix_of isp (iclear (is_heads isp) M))) (is_iprs isp)).
Proof.
  intros ic s0 ss isp i T M m s e Hic Hn Hi Hsep Ht Hx HA W Ag [Ha [Wg [Hc Hfa]]] Hp f.
  rewrite Hp in Ha. destruct (a_stratum_rules ic _ _ _ _ s0 isp i _ eq_refl Hn Hi Ha) as [Es0 _].
  destruct (arecog_spec ic i _ Ha) as [_ [_ [_ [_ [_ [Hs [Hok _]]]]]]].
  destruct (shape_ok_nh ic _ Hok) as [_ [HP HN]].
  destruct (strata_sep_cons s0 ss _ Hsep) as [Hh _].
  rewrite (stratum_out_iff _ _ (ic_T0 ic) (cp_rd (ic_cp ic)) s0 isp T M m s Hi Ht Hx HA W).
  - rewrite Es0. cbn [flat_map]. rewrite app_nil_r. unfold apply_rule. rewrite (proj1 (shape_of_spec _ _ Hs)).
    unfold a_out. rewrite (render_c_eq _ _ Hfa). unfold as_head. exact (render_a_iff s _ _ _ _ f Hs Wg Hc).
  - intros r x g Hr Hxr. rewrite Es0 in Hr. destruct Hr as [<- | []].
    assert (Hnh : In x (nh_of ic)).
    { destruct (body_rels_shape _ _ x Hs Hxr) as [-> | [ns Hns]]; [exact HP | exact (HN x ns Hns)]. }
    split; [intros Hxh; exact (proj2 (Hh x Hxh) Hnh) |]. apply (Ag x g Hnh).
Qed.

Lemma secondary_size_some : forall limit fs n, secondary_size limit fs = Some n -> n = List.length fs.
Proof.
  intros limit fs n H. rewrite secondary_size_eq in H. revert limit n H.
  induction fs as [|f fs IH]; intros limit n H; destruct limit as [|limit]; cbn in H; try discriminate.
  - injection H as <-. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (secondary_size_ref limit fs) as [k|] eqn:E; [| discriminate]. injection H as <-.
    cbn. f_equal. apply (IH limit). exact E.
Qed.

Lemma abuild_ok : forall ic s0 ss isp i T M m s st budget used e,
  icplan_ok ic -> nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  strata_sep (s0 :: ss) (nh_of ic) = true -> StronglySorted flt s ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> agree_on (fun x => In x (nh_of ic)) m s ->
  arecog ic i = Some st ->
  abuild budget used st T (sp_ix_of isp (iclear (is_heads isp) M)) = Some e ->
  entry_ok ic s e /\ as_pos (ae_st e) = i.
Proof.
  intros ic s0 ss isp i T M m s st budget used e Hic Hn Hi Hsep Ss Ht Hx HA W Ag Ha Hb.
  destruct (arecog_spec ic i st Ha) as [Hp [_ [_ [_ [_ [Hs [Hok [Hpid _]]]]]]]].
  destruct (shape_ok_nh ic _ Hok) as [_ [HP HN]].
  destruct (strata_sep_cons s0 ss _ Hsep) as [Hh _].
  destruct (a_stratum_rules ic _ _ _ _ s0 isp i st eq_refl Hn Hi Ha) as [Es0 _].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp _].
  pose proof (sp_ix_ag _ _ _ _ _ _ isp T M m Hi Ht Hx HA) as HA1. cbn [sp_heads splan_of] in HA1.
  set (M1 := sp_ix_of isp (iclear (is_heads isp) M)) in *.
  set (m1 := sp_index (splan_of s0) (rm_clear (heads s0) m)) in *.
  assert (W1 : rm_wf m1) by (apply rm_wf_sp_index, rm_wf_clear, W).
  (* the relations the store reads are the state's *)
  assert (A1 : forall x, In x (nh_of ic) -> agree_on (fun y => y = x) m1 s).
  { intros x Hxn y g Hy. subst y. unfold m1. rewrite rm_get_sp_index, rm_get_clear.
    destruct (mem x (heads s0)) eqn:Em; [apply mem_In in Em; exfalso; exact (proj2 (Hh x Em) Hxn) |].
    apply (Ag x g Hxn). }
  unfold abuild in Hb. destruct (secondary_size _ _) as [n|] eqn:Hz; [| discriminate]. injection Hb as <-.
  unfold entry_ok. cbn [ae_st ae_groups]. split; [| exact Hp].
  set (rows := norm (iget M1 (as_pid st))).
  destruct (build_groups_ok (ioracle T M1) (as_sh st) (as_proj st) rows) as [Wg Hg].
  split; [rewrite Hp; exact Ha |]. split; [exact Wg |].
  split; [| unfold gadd; apply gsteps_afacts, afacts_empty].
  intros k v. rewrite Hg.
  assert (Eo : forall f, pair_at (ioracle T M1) (as_sh st) f = pair_at (db_oracle s) (as_sh st) f).
  { intros f. apply pair_at_oracle. intros E r ps Hrp. apply (ioracle_ok T M1 m1 s E r ps HA1 W1), A1, (HN r ps Hrp). }
  rewrite (ccount_ext _ _ (as_sh st) rows k v (fun f _ => Eo f)), (ccount_rel _ _ s).
  apply ccount_perm.
  assert (Hrows : forall f, In f rows <-> In f (rrows (sh_rel (as_sh st)) s)).
  { intros f. unfold rows. rewrite (proj1 (norm_spec _)), rrows_in.
    rewrite (iget_ag T M1 m1 (sh_rel (as_sh st)) (as_pid st) HA1 (Hx _ _ Hpid)).
    exact (A1 _ HP _ f eq_refl). }
  apply NoDup_Permutation; [apply ss_nodup, norm_spec | apply filter_nodup, ss_nodup, Ss | exact Hrows].
Qed.

(** *** A fold stratum *)

Lemma recog_zero_body : forall A r c, recog_zero A r = Some c -> body r = [LNeg A [PWild]].
Proof.
  intros A r c Hz. unfold recog_zero in Hz.
  destruct (ragg r); [discriminate |].
  destruct (body r) as [|l ls] eqn:Eb; [discriminate |].
  destruct l as [| x ps | | |]; try discriminate.
  destruct ps as [|p ps]; [discriminate |]. destruct p; try discriminate.
  destruct ps; [| discriminate]. destruct ls; [| discriminate].
  destruct (head_args r) as [|e es]; [discriminate |].
  destruct e; try discriminate. destruct es; [| discriminate].
  destruct (String.eqb x A) eqn:Ex; [| discriminate]. apply String.eqb_eq in Ex. subst x. reflexivity.
Qed.

Lemma f_serve_set : forall ic s0 ss isp i T M m s e fs,
  icplan_ok ic -> nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m ->
  entry_ok ic s e -> as_f (ae_st e) = Some fs -> fs_pos fs = i ->
  ~ In (as_head (ae_st e)) (flat_map heads (s0 :: ss)) ->
  (forall f, In f (rm_get m (VStr (as_head (ae_st e)))) <-> In f (a_out e)) ->
  forall f, In f (f_out fs e) <-> In f (flat_map (plan_out_i T (sp_ix_of isp (iclear (is_heads isp) M))) (is_iprs isp)).
Proof.
  intros ic s0 ss isp i T M m s e fs Hic Hn Hi Ht Hx HA W [Ha [Wg [Hc Hfa]]] Hf Hfp HnA HrA f.
  set (st := ae_st e) in *. set (A := as_head st) in *. set (G := ae_groups e) in *.
  destruct (arecog_spec ic _ st Ha) as [_ [_ [_ [_ [_ [Hs [_ [_ [Hff _]]]]]]]]].
  rewrite Hf in Hff. symmetry in Hff.
  destruct (find_f_spec _ _ _ _ 0 fs Hff) as [k [ispF [Hk [Hpk [HoF [HrF [Hrec _]]]]]]]. cbn in Hpk.
  rewrite Hfp in Hpk. subst k. rewrite Hn in Hk. injection Hk as <-.
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp _]. rewrite Esp in Hrec. cbn [sp_rules splan_of] in Hrec.
  change (as_head st) with A in Hrec.
  assert (Eout : a_out e = render_a A G) by (unfold a_out; fold st A G; apply render_c_eq, Hfa).
  set (d := a_out e).
  assert (Had : a_facts A G d).
  { intros g. unfold d. rewrite Eout. split; [intros [H _]; exact H |].
    intros H. split; [exact H |]. unfold render_a in H. apply in_map_iff in H as [kg [<- _]]. reflexivity. }
  assert (Wp : gmap_wf (fk_proj (fs_kind fs)) G) by (unfold as_proj in Wg; fold st in Wg; rewrite Hf in Wg; exact Wg).
  assert (Hlen : forall kv g, VMap.find kv G = Some g -> List.length (elems kv) = List.length (sh_args (as_sh st))).
  { intros kv g F. exact (gmap_key_length s _ _ G kv g Wg Hc F). }
  rewrite (stratum_out_iff _ _ (ic_T0 ic) (cp_rd (ic_cp ic)) s0 isp T M m d Hi Ht Hx HA W).
  - unfold f_out, fo. fold st G. unfold recog_fstratum in Hrec.
    destruct s0 as [|rF [|rZ [|]]]; try discriminate; cbn [flat_map]; rewrite ?app_nil_r.
    + destruct (recog_frule A (List.length (sh_args (as_sh st))) rF) as [[h fk]|] eqn:EF; [| discriminate]. injection Hrec as -> -> Ez.
      rewrite <- Ez, app_nil_r. symmetry. apply (frule_iff A _ rF (fs_head fs) (fs_kind fs) G d EF Wp Hlen Had).
    + destruct (recog_frule A (List.length (sh_args (as_sh st))) rF) as [[h fk]|] eqn:EF; [| discriminate].
      destruct (recog_zero A rZ) as [c|] eqn:EZ; [| discriminate].
      destruct (String.eqb (head rZ) h && Nat.eqb (List.length (sh_args (as_sh st))) 0) eqn:Eb; [| discriminate].
      apply andb_true_iff in Eb as [Eh E0]. apply String.eqb_eq in Eh. apply Nat.eqb_eq in E0.
      injection Hrec as -> -> Ez. rewrite <- Ez, !in_app_iff.
      rewrite (frule_iff A _ rF (fs_head fs) (fs_kind fs) G d EF Wp Hlen Had f).
      assert (Hl0 : forall kv g, VMap.find kv G = Some g -> List.length (elems kv) = 0) by (intros kv g F; rewrite (Hlen kv g F); exact E0).
      rewrite (zrule_iff A rZ c G d EZ Hl0 Had f), Eh. tauto.
  - intros r x g Hr Hxr. unfold recog_fstratum in Hrec.
    assert (Hx0 : x = A).
    { destruct s0 as [|rF [|rZ [|]]]; try discriminate; destruct Hr as [<- | Hr].
      - destruct (recog_frule A (List.length (sh_args (as_sh st))) rF) as [[h fk]|] eqn:EF; [| discriminate].
        destruct (recog_frule_spec _ _ _ _ _ EF) as [gs [xs [fe [_ [Eb _]]]]]. rewrite Eb in Hxr.
        destruct Hxr as [-> | []]. reflexivity.
      - destruct Hr.
      - destruct (recog_frule A (List.length (sh_args (as_sh st))) rF) as [[h fk]|] eqn:EF; [| discriminate].
        destruct (recog_frule_spec _ _ _ _ _ EF) as [gs [xs [fe [_ [Eb _]]]]]. rewrite Eb in Hxr.
        destruct Hxr as [-> | []]. reflexivity.
      - destruct Hr as [<- | []]. destruct (recog_frule A (List.length (sh_args (as_sh st))) rF) as [[h fk]|]; [| discriminate].
        destruct (recog_zero A rZ) as [c|] eqn:EZ; [| discriminate].
        rewrite (recog_zero_body _ _ _ EZ) in Hxr. cbn [body_rels] in Hxr. destruct Hxr as [-> | []]. reflexivity. }
    subst x. split; [intros Hin; apply HnA, in_flat_map; exists s0; split; [left; reflexivity | exact Hin] |]. rewrite HrA. unfold d.
    split; [intros H; split; [exact H |] | intros [H _]; exact H].
    rewrite Eout in H. unfold render_a in H. apply in_map_iff in H as [kg [<- _]]. reflexivity.
Qed.
(** *** The heads a served stratum writes *)

Lemma heads_id_in : forall T0 sp is x a, tids T0 (sp_heads sp) = Some is -> In x (sp_heads sp) -> tid T0 x = Some a -> In a is.
Proof.
  intros T0 sp is x a H Hx Ha. apply tids_spec in H. induction H as [|r i rs is Hr H IH]; [destruct Hx |].
  destruct Hx as [<- | Hx]; [left; congruence | right; exact (IH Hx)].
Qed.

Lemma a_stratum_head : forall ic s0 isp i st, nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  arecog ic i = Some st ->
  In (as_aid st) (is_heads isp) /\ tid (ic_T0 ic) (as_head st) = Some (as_aid st) /\ hd_ok ic (as_head st) = true.
Proof.
  intros ic s0 isp i st Hn Hi Ha.
  destruct (a_stratum_rules ic _ _ _ _ s0 isp i st eq_refl Hn Hi Ha) as [Es0 _].
  destruct (arecog_spec ic i st Ha) as [_ [_ [_ [_ [_ [_ [_ [_ [_ Hh]]]]]]]]].
  destruct (hid_of_spec ic _ _ Hh) as [Ok Ht]. split; [| split; assumption].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [_ [_ [_ [Eh _]]]].
  apply (heads_id_in (ic_T0 ic) (splan_of s0) _ (as_head st)); [exact Eh | | exact Ht].
  cbn [sp_heads splan_of]. rewrite Es0. left. reflexivity.
Qed.

Lemma f_stratum_head : forall ic s0 isp i st fs, nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  arecog ic (as_pos st) = Some st -> as_f st = Some fs -> fs_pos fs = i ->
  In (fs_hid fs) (is_heads isp) /\ tid (ic_T0 ic) (fs_head fs) = Some (fs_hid fs) /\ hd_ok ic (fs_head fs) = true.
Proof.
  intros ic s0 isp i st fs Hn Hi Ha Hf Hp.
  destruct (arecog_spec ic _ st Ha) as [_ [_ [_ [_ [_ [_ [_ [_ [Hff _]]]]]]]]].
  rewrite Hf in Hff. symmetry in Hff.
  destruct (find_f_spec _ _ _ _ 0 fs Hff) as [k [ispF [Hk [Hpk [_ [_ [Hrec Hh]]]]]]]. cbn in Hpk.
  rewrite Hp in Hpk. subst k. rewrite Hn in Hk. injection Hk as <-.
  destruct (hid_of_spec ic _ _ Hh) as [Ok Ht]. split; [| split; assumption].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp [_ [_ [Eh _]]]].
  apply (heads_id_in (ic_T0 ic) (splan_of s0) _ (fs_head fs)); [exact Eh | | exact Ht].
  rewrite Esp in Hrec. cbn [sp_rules splan_of sp_heads] in Hrec |- *. unfold recog_fstratum in Hrec.
  destruct s0 as [|rF [|rZ [|]]]; try discriminate.
  - destruct (recog_frule _ _ rF) as [[h fk]|] eqn:EF; [| discriminate]. injection Hrec as <- _ _.
    destruct (recog_frule_spec _ _ _ _ _ EF) as [_ [_ [_ [_ [_ [_ [_ [_ [_ ->]]]]]]]]]. left. reflexivity.
  - destruct (recog_frule _ _ rF) as [[h fk]|] eqn:EF; [| discriminate].
    destruct (recog_zero _ rZ); [| discriminate]. destruct (_ && _); [| discriminate]. injection Hrec as <- _ _.
    destruct (recog_frule_spec _ _ _ _ _ EF) as [_ [_ [_ [_ [_ [_ [_ [_ [_ ->]]]]]]]]]. left. reflexivity.
Qed.

Lemma iget_sp_clear : forall isp M j, iget (sp_ix_of isp (iclear (is_heads isp) M)) j =
  if existsb (Nat.eqb j) (is_heads isp) then [] else iget M j.
Proof. intros isp M j. unfold sp_ix_of. rewrite iget_iindex_cols, iget_iindex, iget_iclear. reflexivity. Qed.

Lemma existsb_eqb_in : forall j l, existsb (Nat.eqb j) l = true <-> In j l.
Proof. intros j l. fold (mem_nat j l). apply mem_nat_iff. Qed.

(** The rows a served stratum leaves: its head's from the store, the
    others' as they were. *)
Lemma serve_frame : forall isp M M2 a js, In a (is_heads isp) -> js = a :: is_heads isp ->
  (forall j, j <> a -> iget M2 j = iget (sp_ix_of isp (iclear (is_heads isp) M)) j) ->
  forall j, ~ In j js -> iget M2 j = iget M j.
Proof.
  intros isp M M2 a js Ha -> H j Hj. rewrite H by (intros E; apply Hj; left; symmetry; exact E).
  rewrite iget_sp_clear. destruct (existsb (Nat.eqb j) (is_heads isp)) eqn:E; [| reflexivity].
  exfalso. apply Hj. right. apply existsb_eqb_in, E.
Qed.

Lemma sync_others : forall js M M2 e, sync_ok M e -> (forall j, ~ In j js -> iget M2 j = iget M j) ->
  sync_ok M2 (e_inval js e).
Proof.
  intros js M M2 e H F. destruct (sync_inval js M e H) as [S I].
  apply (sync_frame M M2 _ S). intros j Hj. apply F, (I j Hj).
Qed.

Lemma hix_ok : forall ic s e fs ki M, entry_ok ic s e -> sync_ok M e -> as_f (ae_st e) = Some fs ->
  hix fs (List.length (sh_args (as_sh (ae_st e)))) (ae_hsync e) (ae_groups e) = Some ki ->
  ki = build_kindex first_key (norm (fo fs (ae_groups e))).
Proof.
  intros ic s e fs ki M [_ [Wg [Hc _]]] [_ Hh] Hf E. unfold hix in E.
  destruct (List.length (sh_args (as_sh (ae_st e)))) as [|[|n]] eqn:Ln; [injection E as <-; reflexivity | | discriminate].
  destruct (fs_zero fs) eqn:Ez; [injection E as <-; reflexivity |].
  destruct (ae_hsync e) as [[[g keys] [ki0|]]|] eqn:Ey; try (injection E as <-; reflexivity).
  destruct (pres_same (fs_kind fs) g (ae_groups e) keys) eqn:Ep; [| injection E as <-; reflexivity].
  injection E as <-. destruct (Hh g keys (Some ki0) eq_refl) as [fs1 [Ef1 [Wy [Uy [Ky [Ry Iy]]]]]].
  rewrite Hf in Ef1. injection Ef1 as <-. rewrite (Iy ki0 eq_refl), Ry. unfold fo. rewrite Ez, !app_nil_r.
  apply (kpatch_ok _ _ (as_proj (ae_st e))); try assumption.
  all: intros kv x Fx; first [rewrite (Ky kv x Fx); exact Ln | rewrite (gmap_key_length s _ _ _ kv x Wg Hc Fx); exact Ln].
Qed.

Lemma aserve_ok : forall cf ic s0 ss isp i T M m s AC served,
  icplan_ok ic -> StronglySorted flt s -> nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  strata_sep (s0 :: ss) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> agree_on (fun x => In x (nh_of ic)) m s ->
  agg_ok ic AC s -> sync_all M AC -> served_ok AC served m (s0 :: ss) ->
  let M0 := iclear (is_heads isp) M in
  let r := aserve cf ic i isp T M M0 AC served in
  agg_ok ic (snd r) s /\
  match fst r with
  | Some (st2, heq, served1) =>
      (exists fs, st2 = iadd fs (T, sp_ix_of isp M0) /\
                  forall f, In f fs <-> In f (flat_map (plan_out_i T (sp_ix_of isp M0)) (is_iprs isp))) /\
      (forall j, heq j = facts_eqb (iget M j) (iget (snd st2) j)) /\
      sync_all (snd st2) (snd r) /\
      ((served1 = served /\ core_in (ac_entries (snd r)) (ac_entries AC)) \/
       (served1 = i :: served /\ (exists st, arecog ic i = Some st) /\
        forall e, In e (ac_entries (snd r)) ->
          (exists e0, In e0 (ac_entries AC) /\ ae_st e = ae_st e0 /\ ae_groups e = ae_groups e0) \/ as_pos (ae_st e) = i))
  | None => ac_entries (snd r) = ac_entries AC
  end.
Proof.
  intros cf ic s0 ss isp i T M m s AC served Hic Ss Hn Hi Hsep Ht Hx HA W Ag HAC HSy HS M0 r. unfold r, aserve.
  set (M1 := sp_ix_of isp M0).
  (* a collect entry served at position [i], from the store [e] *)
  assert (Coll : forall e js, entry_ok ic s e -> as_pos (ae_st e) = i -> js = as_aid (ae_st e) :: is_heads isp ->
     let st2 := a_put T M1 (as_head (ae_st e)) (ae_groups e) in
     (exists fs, st2 = iadd fs (T, M1) /\ forall f, In f fs <-> In f (flat_map (plan_out_i T M1) (is_iprs isp))) /\
     (sync_ok M e -> forall j, a_eq e M (snd st2) j = facts_eqb (iget M j) (iget (snd st2) j)) /\
     (forall j, ~ In j js -> iget (snd st2) j = iget M j) /\
     (sync_ok M e -> sync_ok (snd st2) (e_seta js e))).
  { intros e js Oe Hp Ejs st2.
    pose proof Oe as [Ha [Wg [Hc Hfa]]]. rewrite Hp in Ha.
    destruct (a_stratum_head ic s0 isp i _ Hn Hi Ha) as [Hin [Hta _]].
    assert (Hta' : tid T (as_head (ae_st e)) = Some (as_aid (ae_st e))) by (apply Hx, Hta).
    assert (H0 : iget M1 (as_aid (ae_st e)) = []).
    { unfold M1, M0. rewrite iget_sp_clear. destruct (existsb _ _) eqn:E; [reflexivity |].
      apply Bool.not_true_iff_false in E. exfalso. apply E, existsb_eqb_in, Hin. }
    assert (G : forall j, iget (snd st2) j = if Nat.eqb j (as_aid (ae_st e)) then norm (render_a (as_head (ae_st e)) (ae_groups e)) else iget M1 j)
      by (intros j; unfold st2; apply iget_a_put; assumption).
    assert (F : forall j, ~ In j js -> iget (snd st2) j = iget M j).
    { apply (serve_frame isp M _ (as_aid (ae_st e)) js Hin Ejs). intros j Nj. rewrite G.
      apply Nat.eqb_neq in Nj. rewrite Nj. reflexivity. }
    split; [| split; [| split; [exact F |]]].
    - exists (a_out e). split; [unfold st2; apply a_put_eq, Hfa |].
      intros f. exact (a_serve_set ic s0 ss isp i T M m s e Hic Hn Hi Hsep Ht Hx HA W Ag Oe Hp f).
    - intros [Hya _] j. unfold a_eq. destruct (Nat.eqb j (as_aid (ae_st e))) eqn:Ej; [| reflexivity].
      destruct (ae_async e) as [[g keys]|] eqn:Ey; [| reflexivity].
      destruct (Hya g keys eq_refl) as [Wy [Uy Ry]]. apply Nat.eqb_eq in Ej. subst j.
      rewrite Ry, G, Nat.eqb_refl. apply (a_same_ok _ (as_proj (ae_st e))); assumption.
    - intros Sy. destruct (sync_others js M (snd st2) e Sy F) as [_ Hh]. split.
      + intros g keys E. cbn [e_seta ae_async ae_st ae_groups] in E |- *. injection E as <- <-.
        split; [exact Wg |]. split; [intros; reflexivity |]. rewrite G, Nat.eqb_refl. reflexivity.
      + intros g keys ox E. exact (Hh g keys ox E). }
  destruct (find_a i (ac_entries AC)) as [e|] eqn:Fa.
  - destruct (find_a_spec i _ e Fa) as [He Hp].
    destruct (Coll e (as_aid (ae_st e) :: is_heads isp) (HAC e He) Hp eq_refl) as [Hst [Heq [F Hse]]].
    cbn [fst snd ac_entries].
    assert (Cin : forall x, In x (aupd (sel_a i) (e_seta (as_aid (ae_st e) :: is_heads isp)) (e_inval (as_aid (ae_st e) :: is_heads isp)) (ac_entries AC)) ->
               (x = e_seta (as_aid (ae_st e) :: is_heads isp) e) \/ (exists e0, In e0 (ac_entries AC) /\ x = e_inval (as_aid (ae_st e) :: is_heads isp) e0)).
    { intros x Hx0. destruct (aupd_in _ _ _ _ x Hx0) as [[e1 [F1 ->]] | R0]; [left | right; exact R0].
      unfold find_a in Fa. rewrite Fa in F1. injection F1 as <-. reflexivity. }
    split.
    + apply (agg_ok_core ic AC _ s HAC). intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]].
      * exists e. split; [exact He | split; reflexivity].
      * exists e0. split; [exact He0 | split; reflexivity].
    + split; [exact Hst |]. split; [exact (Heq (HSy e He)) |]. split.
      * intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]]; [exact (Hse (HSy e He)) |].
        exact (sync_others _ M _ e0 (HSy e0 He0) F).
      * right. split; [reflexivity |]. split; [exists (ae_st e); rewrite <- Hp; exact (proj1 (HAC e He)) |].
        intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]]; [right; exact Hp |].
        left. exists e0. split; [exact He0 | split; reflexivity].
  - destruct (mem_nat i (cf_hints cf)).
    + destruct (mem_nat i (ac_refused AC)); [cbn; split; [exact HAC | reflexivity] |].
      destruct (arecog ic i) as [st|] eqn:Ea; [| cbn; split; [exact HAC | reflexivity]].
      destruct (abuild (cf_budget cf) (aused (ac_entries AC)) st T M1) as [e|] eqn:Eb.
      * destruct (abuild_ok ic s0 ss isp i T M m s st _ _ e Hic Hn Hi Hsep Ss Ht Hx HA W Ag Ea Eb) as [Oe Pe].
        assert (Est : ae_st e = st /\ ae_async e = None /\ ae_hsync e = None).
        { unfold abuild in Eb. destruct (secondary_size _ _); [| discriminate]. injection Eb as <-. auto. }
        destruct Est as [Est [Ey Eh]].
        assert (Se : sync_ok M e) by (split; intros; congruence).
        rewrite <- Est.
        destruct (Coll e (as_aid (ae_st e) :: is_heads isp) Oe Pe eq_refl) as [Hst [Heq [F Hse]]].
        cbn [fst snd ac_entries]. split.
        -- intros x [<- | Hx0]; [exact Oe |]. apply in_map_iff in Hx0 as [e0 [<- He0]].
           destruct (HAC e0 He0) as [A1 [A2 [A3 A4]]]. split; [exact A1 | split; [exact A2 | split; assumption]].
        -- split; [exact Hst |]. split; [exact (Heq Se) |]. split.
           ++ intros x [<- | Hx0]; [exact (Hse Se) |]. apply in_map_iff in Hx0 as [e0 [<- He0]].
              exact (sync_others _ M _ e0 (HSy e0 He0) F).
           ++ right. split; [reflexivity |]. split; [eexists; reflexivity |].
              intros x [<- | Hx0]; [right; exact Pe |]. apply in_map_iff in Hx0 as [e0 [<- He0]].
              left. exists e0. split; [exact He0 | split; reflexivity].
      * cbn [fst snd ac_entries]. split; [exact HAC | reflexivity].
    + destruct (find_fe i (ac_entries AC)) as [e|] eqn:Ff; [| cbn; split; [exact HAC | reflexivity]].
      destruct (find_fe_spec i _ e Ff) as [He [fs0 [Hf0 Hp0]]]. rewrite Hf0.
      destruct (mem_nat (as_pos (ae_st e)) served) eqn:Ms; [| cbn; split; [exact HAC | reflexivity]].
      apply mem_nat_iff in Ms. destruct (HS e He Ms) as [HnA HrA].
      pose proof (HAC e He) as Oe. pose proof Oe as [Ha [Wg [Hc Hfa]]].
      destruct (f_stratum_head ic s0 isp i _ fs0 Hn Hi Ha Hf0 Hp0) as [Hin [Hth _]].
      assert (Hth' : tid T (fs_head fs0) = Some (fs_hid fs0)) by (apply Hx, Hth).
      set (js := fs_hid fs0 :: is_heads isp).
      set (st2 := f_put T M1 fs0 (ae_groups e)).
      assert (H0 : iget M1 (fs_hid fs0) = []).
      { unfold M1, M0. rewrite iget_sp_clear. destruct (existsb _ _) eqn:E; [reflexivity |].
        apply Bool.not_true_iff_false in E. exfalso. apply E, existsb_eqb_in, Hin. }
      assert (G : forall j, iget (snd st2) j = if Nat.eqb j (fs_hid fs0) then norm (fo fs0 (ae_groups e)) else iget M1 j)
        by (intros j; unfold st2; apply iget_f_put; assumption).
      assert (F : forall j, ~ In j js -> iget (snd st2) j = iget M j).
      { apply (serve_frame isp M _ (fs_hid fs0) js Hin eq_refl). intros j Nj. rewrite G.
        apply Nat.eqb_neq in Nj. rewrite Nj. reflexivity. }
      assert (Cin : forall x, In x (aupd (sel_f i) (e_seth js (hix fs0 (List.length (sh_args (as_sh (ae_st e)))) (ae_hsync e) (ae_groups e))) (e_inval js) (ac_entries AC)) ->
                 (x = e_seth js (hix fs0 (List.length (sh_args (as_sh (ae_st e)))) (ae_hsync e) (ae_groups e)) e) \/ (exists e0, In e0 (ac_entries AC) /\ x = e_inval js e0)).
      { intros x Hx0. destruct (aupd_in _ _ _ _ x Hx0) as [[e1 [F1 ->]] | R0]; [left | right; exact R0].
        unfold find_fe in Ff. rewrite Ff in F1. injection F1 as <-. reflexivity. }
      cbn [fst snd ac_entries]. split.
      * apply (agg_ok_core ic AC _ s HAC). intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]].
        -- exists e. split; [exact He | split; reflexivity].
        -- exists e0. split; [exact He0 | split; reflexivity].
      * split.
        { exists (f_out fs0 e). split; [unfold st2; apply f_put_eq |].
          intros f. exact (f_serve_set ic s0 ss isp i T M m s e fs0 Hic Hn Hi Ht Hx HA W Oe Hf0 Hp0 HnA HrA f). }
        split.
        { intros j. unfold h_eq. destruct (Nat.eqb j (fs_hid fs0)) eqn:Ej; [| reflexivity].
          destruct (fs_zero fs0) eqn:Ez; [reflexivity |].
          destruct (ae_hsync e) as [[[g keys] ox]|] eqn:Ey; [| reflexivity].
          destruct (proj2 (HSy e He) g keys ox Ey) as [fs1 [Ef1 [Wy [Uy [_ [Ry _]]]]]].
          rewrite Hf0 in Ef1. injection Ef1 as <-. apply Nat.eqb_eq in Ej. subst j.
          rewrite Ry, G, Nat.eqb_refl. unfold fo. rewrite Ez, !app_nil_r.
          apply (f_same_ok _ _ (as_proj (ae_st e))); assumption. }
        split.
        { intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]]; [| exact (sync_others _ M _ e0 (HSy e0 He0) F)].
          destruct (sync_others js M (snd st2) e (HSy e He) F) as [Hy _]. split.
          - intros g keys E. exact (Hy g keys E).
          - intros g keys ox E. cbn [e_seth ae_hsync ae_st ae_groups] in E |- *. injection E as <- <- <-.
            exists fs0. split; [exact Hf0 |]. split; [exact Wg |]. split; [intros; reflexivity |].
            split; [intros kv x Fx; exact (gmap_key_length s _ _ _ kv x Wg Hc Fx) |].
            rewrite G, Nat.eqb_refl. split; [reflexivity |]. intros ki Ek.
            exact (hix_ok ic s e fs0 ki M (HAC e He) (HSy e He) Hf0 Ek). }
        left. split; [reflexivity |]. intros x Hx0. destruct (Cin x Hx0) as [-> | [e0 [He0 ->]]].
        -- exists e. split; [exact He | split; reflexivity].
        -- exists e0. split; [exact He0 | split; reflexivity].
Qed.

Lemma served_ok_skip : forall AC served m s0 ss, served_ok AC served m (s0 :: ss) -> served_ok AC served m ss.
Proof.
  intros AC served m s0 ss H e He Hp. destruct (H e He Hp) as [N R]. split; [| exact R].
  intros Hin. apply N. cbn [flat_map]. apply in_app_iff. right. exact Hin.
Qed.

(** The relations an entry's synced rows belong to are the strata's. *)
Lemma sync_ids_rel : forall ic s e j, entry_ok ic s e -> In j (sync_ids e) ->
  exists y, tid (ic_T0 ic) y = Some j /\ hd_ok ic y = true.
Proof.
  intros ic s e j [Ha _] Hj. unfold sync_ids in Hj. apply in_app_iff in Hj as [Hj | Hj].
  - destruct (ae_async e); [| destruct Hj]. destruct Hj as [<- | []].
    destruct (arecog_spec ic _ _ Ha) as [_ [_ [_ [_ [_ [_ [_ [_ [_ Hh]]]]]]]]].
    destruct (hid_of_spec ic _ _ Hh) as [Ok Ht]. exists (as_head (ae_st e)). auto.
  - destruct (as_f (ae_st e)) as [fs|] eqn:Ef; [| destruct Hj]. destruct (ae_hsync e); [| destruct Hj].
    destruct Hj as [<- | []].
    destruct (arecog_spec ic _ _ Ha) as [_ [_ [_ [_ [_ [_ [_ [_ [Hff _]]]]]]]]].
    rewrite Ef in Hff. symmetry in Hff. destruct (find_f_spec _ _ _ _ 0 fs Hff) as [_ [_ [_ [_ [_ [_ [_ Hh]]]]]]].
    destruct (hid_of_spec ic _ _ Hh) as [Ok Ht]. exists (fs_head fs). auto.
Qed.

(** Every row an entry claims and no step writes stays as it was. *)
Lemma sync_all_frame : forall ic s M M' AC, agg_ok ic AC s -> sync_all M AC ->
  (forall y j, tid (ic_T0 ic) y = Some j -> hd_ok ic y = true -> iget M' j = iget M j) -> sync_all M' AC.
Proof.
  intros ic s M M' AC HAC HS F e He. apply (sync_frame M M' e (HS e He)). intros j Hj.
  destruct (sync_ids_rel ic s e j (HAC e He) Hj) as [y [Hy Ok]]. exact (F y j Hy Ok).
Qed.

(** ** The run with the cache is the run *)

(** What [irun_agg] needs of its runner: on a stratum of the program, with
    the map holding the state [s]'s facts of the state relations and indexes
    the stratum would build, the stratum's result as [istratum], a memo
    [rcache_ok] keeps, and its own cache standing for [s] ([P]) after as
    before. *)
Definition run_ok {X : Type} (ic : icplan) (P : X -> db -> Prop) (run : srun X) : Prop :=
  forall fuel s0 isp T M m K x cache R hint s,
    isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
    tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m ->
    (forall y, In y (heads s0) -> ~ In y (nh_of ic)) -> agree_on (fun y => In y (nh_of ic)) m s ->
    rcache_ok K -> P x s -> hint_ok hint (iclear (is_heads isp) M) ->
    fst (fst (fst (fst (run fuel isp T (iclear (is_heads isp) M) K x cache R hint)))) = istratum fuel isp T (iclear (is_heads isp) M) /\
    rcache_ok (snd (fst (fst (fst (run fuel isp T (iclear (is_heads isp) M) K x cache R hint))))) /\
    P (snd (fst (fst (run fuel isp T (iclear (is_heads isp) M) K x cache R hint)))) s.

Lemma run_sec_ok : forall ic budget allowed, run_ok ic (fun _ _ => True) (run_sec budget allowed).
Proof.
  intros ic budget allowed fuel s0 isp T M m K x cache R hint s _ _ _ _ _ _ _ HK _ Hh. unfold run_sec.
  rewrite (istratum_secondary_h_eq budget allowed fuel isp T _ K cache R hint Hh).
  destruct (istratum_secondary_eq budget allowed fuel isp T (iclear (is_heads isp) M) K cache R HK) as [E1 E2].
  destruct (istratum_secondary budget allowed fuel isp T (iclear (is_heads isp) M) K cache R) as [[[res K'] c'] R'].
  cbn [fst snd] in E1, E2 |- *. split; [exact E1 | split; [exact E2 | exact I]].
Qed.

Theorem irun_agg_eq : forall X (run : srun X) (P : X -> db -> Prop) ic cf fuel s ss isps i DS T M m K x cache R AC served,
  run_ok ic P run ->
  icplan_ok ic -> StronglySorted flt s ->
  Forall2 (fun s0 isp => isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp) ss isps ->
  (forall k, nth_error isps k = nth_error (ic_isps ic) (i + k)) ->
  strata_sep ss (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m ->
  agree_on (fun y => In y (nh_of ic)) m s ->
  rcache_ok K -> P x s -> agg_ok ic AC s -> sync_all M AC -> served_ok AC served m ss ->
  let r := irun_agg run cf ic fuel i isps DS T M K x cache R AC served in
  fst (fst (fst (fst (fst r)))) = irun fuel i isps DS T M /\
  rcache_ok (snd (fst (fst (fst (fst r))))) /\
  P (snd (fst (fst (fst r)))) s /\
  agg_ok ic (snd r) s /\
  match fst (fst (fst (fst (fst r)))) with Some (T', Mf) => tab_ok T' /\ tab_ext (ic_T0 ic) T' /\ sync_all Mf (snd r) | None => True end.
Proof.
  intros X run P ic cf fuel s ss isps i DS T M m K xc cache R AC served Hrun Hic Ss H.
  revert i DS T M m K xc cache R AC served.
  induction H as [|s0 isp ss isps Hi H IH]; intros i DS T M m K xc cache R AC served Hpos Hsep Ht Hx HA W Kd Ag HK HP HAC HSy HS.
  { cbn. split; [reflexivity | split; [exact HK | split; [exact HP | split; [exact HAC | split; [exact Ht | split; [exact Hx | exact HSy]]]]]]. }
  assert (Hn : nth_error (ic_isps ic) i = Some isp).
  { pose proof (Hpos 0) as H0. rewrite Nat.add_0_r in H0. cbn in H0. rewrite <- H0. reflexivity. }
  assert (Hpos' : forall k, nth_error isps k = nth_error (ic_isps ic) (S i + k)).
  { intros k. pose proof (Hpos (S k)) as H0. cbn [nth_error] in H0. rewrite H0. f_equal. lia. }
  destruct (strata_sep_cons s0 ss _ Hsep) as [Hh [Hrd Hsep']].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp [_ [_ [Eh _]]]].
  cbv zeta. cbn [irun_agg irun]. destruct (NatSet.mem i DS) eqn:Hm.
  2: { apply (IH (S i) DS T M m); try assumption. apply (served_ok_skip AC served m s0 ss HS). }
  set (M0 := iclear (is_heads isp) M).
  assert (HA0 : iag T M0 (rm_clear (heads s0) m)).
  { apply (iclear_ag T M m (heads s0)); [exact Ht | exact HA |]. exact (tids_ext _ T _ _ Hx Eh). }
  (* what any evaluation of this stratum leaves *)
  assert (Step : forall T1 M2, istratum fuel isp T M0 = Some (T1, M2) ->
    exists m1, stratum_m fuel (splan_of s0) (rm_clear (heads s0) m) = Some m1 /\
      tab_ok T1 /\ tab_ext T T1 /\ iag T1 M2 m1 /\ rm_wf m1 /\ keyed m1 /\
      (forall x, ~ In x (heads s0) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x)))).
  { intros T1 M2 E. pose proof (istratum_ag fuel _ _ _ _ _ _ isp T M0 _ Hi eq_refl (rm_wf_clear _ _ W) (keyed_clear _ _ Kd) Ht Hx HA0) as G. rewrite E in G.
    change (map compile_rule s0) with (map compile_rule (sp_rules (splan_of s0))) in G.
    rewrite stratum_mp_eq in G.
    destruct (stratum_m fuel (splan_of s0) (rm_clear (heads s0) m)) as [m1|] eqn:Es; [| contradiction].
    destruct G as [Ht1 [Hx1 HA1]]. destruct (stratum_step fuel s0 m m1 W Kd Es) as [W1 [K1 [F1 _]]].
    exists m1. auto 8. }
  assert (Agn : forall m1, (forall x, ~ In x (heads s0) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))) ->
    agree_on (fun x => In x (nh_of ic)) m1 s).
  { intros m1 F1 x f Hx0. rewrite (F1 x). - exact (Ag x f Hx0). - intros Hxh. exact (proj2 (Hh x Hxh) Hx0). }
  (* the claimed rows of relations the stratum does not define stay *)
  assert (Keep : forall T1 M2 m1 AC1, stratum_m fuel (splan_of s0) (rm_clear (heads s0) m) = Some m1 ->
    tab_ext T T1 -> iag T1 M2 m1 -> agg_ok ic AC1 s -> sync_all M AC1 ->
    sync_all M2 (ainval (is_heads isp) AC1)).
  { intros T1 M2 m1 AC1 Es Hx1 HA1 HAC1 HSy1 x Hx0.
    destruct (proj2 (ainval_spec (is_heads isp) M AC1 HSy1) x Hx0) as [S [e [He I]]]. apply (sync_frame M M2 _ S). intros j Hj.
    destruct (I j Hj) as [Hj0 Nj]. destruct (sync_ids_rel ic s e j (HAC1 e He) Hj0) as [y [Hy _]].
    assert (Ny : ~ In y (heads s0)).
    { intros C. apply Nj. apply (heads_id_in (ic_T0 ic) (splan_of s0) _ y); [exact Eh | exact C | exact Hy]. }
    rewrite (iget_ag T1 M2 m1 y j HA1 (Hx1 _ _ (Hx _ _ Hy))), (iget_ag T M m y j HA (Hx _ _ Hy)).
    rewrite (stratum_m_other fuel s0 _ m1 y (keyed_clear _ _ Kd) Es Ny), rm_get_clear.
    destruct (mem y (heads s0)) eqn:E; [apply mem_iff in E; contradiction | reflexivity]. }
  (* the indexes the stores hold are those the stratum would build *)
  assert (Hints : forall AC1, sync_all M AC1 -> hint_ok (ahint (ac_entries AC1) (is_heads isp)) M0).
  { intros AC1 HSy1 j ki fs Hjq Fq.
    assert (Gq : forall es, (forall e, In e es -> sync_ok M e) -> ahint es (is_heads isp) j = Some ki ->
                 exists e fs0 g keys, In e es /\ as_f (ae_st e) = Some fs0 /\ fs_hid fs0 = j /\ ~ In j (is_heads isp) /\
                   ae_hsync e = Some (g, keys, Some ki)).
    { induction es as [|e es IHes]; intros Hsq Haq; [discriminate |].
      assert (Restq : ahint es (is_heads isp) j = Some ki -> exists e0 fs0 g keys, In e0 (e :: es) /\ as_f (ae_st e0) = Some fs0 /\
                       fs_hid fs0 = j /\ ~ In j (is_heads isp) /\ ae_hsync e0 = Some (g, keys, Some ki)).
      { intros H0q. destruct (IHes (fun x Hx => Hsq x (or_intror Hx)) H0q) as [e0 [fs0 [g [keys [He0q Rrq]]]]].
        exists e0, fs0, g, keys. split; [right; exact He0q | exact Rrq]. }
      cbn [ahint] in Haq. destruct (as_f (ae_st e)) as [fs0|] eqn:Efq; [| exact (Restq Haq)].
      destruct (ae_hsync e) as [[[g keys] [ki0|]]|] eqn:Eyq; try exact (Restq Haq).
      destruct (Nat.eqb (fs_hid fs0) j && negb (mem_nat j (is_heads isp))) eqn:Ebq; [| exact (Restq Haq)].
      injection Haq as <-. apply andb_true_iff in Ebq as [E1q E2q]. apply Nat.eqb_eq in E1q. apply negb_true_iff in E2q.
      exists e, fs0, g, keys. split; [left; reflexivity |]. split; [exact Efq |]. split; [exact E1q |].
      split; [intros C; apply mem_nat_iff in C; congruence | exact Eyq]. }
    destruct (Gq (ac_entries AC1) HSy1 Hjq) as [e [fs0 [g [keys [Heq [Efq [Ehq [Njq Eyq]]]]]]]].
    destruct (proj2 (HSy1 e Heq) g keys (Some ki) Eyq) as [fs1q [Ef1q [_ [_ [_ [_ Ikq]]]]]].
    rewrite Efq in Ef1q. injection Ef1q as <-. rewrite (Ikq ki eq_refl), Ehq.
    assert (Genq : forall l M1, ~ In j l -> NMap.find j (fold_left (fun M i => iset_id M i (Rows [], None)) l M1) = NMap.find j M1).
    { induction l as [|i0 l IHl]; intros M1 Nl; [reflexivity |]. cbn [fold_left].
      rewrite IHl by (intros C; apply Nl; right; exact C). unfold iset_id. rewrite NMapF.add_neq_o; [reflexivity |].
      intros E. apply Nl. left. exact E. }
    assert (Fmq : NMap.find j M = Some (fs, None)) by (rewrite <- Fq; unfold M0, iclear; symmetry; apply Genq, Njq).
    unfold iget. rewrite Fmq. reflexivity. }
  (* a stratum evaluated as before *)
  assert (Plain : forall AC1, agg_ok ic AC1 s -> sync_all M AC1 -> served_ok AC1 served m (s0 :: ss) ->
    let r := let '(result, K1, x1, c1, R1) := run fuel isp T M0 K xc cache R (ahint (ac_entries AC1) (is_heads isp)) in
             match result with
             | Some (T1, M2) =>
                 let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp) in
                 irun_agg run cf ic fuel (S i) isps (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
                   T1 M2 K1 x1 c1 R1 (ainval (is_heads isp) AC1) served
             | None => ((None, K1), x1, c1, R1, AC1)
             end in
    fst (fst (fst (fst (fst r)))) = match istratum fuel isp T M0 with
                              | Some (T1, M1) => irun fuel (S i) isps (fold_left (fun ds hr => ds_addl (snd hr) ds)
                                   (filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp)) DS) T1 M1
                              | None => None
                              end /\
    rcache_ok (snd (fst (fst (fst (fst r))))) /\ P (snd (fst (fst (fst r)))) s /\ agg_ok ic (snd r) s /\
    match fst (fst (fst (fst (fst r)))) with Some (T', Mf) => tab_ok T' /\ tab_ext (ic_T0 ic) T' /\ sync_all Mf (snd r) | None => True end).
  { intros AC1 HAC1 HSy1 HS1. cbv zeta.
    destruct (Hrun fuel s0 isp T M m K xc cache R (ahint (ac_entries AC1) (is_heads isp)) s Hi Ht Hx HA W
                (fun y Hy => proj2 (Hh y Hy)) Ag HK HP (Hints AC1 HSy1)) as [E1 [HK1 HP1]].
    fold M0 in E1, HK1, HP1.
    destruct (run fuel isp T M0 K xc cache R (ahint (ac_entries AC1) (is_heads isp))) as [[[[result K1] x1] c1] R1].
    cbn [fst snd] in E1, HK1, HP1. rewrite <- E1. cbv beta iota.
    destruct result as [[T1 M2]|];
      [| cbn; split; [reflexivity |]; split; [exact HK1 |]; split; [exact HP1 |]; split; [exact HAC1 | exact I]].
    destruct (Step T1 M2 (eq_sym E1)) as [m1 [Es [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]]].
    apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1) | | |].
    - exact (agg_ok_core ic AC1 (ainval (is_heads isp) AC1) s HAC1 (proj1 (ainval_spec (is_heads isp) M AC1 HSy1))).
    - exact (Keep T1 M2 m1 AC1 Es Hx1 HA1 HAC1 HSy1).
    - apply (served_ok_core AC1 (ainval (is_heads isp) AC1) served m1 ss);
        [| exact (proj1 (ainval_spec (is_heads isp) M AC1 HSy1))].
      intros e He Hp. destruct (HS1 e He Hp) as [N R0].
      split; [intros Hin; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin |].
      intros f. rewrite F1; [exact (R0 f) |]. intros Hin. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin. }
  destruct (sp_own (is_sp isp)) eqn:Ho.
  { (* recursive: as before *)
    exact (Plain AC HAC HSy HS). }
  destruct fuel as [|f0].
  { (* no fuel: the evaluator stops *)
    exact (Plain AC HAC HSy HS). }
  pose proof (aserve_ok cf ic s0 ss isp i T M m s AC served Hic Ss Hn Hi Hsep Ht Hx HA W Ag HAC HSy HS) as Sv.
  cbv zeta in Sv. fold M0 in Sv.
  destruct (aserve cf ic i isp T M M0 AC served) as [sv AC1] eqn:Ea. cbn [fst snd] in Sv. destruct Sv as [HAC1 Sv].
  destruct sv as [[[st2 heq] served1]|].
  - (* served *)
    destruct Sv as [[fs [-> Hfs]] [Heq [HSy1 Hsv]]].
    assert (Ei : istratum (S f0) isp T M0 = Some (iadd fs (T, sp_ix_of isp M0))).
    { rewrite (istratum_plain f0 isp T M0 Ho). f_equal. symmetry. apply iadd_set, Hfs. }
    rewrite Ei. destruct (iadd fs (T, sp_ix_of isp M0)) as [T1 M2] eqn:Eadd. cbn [snd] in Heq, HSy1.
    replace (filter (fun hr => negb (heq (fst hr))) (is_hrd isp))
      with (filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp))
      by (apply filter_ext; intros hr; rewrite Heq; reflexivity).
    destruct (Step T1 M2 Ei) as [m1 [Es [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]]].
    apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1) |].
    (* the served collect relations *)
    assert (Hrows : forall h g, In h (heads s0) ->
      (In g (rm_get m1 (VStr h)) <-> In g fs /\ fst g = h)).
    { intros h g Hh0. assert (Ho' : reads_own s0 = false) by (rewrite Esp in Ho; exact Ho).
      rewrite (stratum_head_rows f0 s0 m m1 Ho' W Es h g Hh0).
      rewrite <- (plan_outs_iff _ _ _ _ s0 isp T M m Hi Ht Hx HA W Kd g). fold M0. rewrite <- Hfs. reflexivity. }
    assert (Old : forall e e0, In e0 (ac_entries AC) -> ae_st e = ae_st e0 -> ae_groups e = ae_groups e0 ->
      In (as_pos (ae_st e)) served ->
      ~ In (as_head (ae_st e)) (flat_map heads ss) /\ forall f, In f (rm_get m1 (VStr (as_head (ae_st e)))) <-> In f (a_out e)).
    { intros e e0 He0 Es0 Eg0 Hp. rewrite Es0 in Hp. destruct (HS e0 He0 Hp) as [N R0].
      assert (Eo : a_out e = a_out e0) by (unfold a_out; rewrite Es0, Eg0; reflexivity).
      rewrite Es0, Eo. split; [intros Hin'; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin' |].
      intros f. rewrite F1; [exact (R0 f) |]. intros Hin'. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin'. }
    intros e He Hp. destruct Hsv as [[-> Cn] | [-> [[st Hst] Hin]]].
    + destruct (Cn e He) as [e0 [He0 [Es0 Eg0]]]. exact (Old e e0 He0 Es0 Eg0 Hp).
    + destruct (Nat.eq_dec (as_pos (ae_st e)) i) as [Epi | Npi].
      * (* served here *)
        destruct (HAC1 e He) as [Ha0 _]. rewrite Epi in Ha0.
        destruct (a_stratum_rules ic _ _ _ _ s0 isp i _ eq_refl Hn Hi Ha0) as [Es0 _].
        assert (HhA : In (as_head (ae_st e)) (heads s0)) by (rewrite Es0; left; reflexivity).
        split; [exact (proj1 (Hh _ HhA)) |].
        intros f. rewrite (Hrows _ f HhA).
        pose proof (a_serve_set ic s0 ss isp i T M m s e Hic Hn Hi Hsep Ht Hx HA W Ag (HAC1 e He) Epi f) as AS. fold M0 in AS.
        rewrite (Hfs f), <- AS.
        split; [intros [H0 _]; exact H0 | intros H0; split; [exact H0 |]].
        rewrite (a_out_eq ic s e (HAC1 e He)) in H0. unfold render_a in H0. apply in_map_iff in H0 as [kg [<- _]]. reflexivity.
      * destruct (Hin e He) as [[e0 [He0 [Es0 Eg0]]] | Epi]; [| contradiction].
        destruct Hp as [Epi | Hp]; [congruence |]. exact (Old e e0 He0 Es0 Eg0 Hp).
  - (* not served: as before *)
    assert (HSy1 : sync_all M AC1) by (intros e He; rewrite Sv in He; exact (HSy e He)).
    assert (HS1 : served_ok AC1 served m (s0 :: ss)) by (intros e He; rewrite Sv in He; exact (HS e He)).
    exact (Plain AC1 HAC1 HSy1 HS1).
Qed.

(** ** A tick on ids, with the cache *)

(** The tick with the stores, the strata they do not serve run by [run]
    with its own cache [x]. *)
Definition citick_go_aggx {X : Type} (run : srun X) (cf : aconf) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (x : X) (cache : secondary_cache) (R : rec_cache)
  (AC : acache)
  : ((((option id_result * rcache) * X) * secondary_cache) * rec_cache) * acache :=
  let cp := ic_cp ic in
  let irs := fact_rels inputs in
  let (T1, M1) := iadd inputs (T, M) in
  let '(result, K', x1, c1, R', AC') := irun_agg run cf ic fuel 0 (ic_isps ic)
    (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 K x cache R AC [] in
  match result with
  | Some (T2, Mf) =>
      let Mi := iindex (ic_nix ic) Mf in
      let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
      let '(T3, M2, ad, rm, ch) := next_step_qk c1 q T2 Mi (ic_icns ic) Mi in
      let (T4, M3) := iclear_n T3 irs M2 in
      let adds := norm ad in let dels := norm ([] ++ rm) in
      ((Some (T4, M3, [] ++ ch ++ irs, adds, dels, norm (flat_map (iget Mf) (ic_outs ic)), Mf), K'),
       x1, secondary_without irs c1, R', AC')
  | None => ((None, K'), x1, [], [], AC')
  end.

Definition citick_go_agg (cf : aconf) (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (cache : secondary_cache) (R : rec_cache) (AC : acache)
  : ((option id_result * rcache) * secondary_cache) * rec_cache * acache :=
  match cf_hints cf with
  | [] => (citick_go_secondary budget ic Po fuel T M chd inputs K cache R, acache_empty)
  | _ :: _ =>
      let cp := ic_cp ic in
      let irs := fact_rels inputs in
      let (T1, M1) := iadd inputs (T, M) in
      let '(result, K', c1, R', AC') := irun_agg_sec cf ic budget (secondary_allowed ic) fuel 0 (ic_isps ic)
        (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 K cache R AC [] in
      match result with
      | Some (T2, Mf) =>
          let Mi := iindex (ic_nix ic) Mf in
          let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
          let '(T3, M2, ad, rm, ch) := next_step_qk c1 q T2 Mi (ic_icns ic) Mi in
          let (T4, M3) := iclear_n T3 irs M2 in
          let adds := norm ad in let dels := norm ([] ++ rm) in
          ((Some (T4, M3, [] ++ ch ++ irs, adds, dels, norm (flat_map (iget Mf) (ic_outs ic)), Mf), K'),
           secondary_without irs c1, R', AC')
      | None => ((None, K'), [], [], AC')
      end
  end.

(** It is [citick_go_aggx] with [run_sec]. *)
Lemma citick_go_agg_run : forall cf budget ic Po fuel T M chd inputs K cache R AC, cf_hints cf <> [] ->
  citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC =
  let '(res, K', _, c', R', AC') :=
    citick_go_aggx (run_sec budget (secondary_allowed ic)) cf ic Po fuel T M chd inputs K tt cache R AC in
  ((res, K'), c', R', AC').
Proof.
  intros cf budget ic Po fuel T M chd inputs K cache R AC Hh. unfold citick_go_agg, citick_go_aggx.
  destruct (cf_hints cf) as [|h0 hs]; [contradiction |]. cbv zeta.
  destruct (iadd inputs (T, M)) as [T1 M1]. rewrite irun_agg_sec_run.
  destruct (irun_agg (run_sec budget (secondary_allowed ic)) cf ic fuel 0 (ic_isps ic) _ T1 M1 K tt cache R AC [])
    as [[[[[result K'] u] c1] R'] AC'].
  destruct result as [[T2 Mf]|]; [| reflexivity].
  destruct (next_step_qk c1 _ T2 _ (ic_icns ic) _) as [[[[T3 M2] ad] rm] ch].
  destruct (iclear_n T3 (fact_rels inputs) M2). reflexivity.
Qed.

Lemma forall2_map_l : forall {A B C : Type} (f : A -> B) (P : B -> C -> Prop) l1 l2,
  Forall2 P (map f l1) l2 -> Forall2 (fun a c => P (f a) c) l1 l2.
Proof.
  intros A B C f P l1. induction l1 as [|a l1 IH]; intros l2 H; cbn in H.
  - inversion H. constructor.
  - inversion H as [| x y l l' Hxy Hr]; subst. constructor; [exact Hxy | apply IH, Hr].
Qed.

Lemma strata_forall2 : forall ic p, icplan_ok ic -> ic_cp ic = cplan_of p ->
  Forall2 (fun s0 isp => isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp)
    (strata p) (ic_isps ic).
Proof.
  intros ic p Hic Hcp. pose proof Hic as [_ [F _]].
  assert (Ec : cp_strata (ic_cp ic) = map (fun s0 => (splan_of s0, map compile_rule s0)) (strata p)).
  { rewrite Hcp. unfold cplan_of, plans_of. cbn [cp_strata iplan_of ip_strata]. rewrite map_map. reflexivity. }
  rewrite Ec in F. exact (forall2_map_l _ _ _ _ F).
Qed.

(** The next step writes only the next rules' relations. *)
Lemma icns_other : forall ic p y j, icplan_ok ic -> ic_cp ic = cplan_of p -> tid (ic_T0 ic) y = Some j -> hd_ok ic y = true ->
  forall icn, In icn (ic_icns ic) -> np_rel (cn_np (icn_cn icn)) <> y /\ icn_id icn <> Some j.
Proof.
  intros ic p y j Hic Hcp Hy Ok icn Hin. pose proof Hic as [HT0 [_ [Hcn _]]].
  rewrite Hcn in Hin. apply in_map_iff in Hin as [cn [<- Hcn0]].
  unfold icn_of, icnplan_of. cbn [icn_cn icn_id].
  assert (Hnh : In (np_rel (cn_np cn)) (nh_of ic)).
  { unfold nh_of. rewrite Hcp in Hcn0 |- *. cbn [cplan_of cp_next cp_ip] in Hcn0 |- *.
    apply in_map_iff in Hcn0 as [np [<- Hnp]]. cbn [cplan_of cp_ip iplan_of ip_next ip_nh] in Hnp |- *.
    apply in_map_iff in Hnp as [x [<- Hx]]. exact Hx. }
  unfold hd_ok in Ok. apply andb_true_iff in Ok as [_ Ok]. apply negb_true_iff in Ok.
  assert (Ny : np_rel (cn_np cn) <> y) by (intros E; rewrite E in Hnh; apply mem_iff in Hnh; congruence).
  split; [exact Ny |]. intros E. apply Ny. destruct HT0 as [Hinj _]. exact (Hinj _ _ j E Hy).
Qed.

Theorem citick_go_aggx_spec : forall X (run : srun X) (P : X -> db -> Prop) cf ic Po fuel T M chd inputs K x cache R AC p m s,
  run_ok ic P run ->
  icplan_ok ic -> ic_cp ic = cplan_of p -> StronglySorted flt s ->
  strata_sep (strata p) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun y => In y (nh_of ic)) m s ->
  (forall y, In y (fact_rels inputs) -> ~ In y (nh_of ic)) ->
  (forall y, In y (fact_rels inputs) -> rs_mem y (cp_hset (ic_cp ic)) = false) ->
  rcache_ok K -> P x s -> agg_ok ic AC s -> sync_all M AC ->
  let r := citick_go_aggx run cf ic Po fuel T M chd inputs K x cache R AC in
  fst (fst (fst (fst (fst r)))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst (fst r))))) /\
  P (snd (fst (fst (fst r)))) s /\
  agg_ok ic (snd r) s /\
  match fst (fst (fst (fst (fst r)))) with Some (_, M', _, _, _, _, _) => sync_all M' (snd r) | None => True end.
Proof.
  intros X run P cf ic Po fuel T M chd inputs K xc cache R AC p m s Hrun Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HP HAC HSy r.
  unfold r, citick_go_aggx, citick_go_id.
  destruct (iadd_ag inputs T M m Ht HA) as [Ht1 [Hx1 HA1]].
  destruct (iadd inputs (T, M)) as [T1 M1] eqn:Eadd. cbn [fst snd] in Ht1, Hx1, HA1.
  set (m1 := rm_add inputs m) in *.
  assert (W1 : rm_wf m1) by (apply rm_wf_add, W).
  assert (K1 : keyed m1) by (apply keyed_add; assumption).
  assert (Ag1 : agree_on (fun x => In x (nh_of ic)) m1 s).
  { intros x f Hx0. unfold m1. rewrite (in_rm_add inputs m x f W), (Ag x f Hx0). split; [| tauto].
    intros [H0 | [Hf Hr]]; [exact H0 |]. exfalso. apply (Hin x); [| exact Hx0].
    unfold fact_rels. apply uniq_iff, in_map_iff. exists f. split; assumption. }
  assert (Hx1' : tab_ext (ic_T0 ic) T1) by exact (tab_ext_trans _ _ _ Hx Hx1).
  (* the inputs write no claimed rows *)
  assert (HSy1 : sync_all M1 AC).
  { apply (sync_all_frame ic s M M1 AC HAC HSy). intros y j Hy Ok.
    rewrite (iget_ag T1 M1 m1 y j HA1 (Hx1' _ _ Hy)), (iget_ag T M m y j HA (Hx _ _ Hy)).
    unfold m1. apply rm_get_add_other. intros f Hf E. subst y.
    assert (Hr : In (fst f) (fact_rels inputs)) by (unfold fact_rels; apply uniq_iff, in_map, Hf).
    unfold hd_ok in Ok. apply andb_true_iff in Ok as [Ok _]. rewrite (Hset _ Hr) in Ok. discriminate. }
  pose proof (irun_agg_eq X run P ic cf fuel s (strata p) (ic_isps ic) 0
              (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 m1 K xc cache R AC []
              Hrun Hic Ss (strata_forall2 ic p Hic Hcp) (fun k => eq_refl) Hsep Ht1 Hx1' HA1 W1 K1 Ag1
              HK HP HAC HSy1 (fun e _ Hp => match Hp with end)) as RR. cbv zeta in RR.
  destruct RR as [E1 [HK' [HP' [HAC' HS']]]].
  destruct (irun_agg run cf ic fuel 0 (ic_isps ic) _ T1 M1 K xc cache R AC []) as [[[[[result K'] x1] c1] R'] AC'].
  cbn [fst snd] in E1, HK', HP', HAC', HS'. rewrite <- E1.
  destruct result as [[T2 Mf]|];
    [| cbn [fst snd]; split; [reflexivity | split; [exact HK' | split; [exact HP' | split; [exact HAC' | exact I]]]]].
  destruct HS' as [Ht2 [Hx2 HSf]].
  cbv zeta. rewrite next_step_qk_eq.
  set (q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end).
  assert (Hx2' : tab_ext (ic_T0 ic) T2) by exact Hx2.
  (* the next step and the inputs' clearing write no claimed rows *)
  assert (Tail : forall y j, tid (ic_T0 ic) y = Some j -> hd_ok ic y = true ->
    iget (snd (iclear_n (fst (fst (fst (fst (next_step_qi q T2 (iindex (ic_nix ic) Mf) (ic_icns ic) (iindex (ic_nix ic) Mf))))))
               (fact_rels inputs) (snd (fst (fst (fst (next_step_qi q T2 (iindex (ic_nix ic) Mf) (ic_icns ic) (iindex (ic_nix ic) Mf)))))))) j =
    iget Mf j).
  { intros y j Hy Ok.
    destruct (next_step_qi_other q T2 (iindex (ic_nix ic) Mf) (ic_icns ic) (iindex (ic_nix ic) Mf) y j Ht2 (Hx2' _ _ Hy)
                (icns_other ic p y j Hic Hcp Hy Ok)) as [F [Ht3 Hy3]].
    unfold iget at 1. rewrite (iclear_n_other _ _ _ y j Ht3 Hy3).
    - fold (iget (snd (fst (fst (fst (next_step_qi q T2 (iindex (ic_nix ic) Mf) (ic_icns ic) (iindex (ic_nix ic) Mf)))))) j).
      unfold iget at 1. rewrite F. fold (iget (iindex (ic_nix ic) Mf) j). apply iget_iindex.
    - intros C. unfold hd_ok in Ok. apply andb_true_iff in Ok as [Ok _]. rewrite (Hset _ C) in Ok. discriminate. }
  destruct (next_step_qi q T2 (iindex (ic_nix ic) Mf) (ic_icns ic) (iindex (ic_nix ic) Mf)) as [[[[T3 M2] ad] rm] ch].
  cbn [fst snd] in Tail.
  destruct (iclear_n T3 (fact_rels inputs) M2) as [T4 M3] eqn:Ecl. cbn [fst snd] in Tail |- *.
  split; [reflexivity |]. split; [exact HK' |]. split; [exact HP' |]. split; [exact HAC' |].
  exact (sync_all_frame ic s Mf M3 AC' HAC' HSf Tail).
Qed.

Theorem citick_go_agg_spec : forall cf budget ic Po fuel T M chd inputs K cache R AC p m s,
  icplan_ok ic -> ic_cp ic = cplan_of p -> StronglySorted flt s ->
  strata_sep (strata p) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun x => In x (nh_of ic)) m s ->
  (forall x, In x (fact_rels inputs) -> ~ In x (nh_of ic)) ->
  (forall x, In x (fact_rels inputs) -> rs_mem x (cp_hset (ic_cp ic)) = false) ->
  rcache_ok K -> agg_ok ic AC s -> sync_all M AC ->
  let r := citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC in
  fst (fst (fst (fst r))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst r)))) /\
  agg_ok ic (snd r) s /\
  match fst (fst (fst (fst r))) with Some (_, M', _, _, _, _, _) => sync_all M' (snd r) | None => True end.
Proof.
  intros cf budget ic Po fuel T M chd inputs K cache R AC p m s Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HAC HSy r.
  unfold r. destruct (cf_hints cf) as [|h0 hs] eqn:Eh.
  { unfold citick_go_agg. rewrite Eh. cbn [fst snd].
    destruct (citick_go_secondary_spec budget ic Po fuel T M chd inputs K cache R HK) as [E1 E2].
    split; [exact E1 |]. split; [exact E2 |]. split; [apply agg_ok_empty |].
    destruct (fst (fst (fst (citick_go_secondary _ _ _ _ _ _ _ _ _ _ _)))) as [[[[[[[? ?] ?] ?] ?] ?] ?]|];
      [apply sync_all_empty | exact I]. }
  rewrite (citick_go_agg_run cf budget ic Po fuel T M chd inputs K cache R AC ltac:(rewrite Eh; discriminate)).
  pose proof (citick_go_aggx_spec unit (run_sec budget (secondary_allowed ic)) (fun _ _ => True) cf ic Po fuel T M chd inputs
                K tt cache R AC p m s (run_sec_ok ic budget (secondary_allowed ic)) Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset
                HK I HAC HSy) as S. cbv zeta in S.
  destruct (citick_go_aggx (run_sec budget (secondary_allowed ic)) cf ic Po fuel T M chd inputs K tt cache R AC)
    as [[[[[res K'] u] c'] R'] AC'].
  cbn [fst snd] in S |- *. destruct S as [S1 [S2 [_ [S3 S4]]]].
  split; [exact S1 | split; [exact S2 | split; [exact S3 | exact S4]]].
Qed.

(** ** The cache after the tick's delta *)

(** The keys a delta touched, added to what an entry remembers (at most a
    few dozen: past that the rows are compared in full next time). *)
Definition sync_add (ks : list value) (y : option (gmap * list value)) : option (gmap * list value) :=
  match y with Some (g, keys) => if Nat.leb (List.length keys) 64 then Some (g, ks ++ keys) else None | None => None end.

Definition hsync_add (ks : list value) (y : option (gmap * list value * option kindex)) : option (gmap * list value * option kindex) :=
  match y with Some (g, keys, ox) => if Nat.leb (List.length keys) 64 then Some (g, ks ++ keys, ox) else None | None => None end.

Definition apatch_entry (T : itab) (M : imap) (adds dels : db) (e : aentry) : aentry :=
  let st := ae_st e in
  let sh := as_sh st in
  let o1 := ioracle_old T M adds dels in
  let o2 := ioracle T M in
  let L := acands T M sh (dels ++ adds) in
  let Co := cands_old sh adds dels L in
  let Cn := cands_new sh adds dels L in
  let (G1, k1) := fold_left (agstep_k o1 sh (as_proj st) false) Co (ae_groups e, []) in
  let (G2, ks) := fold_left (agstep_k o2 sh (as_proj st) true) Cn (G1, k1) in
  mk_aentry st G2
    (ae_size e + List.length (rrows (sh_rel sh) adds) - List.length (rrows (sh_rel sh) dels))
    (sync_add ks (ae_async e)) (hsync_add ks (ae_hsync e)).

(** The keys the pass lists. *)
Definition apatch_keys (T : itab) (M : imap) (adds dels : db) (e : aentry) : list value :=
  let sh := as_sh (ae_st e) in let L := acands T M sh (dels ++ adds) in
  rev (pkeys (ioracle T M) sh (cands_new sh adds dels L)) ++ (rev (pkeys (ioracle_old T M adds dels) sh (cands_old sh adds dels L)) ++ []).

Lemma apatch_entry_eq : forall T M adds dels e, apatch_entry T M adds dels e =
  mk_aentry (ae_st e)
    (patch_db (ioracle_old T M adds dels) (ioracle T M) (as_sh (ae_st e)) (as_proj (ae_st e)) (ae_groups e) adds dels
      (acands T M (as_sh (ae_st e)) (dels ++ adds)))
    (ae_size e + List.length (rrows (sh_rel (as_sh (ae_st e))) adds) - List.length (rrows (sh_rel (as_sh (ae_st e))) dels))
    (sync_add (apatch_keys T M adds dels e) (ae_async e)) (hsync_add (apatch_keys T M adds dels e) (ae_hsync e)).
Proof.
  intros T M adds dels e. unfold apatch_entry, apatch_keys, patch_db, gadd, gsub. cbv zeta.
  rewrite gsteps_k, gsteps_k. reflexivity.
Qed.

Lemma apatch_entry_groups : forall T M adds dels e,
  ae_groups (apatch_entry T M adds dels e) =
  patch_db (ioracle_old T M adds dels) (ioracle T M) (as_sh (ae_st e)) (as_proj (ae_st e)) (ae_groups e) adds dels
    (acands T M (as_sh (ae_st e)) (dels ++ adds)).
Proof. intros. rewrite apatch_entry_eq. reflexivity. Qed.

(** Stores are kept while their sizes fit the budget. *)
Fixpoint afit (budget : nat) (es : list aentry) : list aentry :=
  match es with
  | [] => []
  | e :: rest => if Nat.leb (ae_size e) budget then e :: afit (budget - ae_size e) rest else afit budget rest
  end.

Lemma afit_in : forall budget es e, In e (afit budget es) -> In e es.
Proof.
  intros budget es. revert budget. induction es as [|e0 es IH]; intros budget e H; [destruct H |].
  cbn [afit] in H. destruct (Nat.leb (ae_size e0) budget).
  - destruct H as [<- | H]; [left; reflexivity | right; exact (IH _ e H)].
  - right. exact (IH _ e H).
Qed.

Lemma afit_bounded : forall budget es, aused (afit budget es) <= budget.
Proof.
  intros budget es. revert budget. induction es as [|e0 es IH]; intros budget; cbn [afit aused fold_right]; [lia |].
  destruct (Nat.leb (ae_size e0) budget) eqn:E; [| apply IH]. apply Nat.leb_le in E.
  cbn [aused fold_right]. fold (aused (afit (budget - ae_size e0) es)). specialize (IH (budget - ae_size e0)). lia.
Qed.

Definition apatch (cf : aconf) (T : itab) (M : imap) (adds dels : db) (AC : acache) : acache :=
  match adds, dels with
  | [], [] => AC
  | _, _ => mk_acache (afit (cf_budget cf) (map (apatch_entry T M adds dels) (ac_entries AC))) (ac_refused AC)
  end.

Lemma fresh_nil_same : forall s s', StronglySorted flt s -> StronglySorted flt s' -> fresh s' s = [] -> fresh s s' = [] -> s = s'.
Proof.
  intros s s' Ss Ss' Ea Ed. apply fsorted_unique; [exact Ss | exact Ss' |]. intros f. split; intros H.
  - destruct (in_dec fact_eq_dec f s') as [H' | H']; [exact H' |].
    assert (In f (fresh s s')) by (apply fresh_iff; [exact Ss | exact Ss' | split; assumption]). rewrite Ed in H0. destruct H0.
  - destruct (in_dec fact_eq_dec f s) as [H' | H']; [exact H' |].
    assert (In f (fresh s' s)) by (apply fresh_iff; [exact Ss' | exact Ss | split; assumption]). rewrite Ea in H0. destruct H0.
Qed.

Theorem apatch_ok : forall cf ic AC s s' T M m adds dels,
  agg_ok ic AC s -> StronglySorted flt s -> StronglySorted flt s' ->
  adds = fresh s' s -> dels = fresh s s' ->
  iag T M m -> rm_wf m -> agree_on (fun x => In x (nh_of ic)) m s' ->
  agg_ok ic (apatch cf T M adds dels AC) s'.
Proof.
  intros cf ic AC s s' T M m adds dels HAC Ss Ss' Ea Ed HA W Ag.
  assert (Gen : forall e, In e (ac_entries AC) -> entry_ok ic s' (apatch_entry T M adds dels e)).
  { intros e He. destruct (HAC e He) as [Ha [Wg [Hc Hfa]]].
    destruct (arecog_spec ic _ _ Ha) as [_ [_ [_ [_ [_ [Hs [Hok _]]]]]]].
    destruct (shape_ok_nh ic _ Hok) as [Hlf [HP HN]].
    assert (AgP : agree_on (fun x => x = sh_rel (as_sh (ae_st e))) m s') by (intros x f Hx0; subst x; apply Ag, HP).
    destruct (acands_ok T M m s' (as_sh (ae_st e)) (dels ++ adds) HA W AgP) as [Ls Lc].
    destruct (patch_db_ok (ioracle_old T M adds dels) (ioracle T M) (as_sh (ae_st e)) (as_proj (ae_st e)) (ae_groups e)
                s s' adds dels (acands T M (as_sh (ae_st e)) (dels ++ adds)) Ss Ss' Ea Ed Hlf) as [W' C'].
    - intros E r ps Hrp. apply (ioracle_old_ok T M m s s' adds dels E r ps HA W); try assumption.
      intros x f Hx0. subst x. apply Ag, (HN r ps Hrp).
    - intros E r ps Hrp. apply (ioracle_ok T M m s' E r ps HA W). intros x f Hx0. subst x. apply Ag, (HN r ps Hrp).
    - exact Ls.
    - exact Lc.
    - exact Wg.
    - exact Hc.
    - unfold entry_ok. rewrite apatch_entry_groups. rewrite apatch_entry_eq. cbn [ae_st]. split; [exact Ha |]. split; [exact W' |].
      split; [exact C' | apply patch_db_afacts, Hfa]. }
  unfold apatch. destruct adds as [|a0 adds0], dels as [|d0 dels0].
  - rewrite (fresh_nil_same s s' Ss Ss' (eq_sym Ea) (eq_sym Ed)) in HAC. exact HAC.
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
Qed.

(** The rows the map holds are as listed: the stores moved, by the keys
    remembered. *)
Theorem apatch_sync : forall cf T M M' adds dels AC, sync_all M' AC -> sync_all M' (apatch cf T M adds dels AC).
Proof.
  intros cf T M M' adds dels AC HS.
  assert (Gen : forall e, In e (ac_entries AC) -> sync_ok M' (apatch_entry T M adds dels e)).
  { intros e He. destruct (HS e He) as [Ha Hh].
    set (ks := apatch_keys T M adds dels e).
    assert (U : forall kv, ~ In kv ks -> VMap.find kv (patch_db (ioracle_old T M adds dels) (ioracle T M) (as_sh (ae_st e))
               (as_proj (ae_st e)) (ae_groups e) adds dels (acands T M (as_sh (ae_st e)) (dels ++ adds))) = VMap.find kv (ae_groups e)).
    { intros kv Hk. apply patch_db_other. intros C. apply Hk. unfold ks, apatch_keys.
      rewrite app_nil_r, !in_app_iff, <- !in_rev. apply in_app_iff in C. tauto. }
    rewrite apatch_entry_eq. fold ks.
    split.
    - intros g keys E. cbn [ae_async ae_st ae_groups] in E |- *. unfold sync_add in E.
      destruct (ae_async e) as [[g0 keys0]|] eqn:Ey; [| discriminate].
      destruct (Nat.leb (List.length keys0) 64); [| discriminate]. injection E as <- <-.
      destruct (Ha g0 keys0 eq_refl) as [Wy [Uy Ry]]. split; [exact Wy |]. split; [| exact Ry].
      intros kv Hk. rewrite in_app_iff in Hk. fold ks in Hk. rewrite U by (intros C; apply Hk; left; exact C).
      apply Uy. intros C. apply Hk. right. exact C.
    - intros g keys ox E. cbn [ae_hsync ae_st ae_groups] in E |- *. unfold hsync_add in E.
      destruct (ae_hsync e) as [[[g0 keys0] ox0]|] eqn:Ey; [| discriminate].
      destruct (Nat.leb (List.length keys0) 64); [| discriminate]. injection E as <- <- <-.
      destruct (Hh g0 keys0 ox0 eq_refl) as [fs [Ef [Wy [Uy [Ky [Ry Iy]]]]]].
      exists fs. split; [exact Ef |]. split; [exact Wy |]. split; [| split; [exact Ky | split; [exact Ry | exact Iy]]].
      intros kv Hk. rewrite in_app_iff in Hk. fold ks in Hk. rewrite U by (intros C; apply Hk; left; exact C).
      apply Uy. intros C. apply Hk. right. exact C. }
  unfold apatch. destruct adds as [|a0 adds0], dels as [|d0 dels0]; [exact HS | | |];
    intros e He; cbn [ac_entries] in He; apply afit_in, in_map_iff in He as [e0 [<- He0]]; exact (Gen e0 He0).
Qed.
