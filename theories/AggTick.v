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
    built the first time its stratum is evaluated, within a row budget. *)

From Stdlib Require Import List String Bool Arith Lia ZArith Permutation Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan Ivm IvmTick IdMap IncrMemo
  SecondaryIndex RecIndex SecondaryTick AggMaint.
Import ListNotations.
Open Scope list_scope.

(** ** What the plan offers *)

Record fstatic := mk_fstatic {
  fs_pos : nat;            (* the fold stratum *)
  fs_rules : list rule;    (* its rules: the fold rule, and the zero rule if any *)
  fs_head : rel;
  fs_kind : fkind;
  fs_zero : option value
}.

Record astatic := mk_astatic {
  as_pos : nat;            (* the collect stratum *)
  as_rule : rule;
  as_sh : ashape;
  as_pid : nat;            (* the positive atom's relation's id *)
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

Fixpoint find_f (A : rel) (n : nat) (j : nat) (isps : list isplan) : option fstatic :=
  match isps with
  | [] => None
  | isp :: rest =>
      match (if sp_own (is_sp isp) then None else recog_fstratum A n (sp_rules (is_sp isp))) with
      | Some (h, fk, z) => Some (mk_fstatic j (sp_rules (is_sp isp)) h fk z)
      | None => find_f A n (S j) rest
      end
  end.

Definition nh_of (ic : icplan) : list rel := ip_nh (cp_ip (ic_cp ic)).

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
                match tid (ic_T0 ic) (sh_rel sh) with
                | Some pid => Some (mk_astatic i rA sh pid (find_f (head rA) (List.length (sh_args sh)) 0 (ic_isps ic)))
                | None => None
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
    as_f st = find_f (as_head st) (List.length (sh_args (as_sh st))) 0 (ic_isps ic).
Proof.
  intros ic i st H. unfold arecog in H.
  destruct (nth_error (ic_isps ic) i) as [isp|] eqn:Ei; [| discriminate].
  destruct (sp_own (is_sp isp)) eqn:Eo; [discriminate |].
  destruct (sp_rules (is_sp isp)) as [|rA [|]] eqn:Er; try discriminate.
  destruct (shape_of rA) as [sh|] eqn:Es; [| discriminate].
  destruct (shape_ok ic sh) eqn:Eok; [| discriminate].
  destruct (tid (ic_T0 ic) (sh_rel sh)) as [pid|] eqn:Et; [| discriminate].
  injection H as <-. cbn. split; [reflexivity |]. exists isp. auto 10.
Qed.

Lemma find_f_spec : forall A n isps j fs, find_f A n j isps = Some fs ->
  exists k isp, nth_error isps k = Some isp /\ fs_pos fs = j + k /\ sp_own (is_sp isp) = false /\
    fs_rules fs = sp_rules (is_sp isp) /\
    recog_fstratum A n (sp_rules (is_sp isp)) = Some (fs_head fs, fs_kind fs, fs_zero fs).
Proof.
  intros A n isps. induction isps as [|isp isps IH]; intros j fs H; [discriminate |].
  cbn [find_f] in H. destruct (sp_own (is_sp isp)) eqn:Eo.
  - destruct (IH (S j) fs H) as [k [isp' [Hk [Hp R]]]]. exists (S k), isp'. split; [exact Hk |].
    split; [rewrite Hp; lia | exact R].
  - destruct (recog_fstratum A n (sp_rules (is_sp isp))) as [[[h fk] z]|] eqn:Er.
    + injection H as <-. exists 0, isp. cbn. split; [reflexivity |]. split; [lia |]. auto.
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

Record aentry := mk_aentry { ae_st : astatic; ae_groups : gmap; ae_size : nat }.

(** The stores, and the collect strata whose relation was too large for the budget. *)
Record acache := mk_acache { ac_entries : list aentry; ac_refused : list nat }.

Definition acache_empty : acache := mk_acache [] [].

(** The collect strata the plan offers, and the most values the stores may hold. *)
Record aconf := mk_aconf { cf_hints : list nat; cf_budget : nat }.

Definition aconf_of (ic : icplan) (budget : nat) : aconf := mk_aconf (if Nat.eqb budget 0 then [] else aplan_of ic) budget.

Definition aused (es : list aentry) : nat := fold_right (fun e n => ae_size e + n) 0 es.

Definition mem_nat (i : nat) (l : list nat) : bool := existsb (Nat.eqb i) l.

Definition find_a (i : nat) (es : list aentry) : option aentry := find (fun e => Nat.eqb (as_pos (ae_st e)) i) es.

Definition find_fe (j : nat) (es : list aentry) : option aentry :=
  find (fun e => match as_f (ae_st e) with Some fs => Nat.eqb (fs_pos fs) j | None => false end) es.

Definition a_out (e : aentry) : db := render_c (as_head (ae_st e)) (ae_groups e).

(** A store with every group's fact listed ([AggMaint.grefresh]). *)
Definition arefresh (e : aentry) : aentry := mk_aentry (ae_st e) (grefresh (as_head (ae_st e)) (ae_groups e)) (ae_size e).

Definition areplace (i : nat) (es : list aentry) : list aentry :=
  map (fun x => if Nat.eqb (as_pos (ae_st x)) i then arefresh x else x) es.

Definition f_out (fs : fstatic) (e : aentry) : db :=
  render_f (fs_head fs) (fs_kind fs) (ae_groups e) ++
  match fs_zero fs with Some c => zero_out (fs_head fs) c (ae_groups e) | None => [] end.

Definition abuild (budget used : nat) (st : astatic) (T : itab) (M : imap) : option aentry :=
  let rows := norm (iget M (as_pid st)) in
  match secondary_size (budget - used) rows with
  | Some n => Some (mk_aentry st (gadd (ioracle T M) (as_sh st) (as_proj st) (VMap.empty grp) rows) n)
  | None => None
  end.

Definition sp_ix_of (isp : isplan) (M0 : imap) : imap := iindex_cols (is_cix isp) (iindex (is_ix isp) M0).

(** A dirty non-recursive stratum, served from the cache when it can be:
    the output facts and the map they go into. *)
Definition aserve (cf : aconf) (ic : icplan) (i : nat) (isp : isplan) (T : itab) (M0 : imap) (AC : acache)
    (served : list nat) : option (db * imap * list nat) * acache :=
  match find_a i (ac_entries AC) with
  | Some e => (Some (a_out (arefresh e), sp_ix_of isp M0, i :: served), mk_acache (areplace i (ac_entries AC)) (ac_refused AC))
  | None =>
      if mem_nat i (cf_hints cf) then
        if mem_nat i (ac_refused AC) then (None, AC) else
        match arecog ic i with
        | Some st =>
            let M1 := sp_ix_of isp M0 in
            match abuild (cf_budget cf) (aused (ac_entries AC)) st T M1 with
            | Some e => (Some (a_out (arefresh e), M1, i :: served), mk_acache (arefresh e :: ac_entries AC) (ac_refused AC))
            | None => (None, mk_acache (ac_entries AC) (i :: ac_refused AC))
            end
        | None => (None, AC)
        end
      else
        match find_fe i (ac_entries AC) with
        | Some e =>
            match as_f (ae_st e) with
            | Some fs => if mem_nat (as_pos (ae_st e)) served then (Some (f_out fs e, sp_ix_of isp M0, served), AC) else (None, AC)
            | None => (None, AC)
            end
        | None => (None, AC)
        end
  end.

Fixpoint irun_agg (cf : aconf) (ic : icplan) (budget : nat) (allowed : rel -> bool) (fuel i : nat) (isps : list isplan)
  (DS : NatSet.t) (T : itab) (M : imap) (K : rcache) (cache : secondary_cache) (R : rec_cache) (AC : acache) (served : list nat)
  : ((option (itab * imap) * rcache) * secondary_cache) * rec_cache * acache :=
  match isps with
  | [] => ((Some (T, M), K), cache, R, AC)
  | isp :: rest =>
      if NatSet.mem i DS then
        let M0 := iclear (is_heads isp) M in
        let (sv, AC1) := (if sp_own (is_sp isp) then (None, AC) else
                          match fuel with O => (None, AC) | S _ => aserve cf ic i isp T M0 AC served end) in
        match sv with
        | Some (fs, M1, served1) =>
            let (T1, M2) := iadd fs (T, M1) in
            let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp) in
            irun_agg cf ic budget allowed fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
              T1 M2 K cache R AC1 served1
        | None =>
            let '(result, K1, c1, R1) := istratum_secondary budget allowed fuel isp T M0 K cache R in
            match result with
            | Some (T1, M2) =>
                let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M2 (fst hr)))) (is_hrd isp) in
                irun_agg cf ic budget allowed fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS)
                  T1 M2 K1 c1 R1 AC1 served
            | None => ((None, K1), c1, R1, AC1)
            end
        end
      else irun_agg cf ic budget allowed fuel (S i) rest DS T M K cache R AC served
  end.

(** ** What the cache stands for *)

Definition entry_ok (ic : icplan) (s : db) (e : aentry) : Prop :=
  arecog ic (as_pos (ae_st e)) = Some (ae_st e) /\ gmap_wf (as_proj (ae_st e)) (ae_groups e) /\
  (forall k v, gcount_of (ae_groups e) k v = ccount (db_oracle s) (as_sh (ae_st e)) s k v) /\
  afacts_ok (as_head (ae_st e)) (ae_groups e).

Lemma a_out_eq : forall ic s e, entry_ok ic s e -> a_out e = render_a (as_head (ae_st e)) (ae_groups e).
Proof. intros ic s e [_ [_ [_ Hf]]]. apply render_c_eq, Hf. Qed.

Lemma arefresh_ok : forall ic s e, entry_ok ic s e -> entry_ok ic s (arefresh e) /\ ae_st (arefresh e) = ae_st e.
Proof.
  intros ic s e [Ha [Wg [Hc Hf]]]. destruct (grefresh_ok (as_head (ae_st e)) _ _ Wg Hf) as [W' [F' C']].
  split; [| reflexivity]. unfold entry_ok, arefresh. cbn [ae_st ae_groups].
  split; [exact Ha |]. split; [exact W' |]. split; [intros k v; rewrite C'; apply Hc | exact F'].
Qed.

Lemma areplace_in : forall i es x, In x (areplace i es) ->
  In x es \/ exists y, In y es /\ x = arefresh y /\ as_pos (ae_st y) = i.
Proof.
  intros i es x H. unfold areplace in H. apply in_map_iff in H as [y [Ey Hy]].
  destruct (Nat.eqb (as_pos (ae_st y)) i) eqn:E.
  - right. exists y. split; [exact Hy |]. split; [symmetry; exact Ey | apply Nat.eqb_eq, E].
  - left. subst x. exact Hy.
Qed.

Definition agg_ok (ic : icplan) (AC : acache) (s : db) : Prop := forall e, In e (ac_entries AC) -> entry_ok ic s e.

Lemma agg_ok_empty : forall ic s, agg_ok ic acache_empty s.
Proof. intros ic s e []. Qed.

(** The collect relations of the strata served in this run: no stratum
    still to come defines them, and the map holds the store's facts. *)
Definition served_ok (AC : acache) (served : list nat) (m : rmap) (ss : list (list rule)) : Prop :=
  forall e, In e (ac_entries AC) -> In (as_pos (ae_st e)) served ->
    ~ In (as_head (ae_st e)) (flat_map heads ss) /\
    forall f, In f (rm_get m (VStr (as_head (ae_st e)))) <-> In f (a_out e).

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
  intros i es e H. unfold find_a in H. apply find_some in H as [Hin H]. apply Nat.eqb_eq in H. auto.
Qed.

Lemma find_fe_spec : forall j es e, find_fe j es = Some e -> In e es /\ exists fs, as_f (ae_st e) = Some fs /\ fs_pos fs = j.
Proof.
  intros j es e H. unfold find_fe in H. apply find_some in H as [Hin H]. split; [exact Hin |].
  destruct (as_f (ae_st e)) as [fs|]; [| discriminate]. exists fs. split; [reflexivity | apply Nat.eqb_eq, H].
Qed.

Lemma mem_nat_iff : forall i l, mem_nat i l = true <-> In i l.
Proof.
  intros i l. unfold mem_nat. rewrite existsb_exists. split.
  - intros [j [Hj E]]. apply Nat.eqb_eq in E. subst. exact Hj.
  - intros H. exists i. split; [exact H | apply Nat.eqb_refl].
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
  destruct (arecog_spec ic _ st Ha) as [_ [_ [_ [_ [_ [Hs [_ [_ Hff]]]]]]]].
  rewrite Hf in Hff. symmetry in Hff.
  destruct (find_f_spec _ _ _ 0 fs Hff) as [k [ispF [Hk [Hpk [HoF [HrF Hrec]]]]]]. cbn in Hpk.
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
  - unfold f_out. fold st G. unfold recog_fstratum in Hrec.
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

(** *** One stratum through the cache *)

Lemma aserve_ok : forall cf ic s0 ss isp i T M m s AC served,
  icplan_ok ic -> StronglySorted flt s -> nth_error (ic_isps ic) i = Some isp ->
  isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp ->
  strata_sep (s0 :: ss) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> agree_on (fun x => In x (nh_of ic)) m s ->
  agg_ok ic AC s -> served_ok AC served m (s0 :: ss) ->
  let r := aserve cf ic i isp T (iclear (is_heads isp) M) AC served in
  agg_ok ic (snd r) s /\
  match fst r with
  | Some (fs, M1, served1) =>
      M1 = sp_ix_of isp (iclear (is_heads isp) M) /\
      (forall f, In f fs <-> In f (flat_map (plan_out_i T M1) (is_iprs isp))) /\
      ((served1 = served /\ ac_entries (snd r) = ac_entries AC) \/
       (served1 = i :: served /\ (exists st, arecog ic i = Some st) /\
        forall e, In e (ac_entries (snd r)) -> In e (ac_entries AC) \/ as_pos (ae_st e) = i))
  | None => ac_entries (snd r) = ac_entries AC
  end.
Proof.
  intros cf ic s0 ss isp i T M m s AC served Hic Ss Hn Hi Hsep Ht Hx HA W Ag HAC HS r. unfold r, aserve.
  destruct (find_a i (ac_entries AC)) as [e|] eqn:Fa.
  - destruct (find_a_spec i _ e Fa) as [He Hp]. destruct (arefresh_ok ic s e (HAC e He)) as [Oe' Se'].
    cbn [fst snd ac_entries]. split.
    + intros x Hx0. apply areplace_in in Hx0 as [Hx0 | [y [Hy [-> _]]]];
        [exact (HAC x Hx0) | exact (proj1 (arefresh_ok ic s y (HAC y Hy)))].
    + split; [reflexivity |]. split.
      * intros f. refine (a_serve_set ic s0 ss isp i T M m s (arefresh e) Hic Hn Hi Hsep Ht Hx HA W Ag Oe' _ f).
        rewrite Se'. exact Hp.
      * right. split; [reflexivity |]. split; [exists (ae_st e); rewrite <- Hp; exact (proj1 (HAC e He)) |].
        intros e' He'. apply areplace_in in He' as [He' | [y [_ [-> Hy]]]]; [left; exact He' | right; exact Hy].
  - destruct (mem_nat i (cf_hints cf)).
    + destruct (mem_nat i (ac_refused AC)); [cbn; split; [exact HAC | reflexivity] |].
      destruct (arecog ic i) as [st|] eqn:Ea; [| cbn; split; [exact HAC | reflexivity]].
      destruct (abuild (cf_budget cf) (aused (ac_entries AC)) st T (sp_ix_of isp (iclear (is_heads isp) M))) as [e|] eqn:Eb.
      * destruct (abuild_ok ic s0 ss isp i T M m s st _ _ e Hic Hn Hi Hsep Ss Ht Hx HA W Ag Ea Eb) as [Oe0 Pe0].
        destruct (arefresh_ok ic s e Oe0) as [Oe Se].
        assert (Pe : as_pos (ae_st (arefresh e)) = i) by (rewrite Se; exact Pe0).
        cbn [fst snd ac_entries]. split.
        -- intros e' [<- | He']; [exact Oe | exact (HAC e' He')].
        -- split; [reflexivity |]. split.
           ++ intros f. exact (a_serve_set ic s0 ss isp i T M m s (arefresh e) Hic Hn Hi Hsep Ht Hx HA W Ag Oe Pe f).
           ++ right. split; [reflexivity |]. split; [exists st; first [exact Ea | reflexivity] |].
              intros e' [<- | He']; [right; exact Pe | left; exact He'].
      * cbn [fst snd ac_entries]. split; [exact HAC | reflexivity].
    + destruct (find_fe i (ac_entries AC)) as [e|] eqn:Ff; [| cbn; split; [exact HAC | reflexivity]].
      destruct (find_fe_spec i _ e Ff) as [He [fs0 [Hf0 Hp0]]]. rewrite Hf0.
      destruct (mem_nat (as_pos (ae_st e)) served) eqn:Ms; [| cbn; split; [exact HAC | reflexivity]].
      apply mem_nat_iff in Ms. destruct (HS e He Ms) as [HnA HrA].
      cbn [fst snd]. split; [exact HAC |]. split; [reflexivity |]. split.
      * intros f. exact (f_serve_set ic s0 ss isp i T M m s e fs0 Hic Hn Hi Ht Hx HA W (HAC e He) Hf0 Hp0 HnA HrA f).
      * left. split; reflexivity.
Qed.

Lemma served_ok_skip : forall AC served m s0 ss, served_ok AC served m (s0 :: ss) -> served_ok AC served m ss.
Proof.
  intros AC served m s0 ss H e He Hp. destruct (H e He Hp) as [N R]. split; [| exact R].
  intros Hin. apply N. cbn [flat_map]. apply in_app_iff. right. exact Hin.
Qed.

(** ** The run with the cache is the run *)

Theorem irun_agg_eq : forall ic cf budget allowed fuel s ss isps i DS T M m K cache R AC served,
  icplan_ok ic -> StronglySorted flt s ->
  Forall2 (fun s0 isp => isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp) ss isps ->
  (forall k, nth_error isps k = nth_error (ic_isps ic) (i + k)) ->
  strata_sep ss (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m ->
  agree_on (fun x => In x (nh_of ic)) m s ->
  rcache_ok K -> agg_ok ic AC s -> served_ok AC served m ss ->
  fst (fst (fst (fst (irun_agg cf ic budget allowed fuel i isps DS T M K cache R AC served)))) = irun fuel i isps DS T M /\
  rcache_ok (snd (fst (fst (fst (irun_agg cf ic budget allowed fuel i isps DS T M K cache R AC served))))) /\
  agg_ok ic (snd (irun_agg cf ic budget allowed fuel i isps DS T M K cache R AC served)) s.
Proof.
  intros ic cf budget allowed fuel s ss isps i DS T M m K cache R AC served Hic Ss H.
  revert i DS T M m K cache R AC served.
  induction H as [|s0 isp ss isps Hi H IH]; intros i DS T M m K cache R AC served Hpos Hsep Ht Hx HA W Kd Ag HK HAC HS.
  { cbn. auto. }
  assert (Hn : nth_error (ic_isps ic) i = Some isp).
  { pose proof (Hpos 0) as H0. rewrite Nat.add_0_r in H0. cbn in H0. rewrite <- H0. reflexivity. }
  assert (Hpos' : forall k, nth_error isps k = nth_error (ic_isps ic) (S i + k)).
  { intros k. pose proof (Hpos (S k)) as H0. cbn [nth_error] in H0. rewrite H0. f_equal. lia. }
  destruct (strata_sep_cons s0 ss _ Hsep) as [Hh [Hrd Hsep']].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp [_ [_ [Eh _]]]].
  cbn [irun_agg irun]. destruct (NatSet.mem i DS) eqn:Hm.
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
  (* the stratum from the cache, or as before *)
  destruct (sp_own (is_sp isp)) eqn:Ho.
  { (* recursive: as before *)
    cbn zeta. destruct (istratum_secondary budget allowed fuel isp T M0 K cache R) as [[[result K1] c1] R1] eqn:Es2.
    destruct (istratum_secondary_eq budget allowed fuel isp T M0 K cache R HK) as [E1 HK1]. rewrite Es2 in E1, HK1.
    cbn [fst snd] in E1, HK1. rewrite <- E1.
    destruct result as [[T1 M2]|]; [| cbn; auto].
    destruct (Step T1 M2 (eq_sym E1)) as [m1 [_ [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]]].
    apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1) |].
    intros e He Hp. destruct (HS e He Hp) as [N R0]. split; [intros Hin; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin |].
    intros f. rewrite F1; [exact (R0 f) |]. intros Hin. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin. }
  destruct fuel as [|f0].
  { (* no fuel: the evaluator stops *)
    cbn zeta. destruct (istratum_secondary budget allowed 0 isp T M0 K cache R) as [[[result K1] c1] R1] eqn:Es2.
    destruct (istratum_secondary_eq budget allowed 0 isp T M0 K cache R HK) as [E1 HK1]. rewrite Es2 in E1, HK1.
    cbn [fst snd] in E1, HK1. rewrite <- E1. unfold istratum in E1. rewrite Ho in E1. rewrite E1. cbn. auto. }
  pose proof (aserve_ok cf ic s0 ss isp i T M m s AC served Hic Ss Hn Hi Hsep Ht Hx HA W Ag HAC HS) as Sv.
  cbv zeta in Sv. fold M0 in Sv.
  destruct (aserve cf ic i isp T M0 AC served) as [sv AC1] eqn:Ea. cbn [fst snd] in Sv. destruct Sv as [HAC1 Sv].
  destruct sv as [[[fs M1] served1]|].
  - (* served *)
    destruct Sv as [-> [Hfs Hsv]].
    assert (Ei : istratum (S f0) isp T M0 = Some (iadd fs (T, sp_ix_of isp M0))).
    { rewrite (istratum_plain f0 isp T M0 Ho). f_equal. symmetry. apply iadd_set, Hfs. }
    rewrite Ei. destruct (iadd fs (T, sp_ix_of isp M0)) as [T1 M2] eqn:Eadd.
    destruct (Step T1 M2 Ei) as [m1 [Es [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]]].
    apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1) |].
    (* the served collect relations *)
    assert (Hrows : forall h g, In h (heads s0) ->
      (In g (rm_get m1 (VStr h)) <-> In g fs /\ fst g = h)).
    { intros h g Hh0. assert (Ho' : reads_own s0 = false) by (rewrite Esp in Ho; exact Ho).
      rewrite (stratum_head_rows f0 s0 m m1 Ho' W Es h g Hh0).
      rewrite <- (plan_outs_iff _ _ _ _ s0 isp T M m Hi Ht Hx HA W Kd g). fold M0. rewrite <- Hfs. reflexivity. }
    intros e He Hp. destruct Hsv as [[-> Ee] | [-> [[st Hst] Hin]]].
    + rewrite Ee in He. destruct (HS e He Hp) as [N R0].
      split; [intros Hin'; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin' |].
      intros f. rewrite F1; [exact (R0 f) |]. intros Hin'. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin'.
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
      * destruct (Hin e He) as [He0 | Epi]; [| contradiction].
        destruct Hp as [Epi | Hp]; [congruence |]. destruct (HS e He0 Hp) as [N R0].
        split; [intros Hin'; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin' |].
        intros f. rewrite F1; [exact (R0 f) |]. intros Hin'. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin'.
  - (* not served: as before *)
    destruct (istratum_secondary budget allowed (S f0) isp T M0 K cache R) as [[[result K1] c1] R1] eqn:Es2.
    destruct (istratum_secondary_eq budget allowed (S f0) isp T M0 K cache R HK) as [E1 HK1]. rewrite Es2 in E1, HK1.
    cbn [fst snd] in E1, HK1. rewrite <- E1.
    destruct result as [[T1 M2]|]; [| cbn; split; [reflexivity |]; split; [exact HK1 |]; intros e He; apply HAC1, He].
    destruct (Step T1 M2 (eq_sym E1)) as [m1 [_ [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]]].
    apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1) |].
    intros e He Hp. rewrite Sv in He. destruct (HS e He Hp) as [N R0].
    split; [intros Hin; apply N; cbn [flat_map]; apply in_app_iff; right; exact Hin |].
    intros f. rewrite F1; [exact (R0 f) |]. intros Hin. apply N. cbn [flat_map]. apply in_app_iff. left. exact Hin.
Qed.

(** ** A tick on ids, with the cache *)

Definition citick_go_agg (cf : aconf) (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (cache : secondary_cache) (R : rec_cache) (AC : acache)
  : ((option id_result * rcache) * secondary_cache) * rec_cache * acache :=
  match cf_hints cf with
  | [] => (citick_go_secondary budget ic Po fuel T M chd inputs K cache R, AC)
  | _ :: _ =>
      let cp := ic_cp ic in
      let irs := fact_rels inputs in
      let (T1, M1) := iadd inputs (T, M) in
      let '(result, K', c1, R', AC') := irun_agg cf ic budget (secondary_allowed ic) fuel 0 (ic_isps ic)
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

Theorem citick_go_agg_spec : forall cf budget ic Po fuel T M chd inputs K cache R AC p m s,
  icplan_ok ic -> ic_cp ic = cplan_of p -> StronglySorted flt s ->
  strata_sep (strata p) (nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun x => In x (nh_of ic)) m s ->
  (forall x, In x (fact_rels inputs) -> ~ In x (nh_of ic)) ->
  rcache_ok K -> agg_ok ic AC s ->
  fst (fst (fst (fst (citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC)))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst (citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC))))) /\
  agg_ok ic (snd (citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC)) s.
Proof.
  intros cf budget ic Po fuel T M chd inputs K cache R AC p m s Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin HK HAC.
  unfold citick_go_agg. destruct (cf_hints cf) as [|h0 hs].
  { cbn [fst snd]. destruct (citick_go_secondary_spec budget ic Po fuel T M chd inputs K cache R HK) as [E1 E2].
    split; [exact E1 |]. split; [exact E2 | exact HAC]. }
  unfold citick_go_id.
  destruct (iadd_ag inputs T M m Ht HA) as [Ht1 [Hx1 HA1]].
  destruct (iadd inputs (T, M)) as [T1 M1] eqn:Eadd. cbn [fst snd] in Ht1, Hx1, HA1.
  set (m1 := rm_add inputs m) in *.
  assert (W1 : rm_wf m1) by (apply rm_wf_add, W).
  assert (K1 : keyed m1) by (apply keyed_add; assumption).
  assert (Ag1 : agree_on (fun x => In x (nh_of ic)) m1 s).
  { intros x f Hx0. unfold m1. rewrite (in_rm_add inputs m x f W), (Ag x f Hx0). split; [| tauto].
    intros [H0 | [Hf Hr]]; [exact H0 |]. exfalso. apply (Hin x); [| exact Hx0].
    unfold fact_rels. apply uniq_iff, in_map_iff. exists f. split; assumption. }
  destruct (irun_agg_eq ic cf budget (secondary_allowed ic) fuel s (strata p) (ic_isps ic) 0
              (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 m1 K cache R AC []
              Hic Ss (strata_forall2 ic p Hic Hcp) (fun k => eq_refl) Hsep Ht1 (tab_ext_trans _ _ _ Hx Hx1) HA1 W1 K1 Ag1
              HK HAC (fun e _ Hp => match Hp with end)) as [E1 [HK' HAC']].
  destruct (irun_agg cf ic budget (secondary_allowed ic) fuel 0 (ic_isps ic) _ T1 M1 K cache R AC []) as [[[[result K'] c1] R'] AC'].
  cbn [fst snd] in E1, HK', HAC'. rewrite <- E1.
  destruct result as [[T2 Mf]|]; [| cbn [fst snd]; split; [reflexivity | split; assumption]].
  cbv zeta. rewrite next_step_qk_eq.
  destruct (next_step_qi _ _ _ _ _) as [[[[T3 M2] ad] rm] ch]. destruct (iclear_n _ _ _) as [T4 M3].
  cbn [fst snd]. split; [reflexivity | split; assumption].
Qed.

(** ** The cache after the tick's delta *)

Definition apatch_entry (T : itab) (M : imap) (adds dels : db) (e : aentry) : aentry :=
  let st := ae_st e in
  let sh := as_sh st in
  mk_aentry st
    (patch_db (ioracle_old T M adds dels) (ioracle T M) sh (as_proj st) (ae_groups e) adds dels
       (acands T M sh (dels ++ adds)))
    (ae_size e + List.length (rrows (sh_rel sh) adds) - List.length (rrows (sh_rel sh) dels)).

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
    - unfold entry_ok, apatch_entry. cbn [ae_st ae_groups]. split; [exact Ha |]. split; [exact W' |].
      split; [exact C' | apply patch_db_afacts, Hfa]. }
  unfold apatch. destruct adds as [|a0 adds0], dels as [|d0 dels0].
  - rewrite (fresh_nil_same s s' Ss Ss' (eq_sym Ea) (eq_sym Ed)) in HAC. exact HAC.
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
  - intros e He. cbn [ac_entries] in He. apply afit_in, in_map_iff in He as [e0 [<- He0]]. exact (Gen e0 He0).
Qed.
