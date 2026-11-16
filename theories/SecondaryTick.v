(** * Secondary indexes carried separately from the evaluator's state

    The data/state maps and recursive memo have exactly the old results.
    Secondary metadata is immutable, bounded and discarded on restore; after
    a tick that writes its relation it is patched or dropped
    ([SecondaryPatch.spatch], in [IncrState.ist_tick]). Nonrecursive reads of state relations use it;
    recursive strata run on retained per-relation parts ([RecIndex]) when
    their plan allows, else through the recursive memo as before. *)
From Stdlib Require Import List String Bool Lia.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan ReadPlan GridPlan IvmTick IdMap IncrMemo SecondaryIndex RecIndex.
Import ListNotations.

Definition secondary_rule_wanted (allowed : rel -> bool) (pr : prule) : bool :=
  match pr_copy pr with
  | Some _ => false
  | None => existsb (fun st => match st with
      | PScan r KNone os => allowed r && match guard_of 0 os with Some _ => true | None => false end
      | _ => false end) (pr_plan pr)
  end.
Definition secondary_allowed (ic : icplan) (r : rel) : bool := mem r (ip_nh (cp_ip (ic_cp ic))).
Definition secondary_wanted (ic : icplan) : bool :=
  existsb (fun isp => negb (sp_own (is_sp isp)) &&
    existsb (secondary_rule_wanted (secondary_allowed ic)) (is_prs isp)) (ic_isps ic).
(** Whether some stratum is recursive: its relations' parts may be retained. *)
Definition rec_wanted (ic : icplan) : bool := existsb (fun isp => sp_own (is_sp isp)) (ic_isps ic).

Definition secondary_plan_out (budget : nat) (allowed : rel -> bool) (T : itab) (M : imap)
  (ipr : iprule) (cache : secondary_cache) : db * secondary_cache :=
  if secondary_rule_wanted allowed (ipr_pr ipr) then
    match pr_copy (ipr_pr ipr) with
    | Some _ => (plan_out_i T M ipr, cache)
    | None =>
        let rp := iresolve T M (ipr_steps ipr) in
        if rp_empty rp then ([], cache) else
        let (rows, cache') := secondary_run budget allowed rp cache in
        (heads_out (ipr_pr ipr) rows, cache')
    end
  else (plan_out_i T M ipr, cache).

Lemma secondary_plan_out_eq : forall budget allowed T M ipr cache,
  fst (secondary_plan_out budget allowed T M ipr cache) = plan_out_i T M ipr.
Proof.
  intros. unfold secondary_plan_out. destruct (secondary_rule_wanted _ _); [| reflexivity].
  destruct (pr_copy (ipr_pr ipr)) as [[r n]|] eqn:E; [reflexivity |].
  unfold plan_out_i. rewrite E. destruct (rp_empty _) eqn:B; [reflexivity |].
  pose proof (secondary_run_eq budget allowed (iresolve T M (ipr_steps ipr)) cache) as H.
  destruct (secondary_run _ _ _ _) as [rows cache']. cbn [fst] in H |- *. rewrite H. reflexivity.
Qed.

Fixpoint secondary_outputs (budget : nat) (allowed : rel -> bool) (T : itab) (M : imap)
  (prs : list iprule) (cache : secondary_cache) : db * secondary_cache :=
  match prs with
  | [] => ([], cache)
  | pr :: rest =>
      let (fs, c1) := secondary_plan_out budget allowed T M pr cache in
      let (tail, c2) := secondary_outputs budget allowed T M rest c1 in (fs ++ tail, c2)
  end.

Lemma secondary_outputs_eq : forall prs budget allowed T M cache,
  fst (secondary_outputs budget allowed T M prs cache) = flat_map (plan_out_i T M) prs.
Proof.
  induction prs as [|pr prs IH]; intros; [reflexivity |]. cbn [secondary_outputs flat_map].
  pose proof (secondary_plan_out_eq budget allowed T M pr cache) as H.
  destruct (secondary_plan_out _ _ _ _ _ _) as [fs c1]. cbn [fst] in H.
  pose proof (IH budget allowed T M c1) as Ht.
  destruct (secondary_outputs _ _ _ _ _ _) as [tail c2]. cbn [fst] in Ht |- *. rewrite H, Ht. reflexivity.
Qed.

Definition istratum_secondary (budget : nat) (allowed : rel -> bool) (fuel : nat) (isp : isplan)
  (T : itab) (M : imap) (K : rcache) (cache : secondary_cache) (R : rec_cache)
  : ((option (itab * imap) * rcache) * secondary_cache) * rec_cache :=
  if sp_own (is_sp isp) then
    let (fast, R') := istratum_rec budget fuel isp T M R in
    match fast with
    | Some result => ((result, K), cache, R')
    | None => (istratum_memo fuel isp T M K, cache, R')
    end
  else
  match fuel with
  | 0 => ((None, K), cache, R)
  | S _ =>
      let M1 := iindex_cols (is_cix isp) (iindex (is_ix isp) M) in
      let (fs, cache') := secondary_outputs budget allowed T M1 (is_iprs isp) cache in
      ((Some (iadd fs (T,M1)), K), cache', R)
  end.

Lemma istratum_secondary_eq : forall budget allowed fuel isp T M K cache R, rcache_ok K ->
  fst (fst (fst (istratum_secondary budget allowed fuel isp T M K cache R))) = istratum fuel isp T M /\
  rcache_ok (snd (fst (fst (istratum_secondary budget allowed fuel isp T M K cache R)))).
Proof.
  intros budget allowed fuel isp T M K cache R HK. unfold istratum_secondary.
  destruct (sp_own (is_sp isp)) eqn:E.
  - destruct (istratum_rec budget fuel isp T M R) as [[result|] R'] eqn:F; cbn [fst snd].
    + split; [exact (istratum_rec_eq _ _ _ _ _ _ _ _ F) | exact HK].
    + apply istratum_memo_spec, HK.
  - unfold istratum. rewrite E. destruct fuel; [split; [reflexivity | exact HK] |].
    pose proof (secondary_outputs_eq (is_iprs isp) budget allowed T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) cache) as H.
    destruct (secondary_outputs _ _ _ _ _ _) as [fs cache']. cbn [fst snd] in H |- *. rewrite H. split; [reflexivity | exact HK].
Qed.

Lemma istratum_secondary_bounded : forall budget allowed fuel isp T M K cache R, rec_bounded budget R ->
  rec_bounded budget (snd (istratum_secondary budget allowed fuel isp T M K cache R)).
Proof.
  intros budget allowed fuel isp T M K cache R H. unfold istratum_secondary.
  destruct (sp_own (is_sp isp)).
  - pose proof (istratum_rec_bounded budget fuel isp T M R H) as B.
    destruct (istratum_rec budget fuel isp T M R) as [[result|] R']; exact B.
  - destruct fuel; [exact H |]. destruct (secondary_outputs _ _ _ _ _ _). exact H.
Qed.

Fixpoint irun_secondary (budget : nat) (allowed : rel -> bool) (fuel i : nat) (isps : list isplan)
  (DS : NatSet.t) (T : itab) (M : imap) (K : rcache) (cache : secondary_cache) (R : rec_cache)
  : ((option (itab * imap) * rcache) * secondary_cache) * rec_cache :=
  match isps with
  | [] => ((Some (T,M), K), cache, R)
  | isp :: rest =>
      if NatSet.mem i DS then
        let '(result, K1, c1, R1) := istratum_secondary budget allowed fuel isp T (iclear (is_heads isp) M) K cache R in
        match result with
        | Some (T1,M1) =>
            let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp) in
            irun_secondary budget allowed fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS) T1 M1 K1 c1 R1
        | None => ((None,K1), c1, R1)
        end
      else irun_secondary budget allowed fuel (S i) rest DS T M K cache R
  end.

Theorem irun_secondary_eq : forall isps budget allowed fuel i DS T M K cache R, rcache_ok K ->
  fst (fst (fst (irun_secondary budget allowed fuel i isps DS T M K cache R))) = irun fuel i isps DS T M /\
  rcache_ok (snd (fst (fst (irun_secondary budget allowed fuel i isps DS T M K cache R)))).
Proof.
  induction isps as [|isp rest IH]; intros budget allowed fuel i DS T M K cache R HK; [split; [reflexivity | exact HK] |].
  cbn [irun_secondary irun].
  destruct (NatSet.mem i DS); [| apply IH, HK].
  pose proof (istratum_secondary_eq budget allowed fuel isp T (iclear (is_heads isp) M) K cache R HK) as H.
  destruct (istratum_secondary _ _ _ _ _ _ _ _ _) as [[[result K1] c1] R1]. cbn [fst snd] in H.
  destruct H as [H HK1]. rewrite <- H.
  destruct result as [[T1 M1]|]; [apply IH, HK1 | split; [reflexivity | exact HK1]].
Qed.

Theorem irun_secondary_bounded : forall isps budget allowed fuel i DS T M K cache R, rec_bounded budget R ->
  rec_bounded budget (snd (irun_secondary budget allowed fuel i isps DS T M K cache R)).
Proof.
  induction isps as [|isp rest IH]; intros budget allowed fuel i DS T M K cache R H; [exact H |].
  cbn [irun_secondary]. destruct (NatSet.mem i DS); [| apply IH, H].
  pose proof (istratum_secondary_bounded budget allowed fuel isp T (iclear (is_heads isp) M) K cache R H) as B.
  destruct (istratum_secondary _ _ _ _ _ _ _ _ _) as [[[result K1] c1] R1]. cbn [snd] in B.
  destruct result as [[T1 M1]|]; [apply IH, B | exact B].
Qed.

Definition citick_go_secondary (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (cache : secondary_cache) (R : rec_cache)
  : ((option id_result * rcache) * secondary_cache) * rec_cache :=
  if Nat.eqb budget 0 then (citick_go_memo ic Po fuel T M chd inputs K, [], []) else
  let cp := ic_cp ic in
  let irs := fact_rels inputs in
  let (T1,M1) := iadd inputs (T,M) in
  let '(result, K', c1, R') := irun_secondary budget (secondary_allowed ic) fuel 0 (ic_isps ic)
    (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 K cache R in
  match result with
  | Some (T2,Mf) =>
      let Mi := iindex (ic_nix ic) Mf in
      let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
      let '(T3,M2,ad,rm,ch) := next_step_qi q T2 Mi (ic_icns ic) Mi in
      let (T4,M3) := iclear_n T3 irs M2 in
      let adds := norm ad in let dels := norm ([] ++ rm) in
      ((Some (T4,M3,[] ++ ch ++ irs,adds,dels,norm (flat_map (iget Mf) (ic_outs ic)),Mf), K'),
       secondary_without irs c1, R')
  | None => ((None, K'), [], [])
  end.

Theorem citick_go_secondary_spec : forall budget ic Po fuel T M chd inputs K cache R, rcache_ok K ->
  fst (fst (fst (citick_go_secondary budget ic Po fuel T M chd inputs K cache R))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (citick_go_secondary budget ic Po fuel T M chd inputs K cache R)))).
Proof.
  intros budget ic Po fuel T M chd inputs K cache R H. unfold citick_go_secondary.
  destruct (Nat.eqb budget 0); [apply citick_go_memo_spec, H |].
  unfold citick_go_id. destruct (iadd inputs (T,M)) as [T1 M1].
  pose proof (irun_secondary_eq (ic_isps ic) budget (secondary_allowed ic) fuel 0
    (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 K cache R H) as E.
  destruct (irun_secondary _ _ _ _ _ _ _ _ _ _ _) as [[[result K'] c1] R']. cbn [fst snd] in E.
  destruct E as [<- HK]. destruct result as [[T2 Mf]|]; [| split; [reflexivity | exact HK]].
  destruct (next_step_qi _ _ _ _ _) as [[[[T3 M2] ad] rm] ch]. destruct (iclear_n _ _ _) as [T4 M3].
  split; [reflexivity | exact HK].
Qed.

(** The retained parts stay within the row budget and [RecIndex.rec_limit]. *)
Theorem citick_go_secondary_bounded : forall budget ic Po fuel T M chd inputs K cache R, rec_bounded budget R ->
  rec_bounded budget (snd (citick_go_secondary budget ic Po fuel T M chd inputs K cache R)).
Proof.
  intros budget ic Po fuel T M chd inputs K cache R H. unfold citick_go_secondary.
  assert (H0 : rec_bounded budget []) by (split; cbn; lia).
  destruct (Nat.eqb budget 0); [exact H0 |].
  destruct (iadd inputs (T,M)) as [T1 M1].
  pose proof (irun_secondary_bounded (ic_isps ic) budget (secondary_allowed ic) fuel 0
    (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 K cache R H) as B.
  destruct (irun_secondary _ _ _ _ _ _ _ _ _ _ _) as [[[result K'] c1] R']. cbn [snd] in B.
  destruct result as [[T2 Mf]|]; [| exact H0].
  destruct (next_step_qi _ _ _ _ _) as [[[[T3 M2] ad] rm] ch]. destruct (iclear_n _ _ _) as [T4 M3]. exact B.
Qed.

Print Assumptions citick_go_secondary_spec.
Print Assumptions citick_go_secondary_bounded.
