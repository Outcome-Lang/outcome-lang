(** * Exact, carried memoization of recursive join indexes

    Each entry records the facts and precisely [build_kindex first_key] of
    those facts. Reuse requires full fact-list equality, never a hash match.
    The ordinary relation map is unchanged: the memo is separate evaluator
    state, so all existing id-map agreement theorems continue to apply.
    One entry per relation bounds history; a missing indexed relation drops
    its entry. Failure and fuel behavior are identical to the original path. *)
From Stdlib Require Import String List Bool.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan IvmTick IdMap.
Import ListNotations.

Definition rcache := RMap.t (db * kindex).
Definition rcache_empty : rcache := RMap.empty (db * kindex).
Definition rcache_ok (K : rcache) : Prop :=
  forall key fs ix, RMap.find key K = Some (fs, ix) -> ix = build_kindex first_key fs.

Lemma rcache_empty_ok : rcache_ok rcache_empty.
Proof. intros key fs ix H. rewrite RMapF.empty_o in H. discriminate. Qed.

Definition cached_index (r : rel) (fs : db) (K : rcache) : kindex :=
  match RMap.find (VStr r) K with
  | Some (old, ix) => if facts_eqb fs old then ix else build_kindex first_key fs
  | None => build_kindex first_key fs
  end.

Lemma cached_index_eq : forall r fs K, rcache_ok K -> cached_index r fs K = build_kindex first_key fs.
Proof.
  intros r fs K H. unfold cached_index.
  destruct (RMap.find (VStr r) K) as [[old ix]|] eqn:E; [| reflexivity].
  destruct (facts_eqb fs old) eqn:Eq; [| reflexivity].
  apply facts_eqb_eq in Eq. subst old. apply (H _ _ _ E).
Qed.

Lemma rcache_add_ok : forall K key fs ix, rcache_ok K -> ix = build_kindex first_key fs ->
  rcache_ok (RMap.add key (fs, ix) K).
Proof.
  intros K key fs ix H Ei q xs j E. rewrite RMapF.add_o in E.
  destruct (RMap.E.eq_dec key q); [injection E as <- <-; exact Ei | exact (H _ _ _ E)].
Qed.

Lemma rcache_remove_ok : forall K key, rcache_ok K -> rcache_ok (RMap.remove key K).
Proof.
  intros K key H q fs ix E. rewrite RMapF.remove_o in E.
  destruct (RMap.E.eq_dec key q); [discriminate | exact (H _ _ _ E)].
Qed.

Definition memo_index1 (r : rel) (m : rmap) (K : rcache) : rmap * rcache :=
  match RMap.find (VStr r) m with
  | Some (fs, None) =>
      let ix := cached_index r fs K in
      (RMap.add (VStr r) (fs, Some ix) m, RMap.add (VStr r) (rows_force fs, ix) K)
  | Some (_, Some _) => (m, K)
  | None => (m, RMap.remove (VStr r) K)
  end.

Lemma memo_index1_spec : forall r m K, rcache_ok K ->
  fst (memo_index1 r m K) = rm_index1 m r /\ rcache_ok (snd (memo_index1 r m K)).
Proof.
  intros r m K H. unfold memo_index1, rm_index1.
  destruct (RMap.find (VStr r) m) as [[fs [ix|]]|]; cbn [fst snd].
  - split; [reflexivity | exact H].
  - rewrite cached_index_eq by exact H. split; [reflexivity | apply rcache_add_ok; auto].
  - split; [reflexivity | apply rcache_remove_ok, H].
Qed.

Fixpoint memo_index (rs : list rel) (m : rmap) (K : rcache) : rmap * rcache :=
  match rs with
  | [] => (m, K)
  | r :: rs' => let (m', K') := memo_index1 r m K in memo_index rs' m' K'
  end.

Lemma memo_index_spec : forall rs m K, rcache_ok K ->
  fst (memo_index rs m K) = rm_index rs m /\ rcache_ok (snd (memo_index rs m K)).
Proof.
  induction rs as [|r rs IH]; intros m K H; [split; [reflexivity | exact H] |].
  pose proof (memo_index1_spec r m K H) as S.
  cbn [memo_index]. destruct (memo_index1 r m K) as [m' K']. cbn [fst snd] in S.
  destruct S as [-> HK]. apply IH, HK.
Qed.

Definition build_index_memo (rels srels : list rel) (d : db) (K : rcache) : index * rcache :=
  let (m, K') := memo_index rels (build_rmap (filter_rel (fun x => mem x srels) (fun _ => true) d)) K in
  (mk_index m srels, K').

Lemma build_index_memo_spec : forall rels srels d K, rcache_ok K ->
  fst (build_index_memo rels srels d K) = build_index rels srels d /\
  rcache_ok (snd (build_index_memo rels srels d K)).
Proof.
  intros rels srels d K H. unfold build_index_memo, build_index.
  pose proof (memo_index_spec rels (build_rmap (filter_rel (fun x => mem x srels) (fun _ => true) d)) K H) as S.
  destruct (memo_index rels _ K) as [m K']. cbn [fst snd] in *. destruct S as [-> HK]. auto.
Qed.

Definition saturate_memo (fuel : nat) (rs : list rule) (d : db) (K : rcache) : option db * rcache :=
  let rels := stratum_ix_rels rs in
  let (ix, K') := build_index_memo rels (stratum_rd_rels rs) d K in
  ((if reads_own rs then
      if sorted_b d then
        sat_split_x fuel ix (map (scompile rs rels (ix_srels ix)) rs)
          (filter_rel (frozen_rel rs) (fun _ => true) d) None
          (filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d)
      else saturate_ref fuel rs d
    else sat_loop fuel rels ix rs [] None d), K').

Lemma saturate_memo_spec : forall fuel rs d K, rcache_ok K ->
  fst (saturate_memo fuel rs d K) = saturate_x fuel rs d /\
  rcache_ok (snd (saturate_memo fuel rs d K)).
Proof.
  intros fuel rs d K H. unfold saturate_memo, saturate_x.
  pose proof (build_index_memo_spec (stratum_ix_rels rs) (stratum_rd_rels rs) d K H) as S.
  destruct (build_index_memo _ _ _ _) as [ix K']. cbn [fst snd] in S.
  destruct S as [-> HK]. split; [reflexivity | exact HK].
Qed.

Definition istratum_memo (fuel : nat) (isp : isplan) (T : itab) (M : imap) (K : rcache)
  : option (itab * imap) * rcache :=
  let sp := is_sp isp in
  if sp_own sp then
    let (result, K') := saturate_memo fuel (sp_rules sp) (norm (flat_map (iget M) (is_all isp))) K in
    (option_map (fun ds => iadd (filter_rel (fun x => mem x (sp_heads sp)) (fun _ => true) ds) (T, M)) result, K')
  else (istratum fuel isp T M, K).

Lemma istratum_memo_spec : forall fuel isp T M K, rcache_ok K ->
  fst (istratum_memo fuel isp T M K) = istratum fuel isp T M /\
  rcache_ok (snd (istratum_memo fuel isp T M K)).
Proof.
  intros fuel isp T M K H. unfold istratum_memo.
  destruct (sp_own (is_sp isp)) eqn:E; [| split; [reflexivity | exact H]].
  pose proof (saturate_memo_spec fuel (sp_rules (is_sp isp)) (norm (flat_map (iget M) (is_all isp))) K H) as S.
  destruct (saturate_memo _ _ _ _) as [result K']. cbn [fst snd] in S. destruct S as [-> HK].
  split; [unfold istratum; rewrite E; destruct (saturate_x _ _ _); reflexivity | exact HK].
Qed.

Fixpoint irun_memo (fuel i : nat) (isps : list isplan) (DS : NatSet.t) (T : itab) (M : imap) (K : rcache)
  : option (itab * imap) * rcache :=
  match isps with
  | [] => (Some (T, M), K)
  | isp :: rest =>
      if NatSet.mem i DS then
        let (result, K1) := istratum_memo fuel isp T (iclear (is_heads isp) M) K in
        match result with
        | Some (T1, M1) =>
            let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp) in
            irun_memo fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS) T1 M1 K1
        | None => (None, K1)
        end
      else irun_memo fuel (S i) rest DS T M K
  end.

Lemma irun_memo_spec : forall isps fuel i DS T M K, rcache_ok K ->
  fst (irun_memo fuel i isps DS T M K) = irun fuel i isps DS T M /\
  rcache_ok (snd (irun_memo fuel i isps DS T M K)).
Proof.
  induction isps as [|isp rest IH]; intros fuel i DS T M K H; [split; [reflexivity | exact H] |].
  cbn [irun_memo irun]. destruct (NatSet.mem i DS); [| apply IH, H].
  pose proof (istratum_memo_spec fuel isp T (iclear (is_heads isp) M) K H) as S.
  destruct (istratum_memo _ _ _ _ _) as [result K1]. cbn [fst snd] in S.
  destruct S as [E HK]. rewrite <- E. destruct result as [[T1 M1]|]; [apply IH, HK | split; [reflexivity | exact HK]].
Qed.

Definition id_result := (itab * imap * list rel * db * db * db * imap)%type.
Definition citick_go_memo (ic : icplan) (Po : option imap) (fuel : nat)
    (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) : option id_result * rcache :=
  if existsb (fun isp => sp_own (is_sp isp)) (ic_isps ic) then
  let cp := ic_cp ic in
  let irs := fact_rels inputs in
  let (T1, M1) := iadd inputs (T, M) in
  let (result, K') := irun_memo fuel 0 (ic_isps ic) (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 K in
  ((match result with
    | Some (T2, Mf) =>
        let Mi := iindex (ic_nix ic) Mf in
        let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
        let '(T3, M2, ad, rm, ch) := next_step_qi q T2 Mi (ic_icns ic) Mi in
        let (T4, M3) := iclear_n T3 irs M2 in
        Some (T4, M3, [] ++ ch ++ irs, norm ad, norm ([] ++ rm), norm (flat_map (iget Mf) (ic_outs ic)), Mf)
    | None => None
    end), K')
  else (citick_go_id ic Po fuel T M chd inputs, K).

Theorem citick_go_memo_spec : forall ic Po fuel T M chd inputs K, rcache_ok K ->
  fst (citick_go_memo ic Po fuel T M chd inputs K) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (citick_go_memo ic Po fuel T M chd inputs K)).
Proof.
  intros ic Po fuel T M chd inputs K H. unfold citick_go_memo.
  destruct (existsb (fun isp => sp_own (is_sp isp)) (ic_isps ic));
    [| split; [reflexivity | exact H]].
  unfold citick_go_id.
  destruct (iadd inputs (T, M)) as [T1 M1].
  pose proof (irun_memo_spec (ic_isps ic) fuel 0 (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 K H) as S.
  destruct (irun_memo _ _ _ _ _ _ _) as [result K']. cbn [fst snd] in S.
  destruct S as [-> HK]. split; [reflexivity | exact HK].
Qed.

Print Assumptions citick_go_memo_spec.
