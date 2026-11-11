(** * Grid access paths for resolved plans

    Recognize adjacent integer lower/upper guards on newly bound columns.
    A scan's grid is built once when the plan is resolved, then reused for
    all outer rows. The original guards still run. The theorem is equality
    of lists, on arbitrary (even malformed or duplicate) source rows. *)

From Stdlib Require Import String List Bool ZArith Lia.
From OC Require Import Types Order Expr Rules Safety Plan ReadPlan Grid.
Import ListNotations.

Fixpoint grid_outer (n : nat) (e : ctree) : option ctree :=
  match e with
  | CVar i => if Nat.leb n i then Some (CVar (i - n)) else None
  | CConst v => Some (CConst v)
  | CUn op a => option_map (CUn op) (grid_outer n a)
  | CBin op a b =>
      match grid_outer n a, grid_outer n b with Some a', Some b' => Some (CBin op a' b') | _, _ => None end
  | _ => None
  end.

Lemma grid_outer_ok : forall e n e', grid_outer n e = Some e' ->
  forall pre sv, length pre = n -> teval (pre ++ sv) e = teval sv e'.
Proof.
  induction e; intros n e' H pre sv N; cbn [grid_outer] in H; try discriminate.
  - destruct (Nat.leb n i) eqn:E; [| discriminate]. injection H as <-.
    cbn [teval]. rewrite nth_error_app2 by (apply Nat.leb_le in E; lia). rewrite N. reflexivity.
  - injection H as <-. reflexivity.
  - destruct (grid_outer n e) as [a|] eqn:E; [| discriminate]. injection H as <-.
    cbn [teval]. rewrite (IHe _ _ E _ _ N). reflexivity.
  - destruct (grid_outer n e1) as [a|] eqn:Ea; [| discriminate].
    destruct (grid_outer n e2) as [b|] eqn:Eb; [| discriminate]. injection H as <-.
    cbn [teval]. rewrite (IHe1 _ _ Ea _ _ N), (IHe2 _ _ Eb _ _ N). reflexivity.
Qed.

Definition grid_nbinds (os : list colop) := length (filter (fun o => match o with OBind => true | _ => false end) os).
Fixpoint grid_binds (os : list colop) (vs : list value) : option (list value) :=
  match os, vs with
  | [], [] => Some []
  | o :: os', v :: vs' =>
      match grid_binds os' vs' with
      | Some tail => Some (tail ++ match o with OBind => [v] | _ => [] end)
      | None => None
      end
  | _, _ => None
  end.

Lemma grid_binds_ok : forall os vs sv sv', exec_cols os sv vs = Some sv' ->
  exists pre, grid_binds os vs = Some pre /\ length pre = grid_nbinds os /\ sv' = pre ++ sv.
Proof.
  induction os as [|o os IH]; intros vs sv sv' H; destruct vs as [|v vs]; try discriminate.
  - injection H as <-. exists []. auto.
  - cbn [exec_cols] in H.
    destruct o as [|c|i|];
      try (destruct (value_eqb c v); [| discriminate]);
      try (destruct (nth_error sv i); [destruct (value_eqb v0 v); [| discriminate] | discriminate]);
      destruct (IH _ _ _ H) as [pre [B [N E]]];
      cbn [grid_binds]; rewrite B; cbn [grid_nbinds filter length] in *.
    + exists (pre ++ []). rewrite app_nil_r. auto.
    + exists (pre ++ []). rewrite app_nil_r. auto.
    + exists (pre ++ []). rewrite app_nil_r. auto.
    + exists (pre ++ [v]). split; [reflexivity |]. split.
      * rewrite length_app. cbn. unfold grid_nbinds in *. cbn in *. lia.
      * rewrite <- app_assoc. exact E.
Qed.

(** Each recognized half-bound carries a strictness bit. *)
Record grid_half := mk_grid_half { gh_slot : nat; gh_expr : cexpr; gh_strict : bool }.
Definition grid_lower (n : nat) (e : ctree) : option grid_half :=
  match e with
  | CBin op a (CVar i) =>
      match op with
      | OLe | OLt =>
          if Nat.ltb i n then
            match grid_outer n a with
            | Some a' => Some (mk_grid_half i (mk_cexpr a' (ccompile a') (ccompile_correct a'))
                                              (match op with OLt => true | _ => false end))
            | None => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.
Definition grid_upper (n : nat) (e : ctree) : option grid_half :=
  match e with
  | CBin op (CVar i) b =>
      match op with
      | OLe | OLt =>
          if Nat.ltb i n then
            match grid_outer n b with
            | Some b' => Some (mk_grid_half i (mk_cexpr b' (ccompile b') (ccompile_correct b'))
                                              (match op with OLt => true | _ => false end))
            | None => None
            end
          else None
      | _ => None
      end
  | _ => None
  end.
Definition grid_low (h : grid_half) (sv : list value) : option Z :=
  match ceval sv (gh_expr h) with Some (VInt z) => Some (if gh_strict h then (z + 1)%Z else z) | _ => None end.
Definition grid_high (h : grid_half) (sv : list value) : option Z :=
  match ceval sv (gh_expr h) with Some (VInt z) => Some (if gh_strict h then (z - 1)%Z else z) | _ => None end.

Lemma grid_lower_ok : forall e n h, grid_lower n e = Some h ->
  forall pre sv, length pre = n -> teval (pre ++ sv) e = Some (VBool true) ->
  exists z lo, nth_error pre (gh_slot h) = Some (VInt z) /\ grid_low h sv = Some lo /\ (lo <= z)%Z.
Proof.
  intros e n h H pre sv N E. destruct e; cbn [grid_lower] in H; try discriminate.
  destruct e2; try discriminate. destruct o; try discriminate;
    destruct (Nat.ltb i n) eqn:Hi; try discriminate;
    destruct (grid_outer n e1) as [a|] eqn:Ha; try discriminate;
    injection H as <-; cbn [teval] in E;
    rewrite (grid_outer_ok _ _ _ Ha _ _ N), nth_error_app1 in E by (apply Nat.ltb_lt in Hi; lia);
    destruct (teval sv a) as [[]|] eqn:Va; try discriminate;
    destruct (nth_error pre i) as [[]|] eqn:Vi; try discriminate;
    cbn [eval_binop] in E; injection E as E.
  - exists z0, (z + 1)%Z. unfold grid_low. cbn [gh_slot gh_expr gh_strict]. rewrite ceval_t. cbn [ce_t]. rewrite Va.
    split; [exact Vi |]. split; [reflexivity |]. apply Z.ltb_lt in E. lia.
  - exists z0, z. unfold grid_low. cbn [gh_slot gh_expr gh_strict]. rewrite ceval_t. cbn [ce_t]. rewrite Va.
    split; [exact Vi |]. split; [reflexivity |]. apply Z.leb_le, E.
Qed.

Lemma grid_upper_ok : forall e n h, grid_upper n e = Some h ->
  forall pre sv, length pre = n -> teval (pre ++ sv) e = Some (VBool true) ->
  exists z hi, nth_error pre (gh_slot h) = Some (VInt z) /\ grid_high h sv = Some hi /\ (z <= hi)%Z.
Proof.
  intros e n h H pre sv N E. destruct e; cbn [grid_upper] in H; try discriminate.
  destruct e1; try discriminate. destruct o; try discriminate;
    destruct (Nat.ltb i n) eqn:Hi; try discriminate;
    destruct (grid_outer n e2) as [b|] eqn:Hb; try discriminate;
    injection H as <-; cbn [teval] in E;
    rewrite (grid_outer_ok _ _ _ Hb _ _ N), nth_error_app1 in E by (apply Nat.ltb_lt in Hi; lia);
    destruct (teval sv b) as [[]|] eqn:Vb; try discriminate;
    destruct (nth_error pre i) as [[]|] eqn:Vi; try discriminate;
    cbn [eval_binop] in E; injection E as E.
  - exists z0, (z - 1)%Z. unfold grid_high. cbn [gh_slot gh_expr gh_strict]. rewrite ceval_t. cbn [ce_t]. rewrite Vb.
    split; [exact Vi |]. split; [reflexivity |]. apply Z.ltb_lt in E. lia.
  - exists z0, z. unfold grid_high. cbn [gh_slot gh_expr gh_strict]. rewrite ceval_t. cbn [ce_t]. rewrite Vb.
    split; [exact Vi |]. split; [reflexivity |]. apply Z.leb_le, E.
Qed.

Definition grid_dim := (grid_half * grid_half)%type.
Definition grid_pair1 (n : nat) (a b : cexpr) : option grid_dim :=
  match grid_lower n (ce_t a), grid_upper n (ce_t b) with
  | Some lo, Some hi => if Nat.eqb (gh_slot lo) (gh_slot hi) then Some (lo, hi) else None
  | _, _ => None
  end.
Definition grid_pair (n : nat) (a b : cexpr) : option grid_dim :=
  match grid_pair1 n a b with Some h => Some h | None => grid_pair1 n b a end.

Definition grid_dim_ok (h : grid_dim) (pre sv : list value) : Prop :=
  exists z lo hi, nth_error pre (gh_slot (fst h)) = Some (VInt z) /\
    grid_low (fst h) sv = Some lo /\ grid_high (snd h) sv = Some hi /\ (lo <= z <= hi)%Z.

Lemma grid_pair1_ok : forall n a b h pre sv, grid_pair1 n a b = Some h -> length pre = n ->
  ceval (pre ++ sv) a = Some (VBool true) -> ceval (pre ++ sv) b = Some (VBool true) -> grid_dim_ok h pre sv.
Proof.
  intros n a b h pre sv H N A B. unfold grid_pair1 in H.
  rewrite ceval_t in A, B.
  destruct (grid_lower n (ce_t a)) as [lo|] eqn:L; [| discriminate].
  destruct (grid_upper n (ce_t b)) as [hi|] eqn:U; [| discriminate].
  destruct (Nat.eqb _ _) eqn:S; [| discriminate]. injection H as <-. apply Nat.eqb_eq in S.
  destruct (grid_lower_ok _ _ _ L _ _ N A) as [z [l [Iz [El Lz]]]].
  destruct (grid_upper_ok _ _ _ U _ _ N B) as [z' [u [Iz' [Eu Uz]]]].
  rewrite <- S in Iz'. assert (z' = z) by congruence. subst z'.
  exists z, l, u. auto.
Qed.

Lemma grid_pair_ok : forall n a b h pre sv, grid_pair n a b = Some h -> length pre = n ->
  ceval (pre ++ sv) a = Some (VBool true) -> ceval (pre ++ sv) b = Some (VBool true) -> grid_dim_ok h pre sv.
Proof.
  intros n a b h pre sv H N A B. unfold grid_pair in H.
  destruct (grid_pair1 n a b) as [h'|] eqn:E.
  - injection H as <-. eapply grid_pair1_ok; eauto.
  - eapply grid_pair1_ok; eauto.
Qed.

(** Up to two dimensions: the first adjacent guard pairs after the scan.
    Other guard shapes and bounds involving the scanned row keep the scan. *)
Fixpoint grid_hints (fuel n : nat) (p : list rstep) : list grid_dim :=
  match fuel, p with
  | S fuel', RIf a :: RIf b :: p' =>
      match grid_pair n a b with Some h => h :: grid_hints fuel' n p' | None => [] end
  | _, _ => []
  end.

Lemma grid_if_live : forall e p sv, rexec (RIf e :: p) sv <> [] ->
  ceval sv e = Some (VBool true) /\ rexec p sv <> [].
Proof.
  intros e p sv H. cbn [rexec] in H. destruct (ceval sv e) as [[]|] eqn:E; try contradiction.
  destruct b; [auto | contradiction].
Qed.

Lemma grid_hints_ok : forall fuel n p pre sv, length pre = n -> rexec p (pre ++ sv) <> [] ->
  Forall (fun h => grid_dim_ok h pre sv) (grid_hints fuel n p).
Proof.
  induction fuel as [|fuel IH]; intros n p pre sv N H; [constructor |].
  destruct p as [|st p]; [constructor |]. destruct st; try constructor.
  destruct p as [|st p]; [constructor |]. destruct st; try constructor.
  cbn [grid_hints]. destruct (grid_pair n e e0) as [h|] eqn:E; [| constructor].
  destruct (grid_if_live _ _ _ H) as [A H1]. destruct (grid_if_live _ _ _ H1) as [B H2].
  constructor; [eapply grid_pair_ok; eauto | eapply IH; eauto].
Qed.

Fixpoint grid_limits (hs : list grid_dim) (sv : list value) : option (list (Z * Z)) :=
  match hs with
  | [] => Some []
  | (lo, hi) :: hs' =>
      match grid_low lo sv, grid_high hi sv, grid_limits hs' sv with
      | Some l, Some u, Some bs => Some ((l, u) :: bs)
      | _, _, _ => None
      end
  end.
Fixpoint grid_points (hs : list grid_dim) (pre : list value) : option (list Z) :=
  match hs with
  | [] => Some []
  | (lo, _) :: hs' =>
      match nth_error pre (gh_slot lo), grid_points hs' pre with
      | Some (VInt z), Some zs => Some (z :: zs)
      | _, _ => None
      end
  end.

Lemma grid_limits_points : forall hs pre sv, Forall (fun h => grid_dim_ok h pre sv) hs ->
  exists bs zs, grid_limits hs sv = Some bs /\ grid_points hs pre = Some zs /\ Forall2 grid_between zs bs.
Proof.
  intros hs pre sv H. induction H as [|[lo hi] hs H Htail IH].
  - exists [], []. repeat split. constructor.
  - destruct H as [z [l [u [Iz [El [Eu B]]]]]]. destruct IH as [bs [zs [Eb [Ez Bz]]]].
    exists ((l, u) :: bs), (z :: zs). cbn [grid_limits grid_points fst snd] in *.
    rewrite Iz, El, Eu, Eb, Ez. repeat split. constructor; assumption.
Qed.

Definition grid_fact (f : fact) : value := VPair (VStr (fst f)) (list_to_value (snd f)).
Definition grid_unfact (v : value) : fact :=
  match v with VPair (VStr r) vs => (r, elems vs) | _ => (EmptyString, []) end.
Lemma grid_fact_roundtrip : forall f, grid_unfact (grid_fact f) = f.
Proof.
  intros [r vs]. unfold grid_unfact, grid_fact. cbn [fst snd]. f_equal.
  induction vs; cbn; congruence.
Qed.

Definition grid_row_key (os : list colop) (hs : list grid_dim) (v : value) : value :=
  match grid_binds os (snd (grid_unfact v)) with
  | Some pre => match grid_points hs pre with Some zs => grid_key 32 zs | None => VUnit end
  | None => VUnit
  end.

Fixpoint grid_encode_tags (fs : db) (n : Z) (acc : list value) : list value :=
  match fs with
  | [] => acc
  | f :: fs' => grid_encode_tags fs' (n + 1) (VPair (VInt n) (grid_fact f) :: acc)
  end.
Lemma grid_encode_tags_eq : forall fs n acc,
  grid_encode_tags fs n acc = rev_append (grid_tag n (map grid_fact fs)) acc.
Proof. induction fs; intros n acc; cbn; [reflexivity | apply IHfs]. Qed.

Definition grid_tagged_facts (fs : db) : list value := rev_append (grid_encode_tags fs 0 []) [].
Lemma grid_tagged_facts_eq : forall fs, grid_tagged_facts fs = grid_tag 0 (map grid_fact fs).
Proof.
  intros fs. unfold grid_tagged_facts. rewrite grid_encode_tags_eq, !rev_append_rev, !app_nil_r, rev_involutive. reflexivity.
Qed.

Definition grid_table (os : list colop) (hs : list grid_dim) (fs : db) : grid_map :=
  grid_build (fun t => grid_row_key os hs (grid_payload t)) (grid_tagged_facts fs).

Definition grid_lookup (os : list colop) (hs : list grid_dim) (fs : db) (m : grid_map) (sv : list value) : db :=
  match grid_limits hs sv with
  | Some bs => match grid_box 32 bs with
               | Some ks => map (fun t => grid_unfact (grid_payload t)) (grid_pick m ks)
               | None => fs
               end
  | None => fs
  end.

Lemma grid_lookup_filter : forall os hs fs sv bs ks, grid_limits hs sv = Some bs -> grid_box 32 bs = Some ks ->
  grid_lookup os hs fs (grid_table os hs fs) sv =
  filter (fun f => grid_mem (grid_row_key os hs (grid_fact f)) ks) fs.
Proof.
  intros os hs fs sv bs ks H B. unfold grid_lookup. rewrite H, B.
  unfold grid_table. rewrite grid_tagged_facts_eq, <- map_map, grid_pick_payload.
  replace (filter (fun v => grid_mem (grid_row_key os hs v) ks) (map grid_fact fs))
    with (map grid_fact (filter (fun f => grid_mem (grid_row_key os hs (grid_fact f)) ks) fs))
    by exact (grid_map_filter fact value grid_fact (fun v => grid_mem (grid_row_key os hs v) ks) fs).
  rewrite map_map. rewrite (map_ext _ (fun f => f)) by apply grid_fact_roundtrip. apply map_id.
Qed.

Lemma grid_live_key : forall os p sv f sv' bs ks, exec_cols os sv (snd f) = Some sv' -> rexec p sv' <> [] ->
  grid_limits (grid_hints 2 (grid_nbinds os) p) sv = Some bs -> grid_box 32 bs = Some ks ->
  grid_mem (grid_row_key os (grid_hints 2 (grid_nbinds os) p) (grid_fact f)) ks = true.
Proof.
  intros os p sv f sv' bs ks E H B K.
  destruct (grid_binds_ok _ _ _ _ E) as [pre [Bp [N ->]]].
  pose proof (grid_hints_ok 2 _ _ _ _ N H) as HH.
  destruct (grid_limits_points _ _ _ HH) as [bs' [zs [Eb [Ez Hz]]]].
  rewrite B in Eb. injection Eb as <-. apply grid_mem_spec.
  unfold grid_row_key. rewrite grid_fact_roundtrip, Bp, Ez. eapply grid_box_complete; eauto.
Qed.

Lemma grid_flat_filter : forall A B (f : A -> list B) p l,
  (forall x, p x = false -> f x = []) -> flat_map f (filter p l) = flat_map f l.
Proof.
  intros A B f p l H. induction l; cbn; [reflexivity |].
  destruct (p a) eqn:E; cbn; rewrite IHl; [reflexivity | rewrite H by exact E; reflexivity].
Qed.

Definition grid_scan_body (r : rel) (os : list colop) (p : list rstep) (sv : list value) (f : fact) :=
  if String.eqb (fst f) r then
    match exec_cols os sv (snd f) with Some sv' => rexec p sv' | None => [] end
  else [].

Lemma grid_scan_eq : forall os p fs r sv,
  let hs := grid_hints 2 (grid_nbinds os) p in
  flat_map (grid_scan_body r os p sv) (grid_lookup os hs fs (grid_table os hs fs) sv) =
  flat_map (grid_scan_body r os p sv) fs.
Proof.
  intros os p fs r sv hs. unfold grid_lookup.
  destruct (grid_limits hs sv) as [bs|] eqn:B; [| reflexivity].
  destruct (grid_box 32 bs) as [ks|] eqn:K; [| reflexivity].
  pose proof (grid_lookup_filter os hs fs sv bs ks B K) as F.
  unfold grid_lookup in F. rewrite B, K in F. rewrite F. apply grid_flat_filter.
  intros f N. unfold grid_scan_body. destruct (String.eqb (fst f) r); [| reflexivity].
  destruct (exec_cols os sv (snd f)) as [sv'|] eqn:E; [| reflexivity].
  destruct (rexec p sv') as [|x xs] eqn:R; [reflexivity |].
  exfalso. assert (H : rexec p sv' <> []) by (rewrite R; discriminate).
  pose proof (grid_live_key os p sv f sv' bs ks E H B K) as Live. change (grid_mem (grid_row_key os hs (grid_fact f)) ks = true) in Live. congruence.
Qed.

Record grid_access := mk_grid_access {
  ga_cols : list colop;
  ga_hints : list grid_dim;
  ga_rows : db;
  ga_map : grid_map
}.
Definition grid_access_of (st : rstep) (tail : list rstep) : option grid_access :=
  match st with
  | RScan _ (Some (fs, _)) KNone os =>
      match grid_hints 2 (grid_nbinds os) tail with
      | [] => None
      | hs => Some (mk_grid_access os hs fs (grid_table os hs fs))
      end
  | _ => None
  end.

Fixpoint grid_prepare (p : list rstep) : list (rstep * option grid_access) :=
  match p with [] => [] | st :: tail => (st, grid_access_of st tail) :: grid_prepare tail end.

Fixpoint grid_exec (p : list (rstep * option grid_access)) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | (RScan r e k os, acc) :: tail =>
      let fs := match acc with
                | Some a => grid_lookup (ga_cols a) (ga_hints a) (ga_rows a) (ga_map a) sv
                | None => ecands e sv r k
                end in
      flat_map (fun f => if String.eqb (fst f) r then
                  match exec_cols os sv (snd f) with Some sv' => grid_exec tail sv' | None => [] end
                else []) fs
  | (RNot r e k os, _) :: tail =>
      if existsb (matches_c r os sv) (ecands e sv r k) then [] else grid_exec tail sv
  | (RLet e, _) :: tail =>
      match ceval sv e with Some v => grid_exec tail (v :: sv) | None => [] end
  | (RIf e, _) :: tail =>
      match ceval sv e with Some (VBool true) => grid_exec tail sv | _ => [] end
  | (RIn e, _) :: tail =>
      match ceval sv e with Some l => flat_map (fun v => grid_exec tail (v :: sv)) (elems l) | None => [] end
  end.

Theorem grid_exec_eq : forall p sv, grid_exec (grid_prepare p) sv = rexec p sv.
Proof.
  induction p as [|st p IH]; intros sv; [reflexivity |].
  destruct st as [r e k os|r e k os|e|e|e]; cbn [grid_prepare grid_exec rexec].
  - assert (B : forall f, (if String.eqb (fst f) r then
              match exec_cols os sv (snd f) with Some sv' => grid_exec (grid_prepare p) sv' | None => [] end
              else []) = grid_scan_body r os p sv f).
    { intros [rr vs]. unfold grid_scan_body. cbn [fst snd]. destruct (String.eqb rr r); [| reflexivity].
      destruct (exec_cols os sv vs); [apply IH | reflexivity]. }
    rewrite (flat_map_ext _ _ B).
    fold (grid_scan_body r os p sv).
    destruct e as [[fs ix]|]; [| reflexivity]. destruct k; try reflexivity.
    cbn [grid_access_of]. destruct (grid_hints 2 (grid_nbinds os) p) as [|h hs] eqn:H; [reflexivity |].
    cbn [ga_cols ga_hints ga_rows ga_map ecands kval].
    pose proof (grid_scan_eq os p fs r sv) as E. rewrite H in E. exact E.
  - destruct (existsb _ _); [reflexivity | apply IH].
  - destruct (ceval sv e); [apply IH | reflexivity].
  - destruct (ceval sv e) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
  - destruct (ceval sv e); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
Qed.

(** Most rules have no range join: avoid allocating a second plan for them. *)
Fixpoint grid_wanted (p : list rstep) : bool :=
  match p with
  | [] => false
  | RScan _ (Some _) KNone os :: tail =>
      match grid_hints 2 (grid_nbinds os) tail with [] => grid_wanted tail | _ => true end
  | _ :: tail => grid_wanted tail
  end.
Definition grid_rexec (p : list rstep) (sv : list value) : list (list value) :=
  if grid_wanted p then grid_exec (grid_prepare p) sv else read_rexec p sv.
Theorem grid_rexec_eq : forall p sv, grid_rexec p sv = rexec p sv.
Proof. intros p sv. unfold grid_rexec. destruct (grid_wanted p); [apply grid_exec_eq | apply read_rexec_eq]. Qed.

Definition grid_plan_out (m : rmap) (pr : prule) : db :=
  match pr_copy pr with
  | Some (x, n) => filter (fun f => Nat.eqb (length (snd f)) n) (rm_get m (VStr x))
  | None => let rp := resolve_plan m (pr_plan pr) in
            if rp_empty rp then [] else heads_out pr (grid_rexec rp [])
  end.
Theorem grid_plan_out_eq : forall m pr, grid_plan_out m pr = plan_out m pr.
Proof.
  intros m pr. unfold grid_plan_out, plan_out. destruct (pr_copy pr); [reflexivity |].
  destruct (rp_empty _); [reflexivity | rewrite grid_rexec_eq; reflexivity].
Qed.
Corollary grid_rule_out_eq : forall m r, grid_plan_out m (compile_rule r) = flat_out m r.
Proof. intros m r. rewrite grid_plan_out_eq. apply plan_out_eq. Qed.
