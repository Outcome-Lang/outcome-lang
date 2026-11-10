(** * The reach pass: a linear recursive stratum's rounds as one closure

    GirGen compiles a recursive stratum to semi-naive rounds ([cg_rec]): a
    definition for the first round (every rule over the whole database),
    then an [XWhile] whose body runs one round (each linear rule over the
    rows the previous round added, the rows the table lacks kept, merged
    in) until a round adds nothing. For a stratum with one head [H] whose
    only rule past the first round is linear of the shape
    [H(k, z) :- H(k, y), E(y, z)] ([E] a table of an earlier stratum or
    the state: transitive closure, role inheritance, org charts, permission
    closure), every later round is the same join of the delta with [E].
    This pass recognizes that loop (the template [bodyt], checked by
    [teqr]) and replaces it by [fastt]: the state the loop starts from and,
    when the first round added rows, the final state made by one
    [PClosure] (Gir.v; by definition the rounds' result, [cl_go]). Its Wasm
    instance (theories/WasmClosure.v) is a breadth-first search with a
    seen byte per node.

    - [teqr], [teqr_ok]: equality of the templates' expressions.
    - [bs_pos], [adj_window]: in strictly sorted edges, a node's binary
      searches bound exactly its edges.
    - [edget_ok], [joint_ok]: the template's join of the delta [del] with
      [E] is [cl_join E del].
    - [bodyt_ok]: one round of the loop is one step of [cl_go].
    - [loopt_ok]: the loop's result where [cl_go] has one.
    - [rrw_ok]: [fastt] refines the loop, in the definition's environment;
      [rdefs_ok], [reach_prog_ok]; after the fusion pass ([fuse_lines]), [fuse_reach],
      [fuse_reach_ok], [fuse_reach_step_ok]. The statements are
      refinements: where the rewritten program has a value, the original
      has the same one ([PClosure] also bails on edges that are not
      strictly sorted decodable pairs, where the loop may not). *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Gir GirFacts GirGen GirProof GirFuse GirFuseFold GirFuseTab GirFuseLines WasmSearch.
Import ListNotations.

(** ** Equality on the templates' expressions *)

Definition gveqr (a b : gv) : bool :=
  match a, b with
  | GI x, GI y => Z.eqb x y | GB x, GB y => Bool.eqb x y | GU, GU => true
  | _, _ => false
  end.

Definition tyleq (a b : list ty) : bool := if list_eq_dec ty_eq_dec a b then true else false.

Definition primeqr (p q : prim) : bool :=
  match p, q with
  | PBin OEq, PBin OEq | PLen, PLen | PGet, PGet | PArr, PArr | PToList, PToList => true
  | PBsearch n u, PBsearch n' u' => Nat.eqb n n' && Bool.eqb u u'
  | PMergeRows a, PMergeRows b | PSortRows a, PSortRows b | PMinusRows a, PMinusRows b => tyleq a b
  | _, _ => false
  end.

Fixpoint lbr (f : ge -> ge -> bool) (xs ys : list ge) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => f x y && lbr f xs' ys'
  | _, _ => false
  end.

Fixpoint teqr (a b : ge) {struct a} : bool :=
  match a, b with
  | XVar i, XVar j | XGlob i, XGlob j => Nat.eqb i j
  | XConst x, XConst y => gveqr x y
  | XNil, XNil => true
  | XLet x y, XLet x' y' | XCons x y, XCons x' y' | XGLet x y, XGLet x' y' => teqr x x' && teqr y y'
  | XWith es x, XWith fs y => lbr teqr es fs && teqr x y
  | XTup es, XTup fs => lbr teqr es fs
  | XProj n i x, XProj m j y => Nat.eqb n m && Nat.eqb i j && teqr x y
  | XIf c x y, XIf c' x' y' | XMatchL c x y, XMatchL c' x' y' => teqr c c' && teqr x x' && teqr y y'
  | XRange a b c d, XRange a' b' c' d' => teqr a a' && teqr b b' && teqr c c' && teqr d d'
  | XPrim p es, XPrim q fs => primeqr p q && lbr teqr es fs
  | _, _ => false
  end.

Lemma gveqr_ok : forall a b, gveqr a b = true -> a = b.
Proof.
  intros a b H. destruct a, b; cbn [gveqr] in H; try discriminate;
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  end; subst; reflexivity.
Qed.

Lemma primeqr_ok : forall p q, primeqr p q = true -> p = q.
Proof.
  intros p q H. unfold primeqr in H.
  repeat (match goal with H : context [match ?x with _ => _ end] |- _ => is_var x; destruct x end); try discriminate;
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?]
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
  | H : tyleq ?a ?b = true |- _ => unfold tyleq in H; destruct (list_eq_dec ty_eq_dec a b); [| discriminate]
  end; subst; reflexivity.
Qed.

Lemma lbr_ok : forall es, Forall (fun a => forall b, teqr a b = true -> a = b) es ->
  forall fs, lbr teqr es fs = true -> es = fs.
Proof.
  induction 1 as [|e es He F IH]; intros [|g fs] H; cbn [lbr] in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. rewrite (He g H1), (IH fs H2). reflexivity.
Qed.

Lemma teqr_ok : forall a b, teqr a b = true -> a = b.
Proof.
  induction a as [ i | i | c | a1 b1 IHa IHb | es b1 IHes IHb | c a1 b1 IHc IHa IHb | es IHes | n i a1 IHa | a1 IHa | a1 IHa
                 | a1 l r IHa IHl IHr | | h t IHh IHt | l i b1 IHl IHi IHb | lo hi i b1 IHlo IHhi IHi IHb
                 | n s c b1 IHn IHs IHc IHb | a1 b1 IHa IHb | l n c IHl IHn IHc | p es IHes | ] using fge_ind;
    intros [] H; cbn [teqr] in H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : gveqr _ _ = true |- _ => apply gveqr_ok in H; subst
    | H : primeqr _ _ = true |- _ => apply primeqr_ok in H; subst
    | IH : forall b, teqr ?x b = true -> ?x = b, H : teqr ?x ?y = true |- _ => apply IH in H; subst
    | IH : Forall _ ?es, H : lbr teqr ?es ?fs = true |- _ => apply (lbr_ok es IH) in H; subst
    end; reflexivity.
Qed.

(** ** The templates: GirGen's code for the loop of one head whose later
    rounds run [H(k, z) :- H(k, y), E(y, z)] ([cg_rec], [sn_news],
    [round_tup], [cg_rule] of that rule with the delta read first) *)

(** A binary search of [E] (global [e]) for the key at local 1. *)
Definition bst (e : nat) (u : bool) : ge := XLet (XVar 1) (XPrim (PBsearch 2 u) [XGlob e; XVar 0]).

(** The edges of node [y] (local 1), [k] at local 2, the accumulator at 0:
    [(k, z)] in front of it for each edge [(y, z)]. *)
Definition edget (e : nat) : ge :=
  XRange (bst e false) (bst e true) (XVar 0)
    (XLet (XPrim PGet [XGlob e; XVar 0])
      (XIf (XPrim (PBin OEq) [XProj 2 0 (XVar 0); XVar 4])
           (XLet (XProj 2 1 (XVar 0)) (XWith [XVar 3; XVar 0; XVar 5; XVar 6] (XCons (XTup [XVar 3; XVar 1]) (XVar 0))))
           (XVar 2))).

(** The join of the delta (global [d]) with [E]. *)
Definition joint (d e : nat) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob d]) (XVar 0)
    (XLet (XPrim PGet [XGlob d; XVar 0])
      (XLet (XProj 2 0 (XVar 0)) (XLet (XProj 2 1 (XVar 1)) (XWith [XVar 4; XVar 0; XVar 1] (edget e))))).

(** A round's new rows: the join, sorted, without the table's (global [c]);
    the delta is global [S c]. *)
Definition newst (ts : list ty) (c e : nat) : ge :=
  XPrim (PMinusRows ts) [XPrim (PMergeRows ts) [XNil; XPrim (PSortRows ts) [XWith [XNil] (joint (S c) e)]];
                         XPrim PToList [XGlob c]].

Definition roundt (ts : list ty) (c : nat) : ge :=
  XTup [XMatchL (XVar 0) (XConst (GB false)) (XConst (GB true));
        XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; XVar 0]];
        XPrim PArr [XVar 0]].

(** The loop's body: the state's table and delta as globals [c], [S c]. *)
Definition bodyt (ts : list ty) (c e : nat) : ge :=
  XGLet (XProj 3 1 (XVar 0)) (XGLet (XProj 3 2 (XVar 0)) (XLet (newst ts c e) (roundt ts c))).

Definition condt : ge := XProj 3 0 (XVar 0).

(** The rewritten loop: from the state [s], if its flag is set, the
    closure's table, no flag and an empty delta (what the loop stops on). *)
Definition fastt (ts : list ty) (f : Z) (s : ge) (e : nat) : ge :=
  XLet s (XIf (XProj 3 0 (XVar 0))
              (XTup [XConst (GB false);
                     XPrim (PClosure ts) [XProj 3 1 (XVar 0); XProj 3 2 (XVar 0); XGlob e; XConst (GI f)];
                     XPrim PArr [XNil]])
              (XVar 0)).

(** ** The pass on one definition (at global [c]) *)

(** The parameters, read off the body (untrusted: [rrw] checks the whole
    body against the template they give). *)
Definition tcpar (b : ge) : option (list ty * nat) :=
  match b with
  | XGLet _ (XGLet _ (XLet (XPrim (PMinusRows ts) [_; XPrim _ [XGlob c]]) _)) => Some (ts, c)
  | _ => None
  end.

Definition epar (b : ge) : option nat :=
  match b with
  | XGLet _ (XGLet _ (XLet (XPrim _ [XPrim _ [_; XPrim _ [XWith _ (XRange _ _ _ (XLet _ (XLet _ (XLet _
      (XWith _ (XRange _ _ _ (XLet (XPrim _ [XGlob e; _]) _)))))))]]; _]) _)) => Some e
  | _ => None
  end.

Definition rrw (c : nat) (d : ge) : option ge :=
  match d with
  | XWhile (XConst (GI f)) s cd b =>
      match tcpar b, epar b with
      | Some (ts, c'), Some e =>
          (* The available Wasm implementation handles integer pairs.
             Other row schemas keep the original loop. *)
          if tyleq ts [TInt; TInt] then
            if Z.ltb 0 f && Nat.eqb c' c && Nat.ltb e c && teqr cd condt && teqr b (bodyt ts c e)
            then Some (fastt ts f s e) else None
          else None
      | _, _ => None
      end
  | _ => None
  end.

(** ** Tables *)

Lemma len_sem : forall tg t, tab_rows tg = Some t -> in_range (Z.of_nat (length t)) = true ->
  prim_sem PLen [tg] = Some (GI (Z.of_nat (length t))).
Proof. intros tg t H R. destruct tg; cbn in H; try discriminate; injection H as <-; cbn [prim_sem]; rewrite R; reflexivity. Qed.

Lemma get_sem : forall tg t j, tab_rows tg = Some t -> prim_sem PGet [tg; GI (Z.of_nat j)] = nth_error t j.
Proof.
  intros tg t j H. assert (Z.leb 0 (Z.of_nat j) = true) as Z0 by (apply Z.leb_le; lia).
  destruct tg; cbn in H; try discriminate; injection H as <-; cbn [prim_sem]; rewrite Z0, Nat2Z.id; reflexivity.
Qed.

Lemma tolist_sem : forall tg t, tab_rows tg = Some t -> prim_sem PToList [tg] = Some (GL t).
Proof. intros tg t H. destruct tg; cbn in H; try discriminate; injection H as <-; reflexivity. Qed.

Lemma nth_pair : forall l j x, forallb cl_pair l = true -> nth_error l j = Some x -> exists a b, x = GT [a; b].
Proof.
  intros l j x F N. apply nth_error_In in N. rewrite forallb_forall in F. specialize (F x N).
  destruct x as [| | | | [|a [|b [|? ?]]] | | | | | |]; try discriminate. eauto.
Qed.

Lemma nth_dpair : forall l j x, forallb cl_dpair l = true -> nth_error l j = Some x ->
  exists a b u w, x = GT [a; b] /\ dec a = Some u /\ dec b = Some w.
Proof.
  intros l j x F N. apply nth_error_In in N. rewrite forallb_forall in F. specialize (F x N).
  destruct x as [| | | | [|a [|b [|? ?]]] | | | | | |]; try discriminate.
  cbn [cl_dpair] in F. destruct (dec a) as [u|] eqn:Da; [| discriminate]. destruct (dec b) as [w|] eqn:Db; [| discriminate].
  eauto 7.
Qed.

(** ** Ranges that put rows in front of their accumulator *)

Lemma range_go_cons : forall G rho b (F : nat -> list gv) (l h : nat) acc,
  (forall j acc', l <= j < h -> geval G (GI (Z.of_nat j) :: GL acc' :: rho) b = Some (GL (F j ++ acc'))) ->
  forall k, k <= h - l -> range_go G rho b (Z.of_nat h) (GL acc) k = Some (GL (concat (map F (seq (h - k) k)) ++ acc)).
Proof.
  intros G rho b F l h acc Hb. induction k as [|k IH]; intros Hk; [reflexivity |].
  cbn [range_go]. rewrite (IH ltac:(lia)).
  replace (Z.of_nat h - Z.of_nat (S k))%Z with (Z.of_nat (h - S k)) by lia.
  rewrite (Hb (h - S k) _ ltac:(lia)).
  replace (seq (h - S k) (S k)) with ((h - S k) :: seq (h - k) k)
    by (cbn [seq]; f_equal; f_equal; lia).
  cbn [map concat]. rewrite app_assoc. reflexivity.
Qed.

Lemma flat_map_seq : forall {A B} (f : A -> list B) (l : list A) (z : A),
  flat_map f l = concat (map (fun j => f (nth j l z)) (seq 0 (length l))).
Proof.
  intros A B f l z. induction l as [|x l IH]; [reflexivity |].
  cbn [flat_map length]. rewrite IH. cbn [seq map concat nth]. f_equal.
  rewrite <- seq_shift, map_map. reflexivity.
Qed.

(** ** A node's edges, by binary search *)

Lemma value_eqb_refl' : forall v, value_eqb v v = true.
Proof. intros v. unfold value_eqb. destruct (value_eq_dec v v); congruence. Qed.

Lemma ss_nth : forall (R : gv -> gv -> Prop) l, StronglySorted R l ->
  forall i j x y, i < j -> nth_error l i = Some x -> nth_error l j = Some y -> R x y.
Proof.
  intros R l S. induction S as [| a l S IH F]; intros i j x y Hij Hi Hj; [destruct i; discriminate |].
  destruct i as [|i]; destruct j as [|j]; try lia; cbn in Hi, Hj.
  - injection Hi as <-. rewrite Forall_forall in F. apply F. eapply nth_error_In; eauto.
  - apply (IH i j); auto; lia.
Qed.

(** In strictly sorted edges, first columns do not go down. *)
Lemma edges_mono : forall E, cl_edges_ok E = true ->
  forall i j a b a' b' u u', i < j -> nth_error E i = Some (GT [a; b]) -> nth_error E j = Some (GT [a'; b']) ->
  dec a = Some u -> dec a' = Some u' -> value_cmp u u' <> Gt.
Proof.
  intros E H i j a b a' b' u u' Hij Hi Hj Du Du'. unfold cl_edges_ok in H.
  apply andb_true_iff in H as [H S]. apply andb_true_iff in H as [_ D].
  assert (Gd : Forall good_row E).
  { rewrite Forall_forall. intros x Hx. rewrite forallb_forall in D. specialize (D x Hx).
    destruct x as [| | | | [|x1 [|x2 [|? ?]]] | | | | | |]; try discriminate. cbn [cl_dpair] in D.
    destruct (dec x1) as [v1|] eqn:D1; [| discriminate]. destruct (dec x2) as [v2|] eqn:D2; [| discriminate].
    exists [x1; x2], [v1; v2]. split; [reflexivity |]. unfold decs. cbn. rewrite D1, D2. reflexivity. }
  assert (SS : StronglySorted (fun x y => row_cmp x y = Lt) E).
  { eapply gsorted_ok; [exact row_cmp_htrans | exact Gd | exact S]. }
  pose proof (ss_nth _ _ SS i j _ _ Hij Hi Hj) as L. cbv beta in L.
  destruct (nth_dpair E i _ D Hi) as [x1 [x2 [v1 [v2 [Ex [D1 D2]]]]]].
  destruct (nth_dpair E j _ D Hj) as [y1 [y2 [w1 [w2 [Ey [E1 E2]]]]]].
  injection Ex as Ex1 Ex2. injection Ey as Ey1 Ey2. subst x1 x2 y1 y2.
  rewrite Du in D1. injection D1 as D1. subst v1. rewrite Du' in E1. injection E1 as E1. subst w1.
  assert (Dl : decs [a; b] = Some [u; v2]) by (unfold decs; cbn [map all_some]; rewrite Du, D2; reflexivity).
  assert (Dr : decs [a'; b'] = Some [u'; w2]) by (unfold decs; cbn [map all_some]; rewrite Du', E2; reflexivity).
  rewrite (row_cmp_dec [a; b] [a'; b'] [u; v2] [u'; w2] Dl Dr) in L.
  cbn [vals_cmp] in L. destruct (value_cmp u u'); congruence.
Qed.

Lemma pow62_lt : (2 ^ 62 - 1 < 2 ^ Z.of_nat 63)%Z.
Proof. vm_compute. reflexivity. Qed.

(** The searches' results: the number of rows below the key. *)
Lemma bs_pos : forall E y u, cl_edges_ok E = true ->
  exists r, bs_result (gbs bs_fuel (first_below u y) E 0 (length E)) = Some (GI (Z.of_nat r)) /\ r <= length E /\
    forall i x, nth_error E i = Some x -> (i < r <-> first_below u y x = true).
Proof.
  intros E y u H.
  assert (R : in_range (Z.of_nat (length E)) = true) by (unfold cl_edges_ok in H; apply andb_true_iff in H as [H _];
    apply andb_true_iff in H as [H _]; exact H).
  assert (Rl : (Z.of_nat (length E) <= int_max)%Z) by (apply in_range_nat, R).
  unfold int_max in Rl. pose proof pow62_lt as P62.
  destruct (gbs_some (first_below u y) E 63 0 (length E)) as [r [G Hr]]; [lia | rewrite Nat.sub_0_r; lia |].
  rewrite <- bs_fuel_eq in G. exists r.
  assert (Rr : in_range (Z.of_nat r) = true) by (apply in_range_between; unfold int_min, int_max; lia).
  split; [rewrite G; cbn [bs_result]; rewrite Rr; reflexivity |]. split; [lia |].
  assert (P : forall i j xi xj, i < j -> nth_error E i = Some xi -> nth_error E j = Some xj ->
                first_below u y xj = true -> first_below u y xi = true).
  { intros i j xi xj Hij Hi Hj B.
    pose proof H as H1. unfold cl_edges_ok in H1.
    apply andb_true_iff in H1 as [H1 _]. apply andb_true_iff in H1 as [_ D].
    destruct (nth_dpair E i _ D Hi) as [a [b [ua [ub [-> [Da _]]]]]].
    destruct (nth_dpair E j _ D Hj) as [a' [b' [ua' [ub' [-> [Da' _]]]]]].
    pose proof (edges_mono E H i j a b a' b' ua ua' Hij Hi Hj Da Da') as M.
    cbn [first_below] in B |- *. rewrite Da. rewrite Da' in B.
    destruct (dec y) as [w|]; [| discriminate].
    destruct (value_cmp ua' w) eqn:Ew; try discriminate.
    - apply value_cmp_eq in Ew. subst w. destruct (value_cmp ua ua'); congruence.
    - rewrite (value_cmp_le_lt ua ua' w M Ew). reflexivity. }
  assert (H0 : forall i x, nth_error E i = Some x -> i < 0 -> first_below u y x = true) by (intros i x _ L; exfalso; lia).
  assert (H1 : forall i x, nth_error E i = Some x -> length E <= i -> first_below u y x = false)
    by (intros i x Hi L; apply nth_error_Some_length' in Hi; exfalso; lia).
  destruct (gbs_spec bs_fuel (first_below u y) E 0 (length E) r P ltac:(lia) H0 H1 G) as [_ Hs]. exact Hs.
Qed.

(** A row's contribution to [cl_adj]. *)
Definition adj1 (y x : gv) : list gv :=
  match x with
  | GT [a; b] => match dec a, dec y with Some u, Some w => if value_eqb u w then [b] else [] | _, _ => [] end
  | _ => []
  end.

Lemma adj1_below : forall y x, first_below false y x = true -> adj1 y x = [].
Proof.
  intros y x H. destruct x as [| | | | [|a [|b [|? ?]]] | | | | | |]; try reflexivity.
  cbn [first_below adj1] in *. destruct (dec a) as [u|] eqn:Da; [| reflexivity].
  destruct (dec y) as [w|] eqn:Dy; [| reflexivity].
  destruct (value_eqb u w) eqn:E; [| reflexivity]. apply value_eqb_eq in E. subst w.
  rewrite value_cmp_refl in H. discriminate.
Qed.

Lemma adj1_above : forall y x, first_below true y x = false -> adj1 y x = [].
Proof.
  intros y x H. destruct x as [| | | | [|a [|b [|? ?]]] | | | | | |]; try reflexivity.
  cbn [first_below adj1] in *. destruct (dec a) as [u|] eqn:Da; [| reflexivity].
  destruct (dec y) as [w|] eqn:Dy; [| reflexivity].
  destruct (value_eqb u w) eqn:E; [| reflexivity]. apply value_eqb_eq in E. subst w.
  rewrite value_cmp_refl in H. discriminate.
Qed.

Lemma adj1_in : forall y a b, first_below false y (GT [a; b]) = false -> first_below true y (GT [a; b]) = true ->
  adj1 y (GT [a; b]) = [b] /\ prim_sem (PBin OEq) [a; y] = Some (GB true).
Proof.
  intros y a b H1 H2. cbn [first_below adj1 prim_sem] in *.
  destruct (dec a) as [u|] eqn:Da; [| discriminate]. destruct (dec y) as [w|] eqn:Dy; [| discriminate].
  destruct (value_cmp u w) eqn:E; try discriminate. apply value_cmp_eq in E. subst w.
  cbn [eval_binop]. rewrite value_eqb_refl'. split; reflexivity.
Qed.

Lemma cl_adj_seq : forall E y, cl_adj E y = concat (map (fun j => adj1 y (nth j E GU)) (seq 0 (length E))).
Proof. intros E y. unfold cl_adj. rewrite (flat_map_seq _ E GU). reflexivity. Qed.

Lemma nth_some : forall (l : list gv) j x, nth_error l j = Some x -> nth j l GU = x.
Proof.
  induction l as [|y l IH]; intros [|j] x H; cbn in H |- *; try discriminate; [injection H as <-; reflexivity | apply IH, H].
Qed.

(** The rows of the window [lo, hi) are [y]'s edges. *)
Lemma adj_window : forall E y lo hi, lo <= hi <= length E ->
  (forall i x, nth_error E i = Some x -> (i < lo <-> first_below false y x = true)) ->
  (forall i x, nth_error E i = Some x -> (i < hi <-> first_below true y x = true)) ->
  cl_adj E y = concat (map (fun j => adj1 y (nth j E GU)) (seq lo (hi - lo))).
Proof.
  intros E y lo hi Hl HL HH. rewrite cl_adj_seq.
  replace (length E) with (lo + ((hi - lo) + (length E - hi))) by lia.
  rewrite !seq_app, !map_app, !concat_app.
  assert (Z1 : concat (map (fun j => adj1 y (nth j E GU)) (seq 0 lo)) = []).
  { apply concat_nil_Forall. rewrite Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj.
    destruct (nth_error E j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    rewrite (nth_some E j x Ex). apply adj1_below, (HL j x Ex). lia. }
  assert (Z2 : concat (map (fun j => adj1 y (nth j E GU)) (seq (0 + lo + (hi - lo)) (length E - hi))) = []).
  { apply concat_nil_Forall. rewrite Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj.
    destruct (nth_error E j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    rewrite (nth_some E j x Ex). apply adj1_above.
    destruct (first_below true y x) eqn:B; [| reflexivity]. apply (HH j x Ex) in B. lia. }
  rewrite Z1, Z2, app_nil_r. cbn [app Nat.add]. reflexivity.
Qed.

(** ** Evaluation, one construct at a time *)

Lemma if_true : forall G rho c a b, geval G rho c = Some (GB true) -> geval G rho (XIf c a b) = geval G rho a.
Proof. intros G rho c a b H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma if_false : forall G rho c a b, geval G rho c = Some (GB false) -> geval G rho (XIf c a b) = geval G rho b.
Proof. intros G rho c a b H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma glet_some : forall G rho a b v, geval G rho a = Some v -> geval G rho (XGLet a b) = geval (G ++ [v]) rho b.
Proof. intros G rho a b v H. cbn [geval]. rewrite H. reflexivity. Qed.

Lemma prim1_glob : forall G rho p g v, nth_error G g = Some v -> geval G rho (XPrim p [XGlob g]) = prim_sem p [v].
Proof. intros G rho p g v H. rewrite geval_prim. cbn [gevals geval]. rewrite H. reflexivity. Qed.

Lemma prim2_glob_var : forall G rho p g i vg vi, nth_error G g = Some vg -> nth_error rho i = Some vi ->
  geval G rho (XPrim p [XGlob g; XVar i]) = prim_sem p [vg; vi].
Proof. intros G rho p g i vg vi H1 H2. rewrite geval_prim. cbn [gevals geval]. rewrite H1, H2. reflexivity. Qed.

(** ** The join *)

Lemma edget_ok : forall G e ev E acc y k rho, nth_error G e = Some ev -> tab_rows ev = Some E -> cl_edges_ok E = true ->
  geval G (GL acc :: y :: k :: rho) (edget e) = Some (GL (map (fun z => GT [k; z]) (cl_adj E y) ++ acc)).
Proof.
  intros G e ev E acc y k rho He Hr Ok.
  destruct (bs_pos E y false Ok) as [lo [Blo [Llo HL]]].
  destruct (bs_pos E y true Ok) as [hi [Bhi [Lhi HH]]].
  assert (LH : lo <= hi).
  { destruct (Compare_dec.le_lt_dec lo hi) as [L | L]; [exact L |].
    destruct (nth_error E hi) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    assert (B : first_below false y x = true) by (apply (HL hi x Ex); exact L).
    assert (B' : first_below true y x = true).
    { destruct x as [| | | | [|x0 xs] | | | | | |]; cbn [first_below] in B |- *; try discriminate; [reflexivity |].
      destruct (dec x0), (dec y); try discriminate. destruct (value_cmp _ _); congruence. }
    apply (HH hi x Ex) in B'. lia. }
  unfold edget. rewrite (range_some G _ _ _ _ _ (Z.of_nat lo) (Z.of_nat hi) (GL acc)).
  2: { unfold bst. rewrite (let_some G _ _ _ y) by reflexivity.
       rewrite (prim2_glob_var G _ _ e 0 ev y He) by reflexivity. rewrite prim_bsearch, Hr. exact Blo. }
  2: { unfold bst. rewrite (let_some G _ _ _ y) by reflexivity.
       rewrite (prim2_glob_var G _ _ e 0 ev y He) by reflexivity. rewrite prim_bsearch, Hr. exact Bhi. }
  2: reflexivity.
  replace (Z.to_nat (Z.of_nat hi - Z.of_nat lo)) with (hi - lo) by lia.
  set (F := fun j => map (fun z => GT [k; z]) (adj1 y (nth j E GU))).
  rewrite (range_go_cons G _ _ F lo hi acc).
  - replace (hi - (hi - lo)) with lo by lia. f_equal. f_equal.
    rewrite (adj_window E y lo hi ltac:(lia) HL HH). unfold F. rewrite concat_map, map_map. reflexivity.
  - intros j acc' Hj.
    destruct (nth_error E j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    pose proof Ok as Ok'. unfold cl_edges_ok in Ok'. apply andb_true_iff in Ok' as [Ok' _].
    apply andb_true_iff in Ok' as [_ D].
    destruct (nth_dpair E j x D Ex) as [a [b [u [w [-> [Da Db]]]]]].
    assert (B1 : first_below false y (GT [a; b]) = false).
    { destruct (first_below false y (GT [a; b])) eqn:B; [| reflexivity]. apply (HL j _ Ex) in B. lia. }
    assert (B2 : first_below true y (GT [a; b]) = true) by (apply (HH j _ Ex); lia).
    destruct (adj1_in y a b B1 B2) as [A Q].
    rewrite (let_some G _ _ _ (GT [a; b])).
    2: { rewrite (prim2_glob_var G _ PGet e 0 ev (GI (Z.of_nat j)) He) by reflexivity. rewrite (get_sem ev E j Hr). exact Ex. }
    rewrite if_true.
    2: { rewrite (prim2_eval _ _ _ _ _ a y) by reflexivity. exact Q. }
    rewrite (let_some G _ _ _ b) by reflexivity.
    unfold F. rewrite (nth_some E j _ Ex), A. reflexivity.
  - lia.
Qed.

Lemma joint_ok : forall G d e dv ev del E acc,
  nth_error G d = Some dv -> tab_rows dv = Some del -> nth_error G e = Some ev -> tab_rows ev = Some E ->
  cl_edges_ok E = true -> in_range (Z.of_nat (length del)) = true -> forallb cl_pair del = true ->
  geval G [GL acc] (joint d e) = Some (GL (cl_join E del ++ acc)).
Proof.
  intros G d e dv ev del E acc Hd Hdr He Her Ok Rd Pd. unfold joint.
  rewrite (range_some G _ _ _ _ _ 0 (Z.of_nat (length del)) (GL acc)); [| reflexivity | | reflexivity].
  2: { rewrite (prim1_glob G _ _ d dv Hd). exact (len_sem dv del Hdr Rd). }
  replace (Z.to_nat (Z.of_nat (length del) - 0)) with (length del) by lia.
  set (F := fun j => match nth j del GU with GT [k; y] => map (fun z => GT [k; z]) (cl_adj E y) | _ => [] end).
  rewrite (range_go_cons G _ _ F 0 (length del) acc).
  - rewrite Nat.sub_diag. f_equal. f_equal. unfold cl_join. rewrite (flat_map_seq _ del GU). reflexivity.
  - intros j acc' Hj.
    destruct (nth_error del j) as [x|] eqn:Ex; [| apply nth_error_None in Ex; lia].
    destruct (nth_pair del j x Pd Ex) as [k [y ->]].
    rewrite (let_some G _ _ _ (GT [k; y])).
    2: { rewrite (prim2_glob_var G _ PGet d 0 dv (GI (Z.of_nat j)) Hd) by reflexivity. rewrite (get_sem dv del j Hdr). exact Ex. }
    rewrite (let_some G _ _ _ k) by reflexivity. rewrite (let_some G _ _ _ y) by reflexivity.
    rewrite geval_with. cbn [gevals geval nth_error].
    rewrite (edget_ok G e ev E acc' y k _ He Her Ok). unfold F. rewrite (nth_some del j _ Ex). reflexivity.
  - lia.
Qed.

(** ** One round, and the loop *)

Lemma gmerge_nil_r' : forall cmp a, gmerge cmp a [] = a.
Proof. intros cmp [|x a]; reflexivity. Qed.

Lemma bodyt_ok : forall G rho ts c e x tb db tab del ev E,
  length G = c -> e < c -> nth_error G e = Some ev -> tab_rows ev = Some E -> cl_edges_ok E = true ->
  tab_rows tb = Some tab -> tab_rows db = Some del -> in_range (Z.of_nat (length del)) = true -> forallb cl_pair del = true ->
  geval G (GT [x; tb; db] :: rho) (bodyt ts c e) =
    Some (GT [GB (match gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab with [] => false | _ => true end);
              GA (gmerge row_cmp tab (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab));
              GA (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab)]).
Proof.
  intros G rho ts c e x tb db tab del ev E Lc Le He Her Ok Ht Hd Rd Pd. unfold bodyt.
  rewrite (glet_some G _ _ _ tb) by reflexivity. rewrite (glet_some _ _ _ _ db) by reflexivity. rewrite <- app_assoc. cbn [app].
  assert (N1 : nth_error (G ++ [tb; db]) c = Some tb) by (rewrite nth_error_app2, Lc, Nat.sub_diag by lia; reflexivity).
  assert (N2 : nth_error (G ++ [tb; db]) (S c) = Some db)
    by (rewrite nth_error_app2, Lc by lia; replace (S c - c) with 1 by lia; reflexivity).
  assert (Ne : nth_error (G ++ [tb; db]) e = Some ev) by (rewrite nth_error_app1 by lia; exact He).
  assert (Hl : forall r, geval (G ++ [tb; db]) r (XPrim PToList [XGlob c]) = Some (GL tab))
    by (intros r; rewrite (prim1_glob _ _ _ _ _ N1); exact (tolist_sem tb tab Ht)).
  remember (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as news eqn:Hn.
  rewrite (let_some _ _ _ _ (GL news)).
  - unfold roundt.
    assert (A0 : geval (G ++ [tb; db]) (GL news :: GT [x; tb; db] :: rho) (XMatchL (XVar 0) (XConst (GB false)) (XConst (GB true)))
                 = Some (GB (match news with [] => false | _ => true end))) by (destruct news; reflexivity).
    assert (A1 : geval (G ++ [tb; db]) (GL news :: GT [x; tb; db] :: rho)
                   (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; XVar 0]]) = Some (GA (gmerge row_cmp tab news))).
    { rewrite (prim1_eval _ _ _ _ (GL (gmerge row_cmp tab news))); [reflexivity |].
      rewrite (prim2_eval _ _ _ _ _ (GL tab) (GL news)); [reflexivity | apply Hl | reflexivity]. }
    assert (A2 : geval (G ++ [tb; db]) (GL news :: GT [x; tb; db] :: rho) (XPrim PArr [XVar 0]) = Some (GA news))
      by reflexivity.
    rewrite geval_tup. cbn [gevals]. rewrite A0, A1, A2. reflexivity.
  - rewrite Hn. unfold newst.
    rewrite (prim2_eval _ _ _ _ _ (GL (sort_dedup row_cmp (cl_join E del))) (GL tab)); [reflexivity | | apply Hl].
    rewrite (prim2_eval _ _ _ _ _ (GL []) (GL (sort_dedup row_cmp (cl_join E del)))); [reflexivity | reflexivity |].
    rewrite (prim1_eval _ _ _ _ (GL (cl_join E del))); [reflexivity |].
    rewrite geval_with. cbn [gevals geval].
    rewrite (joint_ok _ (S c) e db ev del E [] N2 Hd Ne Her Ok Rd Pd), app_nil_r. reflexivity.
Qed.

Lemma loopt_ok : forall G rho ts c e ev E, length G = c -> e < c -> nth_error G e = Some ev -> tab_rows ev = Some E ->
  cl_edges_ok E = true ->
  forall n tb db tab del tabF, tab_rows tb = Some tab -> tab_rows db = Some del -> cl_go E n tab del = Some tabF ->
  while_go G rho condt (bodyt ts c e) n (GT [GB true; tb; db]) = Some (GT [GB false; GA tabF; GA []]).
Proof.
  intros G rho ts c e ev E Lc Le He Her Ok n. induction n as [|n IH]; intros tb db tab del tabF Ht Hd H; [discriminate |].
  cbn [cl_go] in H. destruct (in_range (Z.of_nat (length del)) && forallb cl_pair del) eqn:C; [| discriminate].
  apply andb_true_iff in C as [Rd Pd].
  cbn [while_go condt geval nth_error length Nat.eqb].
  rewrite (bodyt_ok G rho ts c e (GB true) tb db tab del ev E Lc Le He Her Ok Ht Hd Rd Pd).
  destruct (gminus row_cmp (sort_dedup row_cmp (cl_join E del)) tab) as [|y r] eqn:Nw.
  - destruct n as [|n]; [discriminate |]. injection H as <-.
    cbn [while_go condt geval nth_error length Nat.eqb]. rewrite gmerge_nil_r'. reflexivity.
  - exact (IH (GA (gmerge row_cmp tab (y :: r))) (GA (y :: r)) _ _ tabF eq_refl eq_refl H).
Qed.

(** ** The rewrite refines the loop *)

Lemma rrw_ok : forall c d d', rrw c d = Some d' -> forall G rho v, length G = c -> geval G rho d' = Some v -> geval G rho d = Some v.
Proof.
  intros c d d' R G rho v Lc H. unfold rrw in R.
  destruct d as [ | | | | | | | | | | | | | | | n0 s cd b | | | | ]; try discriminate.
  destruct n0 as [ | | g | | | | | | | | | | | | | | | | | ]; try discriminate.
  destruct g as [ | | f | | | | | | | | ]; try discriminate.
  destruct (tcpar b) as [[ts c']|]; [| discriminate]. destruct (epar b) as [e|]; [| discriminate].
  destruct (tyleq ts [TInt; TInt]); [| discriminate].
  destruct (Z.ltb 0 f && Nat.eqb c' c && Nat.ltb e c && teqr cd condt && teqr b (bodyt ts c e)) eqn:C; [| discriminate].
  injection R as <-.
  repeat rewrite andb_true_iff in C. destruct C as [[[[F0 _] Le] Hc] Hb].
  apply Z.ltb_lt in F0. apply Nat.ltb_lt in Le. apply teqr_ok in Hc, Hb. subst cd b.
  unfold fastt in H.
  destruct (geval G rho s) as [st|] eqn:Es; [| rewrite let_none in H by exact Es; discriminate].
  rewrite (let_some G rho _ _ st Es) in H.
  rewrite geval_while', Es. cbn [geval].
  destruct st as [| | | | l | | | | | |]; try discriminate.
  destruct l as [|a [|tb [|db [|? ?]]]]; try discriminate.
  destruct a as [| [] | | | | | | | | |]; try discriminate.
  - (* the first round added rows *)
    rewrite if_true in H by reflexivity.
    destruct (nth_error G e) as [ev|] eqn:He; [| apply nth_error_None in He; lia].
    assert (Pc : geval G (GT [GB true; tb; db] :: rho)
                   (XPrim (PClosure ts) [XProj 3 1 (XVar 0); XProj 3 2 (XVar 0); XGlob e; XConst (GI f)])
                 = prim_sem (PClosure ts) [tb; db; ev; GI f]).
    { rewrite geval_prim. cbn [gevals geval nth_error length Nat.eqb]. rewrite He. reflexivity. }
    rewrite geval_tup in H. cbn [gevals] in H. rewrite Pc in H.
    destruct (prim_sem (PClosure ts) [tb; db; ev; GI f]) as [w|] eqn:Pw; [| cbn [geval] in H; discriminate].
    cbn [geval prim_sem] in H. injection H as <-.
    cbn [prim_sem] in Pw.
    destruct (tab_rows tb) as [tab|] eqn:Ht; [| discriminate].
    destruct (tab_rows db) as [del|] eqn:Hd; [| discriminate].
    destruct (tab_rows ev) as [E|] eqn:Her; [| discriminate].
    destruct (cl_edges_ok E) eqn:Ok; [| discriminate].
    destruct (cl_go E (Z.to_nat f) tab del) as [tabF|] eqn:Cg; [| discriminate].
    cbn [option_map] in Pw. injection Pw as <-.
    exact (loopt_ok G rho ts c e ev E Lc Le He Her Ok (Z.to_nat f) tb db tab del tabF Ht Hd Cg).
  - (* it did not: the loop stops at once *)
    rewrite if_false in H by reflexivity. cbn [geval nth_error] in H. injection H as <-.
    destruct (Z.to_nat f) as [|k] eqn:Kn; [lia |].
    cbn [while_go condt geval nth_error length Nat.eqb]. reflexivity.
Qed.

Print Assumptions rrw_ok.

(** ** The pass *)

Fixpoint rdefs (c : nat) (ds : list ge) : list ge :=
  match ds with
  | [] => []
  | d :: r => match rrw c d with Some d' => d' | None => d end :: rdefs (S c) r
  end.

Lemma rdefs_ok : forall ds c G G', length G = c -> run_defs G (rdefs c ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros c G G' L H; [exact H |]. cbn [rdefs run_defs] in H |- *.
  destruct (rrw c d) as [d'|] eqn:R.
  - destruct (geval G [] d') as [v|] eqn:E; [| discriminate]. rewrite (rrw_ok c d d' R G [] v L E).
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
  - destruct (geval G [] d) as [v|] eqn:E; [| discriminate].
    apply (IH (S c) (G ++ [v])); [rewrite length_app, L; cbn; lia | exact H].
Qed.

Definition reach_prog (ni : nat) (p : gprog) : gprog := mk_gprog (rdefs ni (gp_defs p)) (gp_main p).

Theorem reach_prog_ok : forall p inputs v, run_prog (reach_prog (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold run_prog, reach_prog in *. cbn [gp_defs gp_main] in *.
  destruct (run_defs inputs (rdefs (length inputs) ds)) as [G|] eqn:E; [| discriminate].
  rewrite (rdefs_ok ds (length inputs) inputs G eq_refl E). exact H.
Qed.

(** After the fusion pass ([GirFuseLines.fuse_lines], what [OL_WASM_FUSE=1]
    compiles): [OL_WASM_FUSE=rc]. *)
Definition fuse_reach (ni : nat) (p : gprog) : gprog := reach_prog ni (fuse_lines true ni p).

Theorem fuse_reach_ok : forall p inputs v, run_prog (fuse_reach (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply (fuse_lines_ok true), reach_prog_ok, H. Qed.

Corollary fuse_reach_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_reach (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_reach _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_reach_ok _ _ _ E). exact H.
Qed.

Print Assumptions reach_prog_ok.
Print Assumptions fuse_reach_ok.
Print Assumptions fuse_reach_step_ok.
