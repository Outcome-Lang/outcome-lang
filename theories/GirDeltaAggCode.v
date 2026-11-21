(** * Aggregate stores for gend: the code (step 4 of the compiled
    incremental maintenance design, docs/archive/research/wasm_backend.md)

    A count or sum aggregate ([GirDeltaAggSem]) is kept as two flat
    tables:
    - [S]: one row [k ++ [n; z]] per group [k] some fact gives a pair: how
      many pairs, and the sum of the values the fold adds ([srep]);
    - [H]: the fold head's table, [h]'s facts' rows ([hrows]).

    [supd] applies one (group, value) pair to [S] (as a list), with a sign;
    [sfold] folds it over a list of pairs. [hbuild] lists [H] from [S]. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted Permutation.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof AggMaint Gir GirFacts GirGen GirProof GirSkip GirDeltaSub GirDelta GirDeltaAggSem.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** What [S] stands for *)

Definition srow (k : list value) (nz : Z * Z) : list value := k ++ [VInt (fst nz); VInt (snd nz)].

Definition srep_v (nk : nat) (F : list value -> Z * Z) (vss : list (list value)) : Prop :=
  StronglySorted rlt vss /\
  forall vs, In vs vss <-> exists k, length k = nk /\ F k <> (0%Z, 0%Z) /\ vs = srow k (F k).

Definition srep (nk : nat) (F : list value -> Z * Z) (gs : list gv) : Prop :=
  exists vss, all_some (map row_args gs) = Some vss /\ srep_v nk F vss.

(** [F] with [(dn, dz)] added at [k0]. *)
Definition fadd (F : list value -> Z * Z) (k0 : list value) (dn dz : Z) : list value -> Z * Z :=
  fun k => if vals_eqb k k0 then ((fst (F k) + dn)%Z, (snd (F k) + dz)%Z) else F k.

(** ** One pair *)

Definition key_cells (nk : nat) (kt : ge) : list ge := map (fun i => XProj nk i kt) (seq 0 nk).
Definition row_key (nk : nat) (row : ge) : ge := XTup (map (fun i => XProj (nk + 2) i row) (seq 0 nk)).

(** The integer a pair adds, from the pair (a [PSortPairs] element
    [(key, value)]): nothing for a count, the value (or its first part)
    for a sum. *)
Definition zc_of (fk : fkind) (pe : ge) : ge :=
  match fk with
  | FSum _ p => if p then XProj 2 0 (XProj 2 1 pe) else XProj 2 1 pe
  | _ => XConst (GI 0)
  end.

(** Locals on entry: the pair, then the rows so far. The group's row
    (found by its key) is replaced by one with [sgn] and [sgn * z] added,
    dropped when both reach 0. *)
Definition supd (nk : nat) (ts : list ty) (fk : fkind) (sgn : Z) : ge :=
  XLet (XProj 2 0 (XVar 0))
  (XLet (XPrim (PBin OMul) [XConst (GI sgn); zc_of fk (XVar 1)])
  (XLet (XFoldR (XVar 3) XNil (XIf (XPrim PRowEq [row_key nk (XVar 0); XVar 3]) (XCons (XVar 0) (XVar 1)) (XVar 1)))
   (XPrim (PMergeRows ts)
     [XPrim (PMinusRows ts) [XVar 4; XVar 0];
      XMatchL (XVar 0)
        (XCons (XTup (key_cells nk (XVar 2) ++ [XConst (GI sgn); XVar 1])) XNil)
        (XLet (XPrim (PBin OAdd) [XProj (nk + 2) nk (XVar 0); XConst (GI sgn)])
         (XLet (XPrim (PBin OAdd) [XProj (nk + 2) (nk + 1) (XVar 1); XVar 4])
           (XIf (XIf (XPrim (PBin OEq) [XVar 1; XConst (GI 0)]) (XPrim (PBin OEq) [XVar 0; XConst (GI 0)]) (XConst (GB false)))
                XNil
                (XCons (XTup (key_cells nk (XVar 6) ++ [XVar 1; XVar 0])) XNil))))]))).

(** ** Its proof *)

Lemma gevals_key_cells : forall G rho nk kt gk, geval G rho kt = Some (GT gk) -> length gk = nk ->
  gevals G rho (key_cells nk kt) = Some gk.
Proof.
  intros G rho nk kt gk Hk Lk. unfold key_cells.
  assert (H : forall j m, j + m = nk -> gevals G rho (map (fun i => XProj nk i kt) (seq j m)) = Some (firstn m (skipn j gk))).
  { intros j m. revert j. induction m as [|m IH]; intros j E; [reflexivity |].
    cbn [seq map gevals]. rewrite geval_proj, Hk, (proj2 (PeanoNat.Nat.eqb_eq _ _) Lk).
    destruct (nth_error gk j) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    rewrite (IH (S j) ltac:(lia)). rewrite (skipn_nth_cons gk j g Eg). reflexivity. }
  rewrite (H 0 nk ltac:(lia)). rewrite skipn_O, <- Lk, firstn_all. reflexivity.
Qed.

Lemma geval_row_key : forall G rho nk row cells, geval G rho row = Some (GT cells) -> length cells = nk + 2 ->
  geval G rho (row_key nk row) = Some (GT (firstn nk cells)).
Proof.
  intros G rho nk row cells Hr Lc. unfold row_key. rewrite geval_tup.
  assert (H : forall j m, j + m <= nk -> gevals G rho (map (fun i => XProj (nk + 2) i row) (seq j m)) = Some (firstn m (skipn j cells))).
  { intros j m. revert j. induction m as [|m IH]; intros j E; [reflexivity |].
    cbn [seq map gevals]. rewrite geval_proj, Hr, (proj2 (PeanoNat.Nat.eqb_eq _ _) Lc).
    destruct (nth_error cells j) as [g|] eqn:Eg; [| apply nth_error_None in Eg; lia].
    rewrite (IH (S j) ltac:(lia)). rewrite (skipn_nth_cons cells j g Eg). reflexivity. }
  rewrite (H 0 nk ltac:(lia)), skipn_O. reflexivity.
Qed.

(** A row of [S]: its key's cells and two integers. *)
Definition srow_g (nk : nat) (g : gv) (k : list value) (n z : Z) : Prop :=
  exists kc, g = GT (kc ++ [GI n; GI z]) /\ length kc = nk /\ decs kc = Some k.

Lemma srow_args : forall nk g k n z, srow_g nk g k n z -> row_args g = Some (srow k (n, z)).
Proof.
  intros nk g k n z [kc [-> [_ Hk]]]. cbn [row_args]. rewrite decs_app, Hk. reflexivity.
Qed.


(** ** Evaluation, one construct at a time *)

Lemma gv_var : forall G rho i, geval G rho (XVar i) = nth_error rho i.
Proof. reflexivity. Qed.
Lemma gv_const : forall G rho c, geval G rho (XConst c) = Some c.
Proof. reflexivity. Qed.
Lemma gv_glob : forall G rho i, geval G rho (XGlob i) = nth_error G i.
Proof. reflexivity. Qed.
Lemma gv_nil : forall G rho, geval G rho XNil = Some (GL []).
Proof. reflexivity. Qed.

Ltac gsimp H := repeat first [rewrite gv_var in H | rewrite gv_const in H | rewrite gv_glob in H | rewrite gv_nil in H]; cbn [nth_error] in H.
Ltac gsimpg := repeat first [rewrite gv_var | rewrite gv_const | rewrite gv_glob | rewrite gv_nil]; cbn [nth_error].
Lemma gv_matchl : forall G rho l n c, geval G rho (XMatchL l n c) =
  match geval G rho l with
  | Some (GL []) => geval G rho n
  | Some (GL (h :: t)) => geval G (h :: GL t :: rho) c
  | _ => None
  end.
Proof. reflexivity. Qed.
Lemma decs_split : forall a b l, decs l = Some (a ++ b) -> exists l1 l2, l = l1 ++ l2 /\ decs l1 = Some a /\ decs l2 = Some b.
Proof.
  induction a as [|x a IH]; intros b l H.
  - exists [], l. split; [reflexivity |]. split; [reflexivity | exact H].
  - destruct l as [|c l]; [discriminate |]. unfold decs in H. cbn [map all_some] in H.
    destruct (dec c) as [x'|] eqn:Ec; [| discriminate]. destruct (all_some (map dec l)) as [w|] eqn:El; [| discriminate].
    injection H as <- Ew. fold (decs l) in El. rewrite Ew in El.
    destruct (IH b l El) as [l1 [l2 [-> [H1 H2]]]]. exists (c :: l1), l2. split; [reflexivity |].
    split; [| exact H2]. unfold decs. cbn [map all_some]. rewrite Ec. fold (decs l1). rewrite H1. reflexivity.
Qed.

Lemma dec_gi : forall g n, dec g = Some (VInt n) -> g = GI n.
Proof. intros g n H. exact (dec_inj g (GI n) (VInt n) H eq_refl). Qed.

Lemma args_srow : forall nk g k n z, length k = nk -> row_args g = Some (srow k (n, z)) -> srow_g nk g k n z.
Proof.
  intros nk g k n z Lk H. destruct g as [| | | | l | | | | | |]; try discriminate. cbn [row_args] in H.
  unfold srow in H. cbn [fst snd] in H.
  destruct (decs_split k [VInt n; VInt z] l H) as [l1 [l2 [-> [H1 H2]]]].
  destruct l2 as [|c1 [|c2 [|c3 r]]]; unfold decs in H2; cbn [map all_some] in H2.
  - discriminate.
  - destruct (dec c1); discriminate.
  - destruct (dec c1) as [v1|] eqn:E1; [| discriminate]. destruct (dec c2) as [v2|] eqn:E2; [| discriminate].
    injection H2 as -> ->. rewrite (dec_gi _ _ E1), (dec_gi _ _ E2). exists l1. split; [reflexivity |].
    split; [| exact H1]. rewrite (decs_length _ _ H1). exact Lk.
  - destruct (dec c1); [| discriminate]. destruct (dec c2); [| discriminate]. destruct (dec c3); [| discriminate].
    destruct (all_some (map dec r)); discriminate.
Qed.

(** ** One pair, on the decoded rows *)

Definition keyb (nk : nat) (k0 : list value) (g : gv) : bool :=
  match row_args g with Some vs => vals_eqb (firstn nk vs) k0 | None => false end.

Lemma srow_keyb : forall nk g k n z k0, srow_g nk g k n z -> keyb nk k0 g = vals_eqb k k0.
Proof.
  intros nk g k n z k0 Hg. unfold keyb. rewrite (srow_args _ _ _ _ _ Hg). unfold srow.
  destruct Hg as [kc [_ [Lc Hk]]]. rewrite (decs_length _ _ Hk) in Lc. rewrite firstn_app, <- Lc, PeanoNat.Nat.sub_diag, firstn_all.
  cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma srep_rows : forall nk F S, srep nk F S ->
  forall g, In g S -> exists k, length k = nk /\ F k <> (0%Z, 0%Z) /\ srow_g nk g k (fst (F k)) (snd (F k)).
Proof.
  intros nk F S [vss [Hd [_ Hm]]] g Hg. destruct (all_some_in row_args S vss g Hd Hg) as [vs [Ev Iv]].
  apply Hm in Iv as [k [Lk [Hn ->]]]. exists k. split; [exact Lk |]. split; [exact Hn |].
  destruct (F k) as [n z] eqn:Ef. cbn [fst snd]. apply args_srow; [exact Lk | exact Ev].
Qed.

Lemma srep_good : forall nk F S, srep nk F S -> Forall good_row S /\ StronglySorted nlt S.
Proof.
  intros nk F S [vss [Hd [Ss _]]]. split; [exact (good_rows S vss Hd) | exact (rows_native_sorted S vss Hd Ss)].
Qed.

Lemma srep_find : forall nk F S k, srep nk F S -> length k = nk -> F k <> (0%Z, 0%Z) ->
  exists g, In g S /\ row_args g = Some (srow k (F k)).
Proof.
  intros nk F S k [vss [Hd [_ Hm]]] Lk Hn. assert (Hin : In (srow k (F k)) vss) by (apply Hm; exists k; auto).
  apply (decoded_in S vss _ Hd) in Hin. exact Hin.
Qed.

Lemma srep_of_rows : forall nk F S', Forall good_row S' -> StronglySorted nlt S' ->
  (forall g, In g S' -> exists k, length k = nk /\ F k <> (0%Z, 0%Z) /\ row_args g = Some (srow k (F k))) ->
  (forall k, length k = nk -> F k <> (0%Z, 0%Z) -> exists g, In g S' /\ row_args g = Some (srow k (F k))) ->
  srep nk F S'.
Proof.
  intros nk F S' G S H1 H2. destruct (decoded_exists S' G) as [vss Hd]. exists vss. split; [exact Hd |].
  split; [exact (rows_decoded_sorted S' vss Hd S) |]. intros vs. rewrite (decoded_in S' vss vs Hd). split.
  - intros [g [Hg Rg]]. destruct (H1 g Hg) as [k [Lk [Hn Rk]]]. rewrite Rg in Rk. injection Rk as ->. exists k. auto.
  - intros [k [Lk [Hn ->]]]. exact (H2 k Lk Hn).
Qed.

Lemma srep_upd : forall nk F S k0 dn dz new, srep nk F S -> length k0 = nk ->
  ((new = [] /\ fadd F k0 dn dz k0 = (0%Z, 0%Z)) \/
   (exists g', new = [g'] /\ row_args g' = Some (srow k0 (fadd F k0 dn dz k0)) /\ fadd F k0 dn dz k0 <> (0%Z, 0%Z))) ->
  srep nk (fadd F k0 dn dz) (gmerge row_cmp (gminus row_cmp S (filter (keyb nk k0) S)) new).
Proof.
  intros nk F S k0 dn dz new Hs Lk0 Hnew.
  destruct (srep_good nk F S Hs) as [GS SS].
  set (old := filter (keyb nk k0) S).
  assert (Gold : Forall good_row old) by (apply Forall_forall; intros g Hg; apply filter_In in Hg as [Hg _]; exact (forall_in _ _ _ GS Hg)).
  assert (Sold : StronglySorted nlt old) by (apply ss_filter, SS).
  assert (Gnew : Forall good_row new).
  { destruct Hnew as [[-> _] | [g' [-> [Hg' _]]]]; [constructor |]. constructor; [| constructor].
    destruct g' as [| | | | l | | | | | |]; try discriminate. exists l, (srow k0 (fadd F k0 dn dz k0)). split; [reflexivity | exact Hg']. }
  assert (Snew : StronglySorted nlt new) by (destruct Hnew as [[-> _] | [g' [-> _]]]; repeat constructor).
  assert (Gm : Forall good_row (gminus row_cmp S old)) by exact (minus_good S old GS).
  assert (Sm : StronglySorted nlt (gminus row_cmp S old)) by exact (sorted_minus S old SS).
  assert (In' : forall g, In g (gmerge row_cmp (gminus row_cmp S old) new) <-> (In g S /\ keyb nk k0 g = false) \/ In g new).
  { intros g. rewrite (in_merge _ _ g Gm Gnew), (in_minus S old g GS Gold SS Sold). unfold old. rewrite filter_In.
    split; (intros [[H1 H2] | H]; [left; split; [exact H1 |] | right; exact H]).
    - destruct (keyb nk k0 g); [exfalso; apply H2; split; [exact H1 | reflexivity] | reflexivity].
    - intros [_ E]. congruence. }
  apply srep_of_rows; [exact (good_merge _ _ Gm Gnew) | exact (sorted_merge _ _ Gm Gnew Sm Snew) | |].
  - intros g Hg. apply In' in Hg as [[Hg Hk] | Hg].
    + destruct (srep_rows nk F S Hs g Hg) as [k [Lk [Hn Rg]]]. rewrite (srow_keyb _ _ _ _ _ k0 Rg) in Hk.
      exists k. split; [exact Lk |]. unfold fadd. rewrite Hk. split; [exact Hn |]. exact (srow_args _ _ _ _ _ Rg).
    + destruct Hnew as [[-> _] | [g' [-> [Rg' Hn]]]]; [destruct Hg |]. destruct Hg as [<- | []].
      exists k0. split; [exact Lk0 |]. split; [exact Hn | exact Rg'].
  - intros k Lk Hn. destruct (vals_eqb k k0) eqn:Ek.
    + apply vals_eqb_iff in Ek. subst k. destruct Hnew as [[_ Hz] | [g' [-> [Rg' _]]]]; [contradiction |].
      exists g'. split; [apply In'; right; left; reflexivity | exact Rg'].
    + unfold fadd in Hn |- *. rewrite Ek in Hn |- *. destruct (srep_find nk F S k Hs Lk Hn) as [g [Hg Rg]].
      exists g. split; [| exact Rg]. apply In'. left. split; [exact Hg |].
      unfold keyb. rewrite Rg. unfold srow. rewrite firstn_app, <- Lk, PeanoNat.Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. exact Ek.
Qed.

(** ** One pair, in the code *)

Lemma zc_ok : forall G E fk sgn x gk g v w, nth_error E 1 = Some x -> x = GT [GT gk; g] -> dec g = Some v ->
  geval G E (XPrim (PBin OMul) [XConst (GI sgn); zc_of fk (XVar 1)]) = Some w ->
  exists z, w = GI (sgn * z) /\ zv_of fk v = z /\ (match fk with FSum _ p => isbad p v = false | _ => True end).
Proof.
  intros G E fk sgn x gk g v w Hx -> Hg Hw. rewrite geval_prim in Hw. cbn [gevals geval] in Hw.
  destruct fk as [i c | i p | p | p].
  - cbn [zc_of geval] in Hw. cbn in Hw. rewrite ?Z.mul_0_r in Hw. cbn in Hw. injection Hw as <-. exists 0%Z. split; [f_equal; lia |]. split; reflexivity.
  - cbn [zc_of] in Hw. destruct p.
    + rewrite !geval_proj in Hw. cbn [geval] in Hw. rewrite Hx in Hw. cbn [length Nat.eqb nth_error] in Hw.
      destruct g as [| | | | [|a [|b [|]]] | | | | | |]; cbn [nth_error length Nat.eqb] in Hw; try discriminate.
      cbn [dec] in Hg.
      destruct (dec a) as [va|] eqn:Ea; [| discriminate]. destruct (dec b) as [vb|] eqn:Eb; [| discriminate].
      injection Hg as <-. cbn [prim_sem dec] in Hw. rewrite Ea in Hw.
      destruct va as [| | z | | | | | |]; cbn [eval_binop] in Hw; try discriminate.
      cbn [enc] in Hw. destruct (in_range (sgn * z)); [| discriminate]. injection Hw as <-.
      exists z. split; [reflexivity |]. cbn [zv_of zval fval]. split; reflexivity.
    + rewrite geval_proj in Hw. cbn [geval] in Hw. rewrite Hx in Hw. cbn [length Nat.eqb nth_error] in Hw.
      cbn [prim_sem dec] in Hw. rewrite Hg in Hw.
      destruct v as [| | z | | | | | |]; cbn [eval_binop] in Hw; try discriminate.
      cbn [enc] in Hw. destruct (in_range (sgn * z)); [| discriminate]. injection Hw as <-.
      exists z. split; [reflexivity |]. cbn [zv_of zval fval]. split; reflexivity.
  - cbn [zc_of geval] in Hw. cbn in Hw. rewrite ?Z.mul_0_r in Hw. cbn in Hw. injection Hw as <-. exists 0%Z. split; [f_equal; lia |]. split; reflexivity.
  - cbn [zc_of geval] in Hw. cbn in Hw. rewrite ?Z.mul_0_r in Hw. cbn in Hw. injection Hw as <-. exists 0%Z. split; [f_equal; lia |]. split; reflexivity.
Qed.

Lemma filter_key_ok : forall G a E nk F S k0 gk, srep nk F S -> decs gk = Some k0 ->
  foldr_go G (a :: GT gk :: E) (XIf (XPrim PRowEq [row_key nk (XVar 0); XVar 3]) (XCons (XVar 0) (XVar 1)) (XVar 1)) (GL []) S =
  Some (GL (filter (keyb nk k0) S)).
Proof.
  intros G a E nk F S k0 gk Hs Hk.
  assert (Hrows : forall g, In g S -> exists k n z, srow_g nk g k n z) by
    (intros g Hg; destruct (srep_rows nk F S Hs g Hg) as [k [_ [_ R]]]; exists k, (fst (F k)), (snd (F k)); exact R).
  clear Hs. induction S as [|g S IH]; [reflexivity |].
  cbn [foldr_go]. rewrite IH by (intros g' Hg'; apply Hrows; right; exact Hg').
  destruct (Hrows g (or_introl eq_refl)) as [k [n [z Rg]]]. pose proof Rg as [kc [-> [Lc Dk]]].
  rewrite geval_if, geval_prim. cbn [gevals].
  rewrite (geval_row_key G (GT (kc ++ [GI n; GI z]) :: GL (filter (keyb nk k0) S) :: a :: GT gk :: E) nk (XVar 0) (kc ++ [GI n; GI z]) eq_refl)
    by (rewrite length_app; cbn; lia).
  gsimpg. cbn [prim_sem].
  rewrite firstn_app, <- Lc, PeanoNat.Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r, Dk, Hk.
  rewrite Lc. cbn [filter]. rewrite (srow_keyb _ _ _ _ _ k0 Rg).
  destruct (vals_eqb k k0); reflexivity.
Qed.

Lemma key_row_ok : forall G E nk gk a b va vb, nth_error E 2 = Some (GT gk) -> length gk = nk ->
  geval G E a = Some va -> geval G E b = Some vb ->
  geval G E (XTup (key_cells nk (XVar 2) ++ [a; b])) = Some (GT (gk ++ [va; vb])).
Proof.
  intros G E nk gk a b va vb HE Lk Ha Hb. rewrite geval_tup, gevals_app.
  rewrite (gevals_key_cells G E nk (XVar 2) gk HE Lk). cbn [gevals]. rewrite Ha, Hb. reflexivity.
Qed.

Lemma key_row_ok6 : forall G E nk gk a b va vb, nth_error E 6 = Some (GT gk) -> length gk = nk ->
  geval G E a = Some va -> geval G E b = Some vb ->
  geval G E (XTup (key_cells nk (XVar 6) ++ [a; b])) = Some (GT (gk ++ [va; vb])).
Proof.
  intros G E nk gk a b va vb HE Lk Ha Hb. rewrite geval_tup, gevals_app.
  rewrite (gevals_key_cells G E nk (XVar 6) gk HE Lk). cbn [gevals]. rewrite Ha, Hb. reflexivity.
Qed.

Lemma bin_int : forall o x y w, prim_sem (PBin o) [GI x; GI y] = Some w ->
  match o with OAdd => w = GI (x + y) | OEq => w = GB (Z.eqb x y) | _ => True end.
Proof.
  intros o x y w H. cbn [prim_sem dec] in H. destruct o; cbn [eval_binop] in H; try exact I.
  - cbn [enc] in H. destruct (in_range (x + y)); [injection H as <-; reflexivity | discriminate].
  - cbn [enc] in H. injection H as <-. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | N].
    + injection E as ->. rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec x y); [subst; contradiction | reflexivity].
Qed.

Theorem supd_ok : forall G rho nk ts fk sgn S F x k0 v res, sgn <> 0%Z ->
  srep nk F S -> pdec nk x = Some (k0, v) ->
  geval G (x :: GL S :: rho) (supd nk ts fk sgn) = Some res ->
  exists S' z, res = GL S' /\ zv_of fk v = z /\ srep nk (fadd F k0 sgn (sgn * z)) S' /\
    (match fk with FSum _ p => isbad p v = false | _ => True end).
Proof.
  intros G rho nk ts fk sgn S F x k0 v res Hsg Hs Hx Hr.
  destruct (pdec_inv nk x (k0, v) Hx) as [gk [g [-> [Lk [Dk Dv]]]]]. cbn [fst snd] in Dk, Dv.
  assert (Lk0 : length k0 = nk) by (rewrite <- (decs_length _ _ Dk); exact Lk).
  unfold supd in Hr. rewrite geval_let, geval_proj in Hr. gsimp Hr; cbn [length Nat.eqb] in Hr.
  rewrite geval_let in Hr.
  destruct (geval G (GT gk :: GT [GT gk; g] :: GL S :: rho) (XPrim (PBin OMul) [XConst (GI sgn); zc_of fk (XVar 1)])) as [w|] eqn:Hw;
    [| discriminate].
  destruct (zc_ok G (GT gk :: GT [GT gk; g] :: GL S :: rho) fk sgn (GT [GT gk; g]) gk g v w eq_refl eq_refl Dv Hw) as [z [-> [Hz Hgood]]].
  rewrite geval_let, geval_foldr in Hr. gsimp Hr.
  rewrite (filter_key_ok G (GI (sgn * z)) (GT [GT gk; g] :: GL S :: rho) nk F S k0 gk Hs Dk) in Hr.
  remember (filter (keyb nk k0) S) as old eqn:Eold.
  assert (Hold : forall r, In r old -> srow_g nk r k0 (fst (F k0)) (snd (F k0)) /\ F k0 <> (0%Z, 0%Z)).
  { intros r Hr0. rewrite Eold in Hr0. apply filter_In in Hr0 as [Hr0 Hkb].
    destruct (srep_rows nk F S Hs r Hr0) as [k [_ [Hn Rr]]]. rewrite (srow_keyb _ _ _ _ _ k0 Rr) in Hkb.
    apply vals_eqb_iff in Hkb. subst k. auto. }
  assert (Fk0 : forall dn dz, fadd F k0 dn dz k0 = ((fst (F k0) + dn)%Z, (snd (F k0) + dz)%Z)).
  { intros dn dz. unfold fadd. rewrite (proj2 (vals_eqb_iff k0 k0) eq_refl). reflexivity. }
  assert (Rnew : forall n' z', row_args (GT (gk ++ [GI n'; GI z'])) = Some (srow k0 (n', z'))).
  { intros n' z'. cbn [row_args]. rewrite decs_app, Dk. reflexivity. }
  rewrite geval_prim in Hr. cbn [gevals] in Hr.
  replace (geval G (GL old :: GI (sgn * z) :: GT gk :: GT [GT gk; g] :: GL S :: rho) (XPrim (PMinusRows ts) [XVar 4; XVar 0]))
    with (Some (GL (gminus row_cmp S old))) in Hr by reflexivity.
  rewrite gv_matchl in Hr. gsimp Hr.
  destruct old as [|r tail].
  - (* no row for the group: a new one *)
    rewrite geval_cons in Hr.
    rewrite (key_row_ok G (GL [] :: GI (sgn * z) :: GT gk :: GT [GT gk; g] :: GL S :: rho) nk gk (XConst (GI sgn)) (XVar 1) (GI sgn) (GI (sgn * z)) eq_refl Lk eq_refl eq_refl) in Hr.
    rewrite gv_nil in Hr. cbn [prim_sem] in Hr. injection Hr as <-.
    exists (gmerge row_cmp (gminus row_cmp S []) [GT (gk ++ [GI sgn; GI (sgn * z)])]), z.
    split; [reflexivity |]. split; [exact Hz |]. split; [| exact Hgood].
    assert (F0 : F k0 = (0%Z, 0%Z)).
    { destruct (F k0) as [n0 z0] eqn:EF. destruct (Z.eq_dec n0 0) as [-> | Nn]; [destruct (Z.eq_dec z0 0) as [-> | Nz]; [reflexivity |] |];
        exfalso; destruct (srep_find nk F S k0 Hs Lk0) as [r [Hr0 Rr]]; try (rewrite EF; congruence);
        assert (Hin : In r (filter (keyb nk k0) S)) by (apply filter_In; split; [exact Hr0 | unfold keyb; rewrite Rr; unfold srow;
          rewrite firstn_app, <- Lk0, PeanoNat.Nat.sub_diag, firstn_all; cbn; rewrite app_nil_r; apply vals_eqb_iff; reflexivity]);
        rewrite <- Eold in Hin; destruct Hin. }
    replace (gminus row_cmp S []) with (gminus row_cmp S (filter (keyb nk k0) S)) by (rewrite <- Eold; reflexivity).
    apply srep_upd; [exact Hs | exact Lk0 |]. right. exists (GT (gk ++ [GI sgn; GI (sgn * z)])).
    split; [reflexivity |]. rewrite Fk0, F0, Rnew. cbn [fst snd]. split; [f_equal; f_equal; f_equal; lia |].
    intros E. injection E as E. lia.
  - (* the group's row, updated *)
    destruct (Hold r (or_introl eq_refl)) as [[kc [Er [Lc Dkc]]] Hn0].
    set (E1 := r :: GL tail :: GL (r :: tail) :: GI (sgn * z) :: GT gk :: GT [GT gk; g] :: GL S :: rho) in Hr.
    assert (Hp1 : geval G E1 (XProj (nk + 2) nk (XVar 0)) = Some (GI (fst (F k0)))).
    { rewrite geval_proj. unfold E1. gsimpg. rewrite Er. rewrite length_app, Lc. cbn [length].
      rewrite (proj2 (PeanoNat.Nat.eqb_eq (nk + 2) (nk + 2)) eq_refl), nth_error_app2 by lia.
      rewrite <- Lc, PeanoNat.Nat.sub_diag. reflexivity. }
    rewrite geval_let, geval_prim in Hr. cbn [gevals] in Hr. rewrite Hp1 in Hr. gsimp Hr.
    destruct (prim_sem (PBin OAdd) [GI (fst (F k0)); GI sgn]) as [n'|] eqn:En; [| discriminate].
    pose proof (bin_int OAdd _ _ _ En) as En'. cbn in En'. subst n'.
    set (E2 := GI (fst (F k0) + sgn) :: E1) in Hr.
    assert (Hp2 : geval G E2 (XProj (nk + 2) (nk + 1) (XVar 1)) = Some (GI (snd (F k0)))).
    { rewrite geval_proj. unfold E2, E1. gsimpg. rewrite Er. rewrite length_app, Lc. cbn [length].
      rewrite (proj2 (PeanoNat.Nat.eqb_eq (nk + 2) (nk + 2)) eq_refl), nth_error_app2 by lia.
      replace (nk + 1 - length kc) with 1 by lia. reflexivity. }
    rewrite geval_let, geval_prim in Hr. cbn [gevals] in Hr. rewrite Hp2 in Hr. unfold E2, E1 in Hr. gsimp Hr.
    destruct (prim_sem (PBin OAdd) [GI (snd (F k0)); GI (sgn * z)]) as [z'|] eqn:Ez; [| discriminate].
    pose proof (bin_int OAdd _ _ _ Ez) as Ez'. cbn in Ez'. subst z'.
    set (E3 := GI (snd (F k0) + sgn * z) :: GI (fst (F k0) + sgn) :: r :: GL tail :: GL (r :: tail) :: GI (sgn * z) :: GT gk :: GT [GT gk; g] :: GL S :: rho) in Hr.
    assert (Tst : geval G E3 (XIf (XPrim (PBin OEq) [XVar 1; XConst (GI 0)]) (XPrim (PBin OEq) [XVar 0; XConst (GI 0)]) (XConst (GB false))) =
                  Some (GB (Z.eqb (fst (F k0) + sgn) 0 && Z.eqb (snd (F k0) + sgn * z) 0))).
    { rewrite geval_if, geval_prim. cbn [gevals]. unfold E3. gsimpg.
      destruct (prim_sem (PBin OEq) [GI (fst (F k0) + sgn); GI 0]) as [b1|] eqn:Eb1;
        [| cbn [prim_sem dec eval_binop enc] in Eb1; discriminate].
      pose proof (bin_int OEq _ _ _ Eb1) as Eb1'. cbn in Eb1'. subst b1.
      destruct (Z.eqb (fst (F k0) + sgn) 0); [| reflexivity].
      rewrite geval_prim. cbn [gevals]. gsimpg.
      destruct (prim_sem (PBin OEq) [GI (snd (F k0) + sgn * z); GI 0]) as [b2|] eqn:Eb2;
        [| cbn [prim_sem dec eval_binop enc] in Eb2; discriminate].
      pose proof (bin_int OEq _ _ _ Eb2) as Eb2'. cbn in Eb2'. subst b2. reflexivity. }
    rewrite geval_if, Tst in Hr.
    destruct (Z.eqb (fst (F k0) + sgn) 0 && Z.eqb (snd (F k0) + sgn * z) 0) eqn:Ez0.
    + rewrite gv_nil in Hr. cbn [prim_sem] in Hr. injection Hr as <-.
      exists (gmerge row_cmp (gminus row_cmp S (r :: tail)) []), z. split; [reflexivity |]. split; [exact Hz |]. split; [| exact Hgood].
      replace (gminus row_cmp S (r :: tail)) with (gminus row_cmp S (filter (keyb nk k0) S)) by (rewrite <- Eold; reflexivity).
      apply srep_upd; [exact Hs | exact Lk0 |]. left. split; [reflexivity |]. rewrite Fk0.
      apply andb_true_iff in Ez0 as [E1' E2']. apply Z.eqb_eq in E1', E2'. rewrite E1', E2'. reflexivity.
    + rewrite geval_cons in Hr.
      rewrite (key_row_ok6 G E3 nk gk (XVar 1) (XVar 0) (GI (fst (F k0) + sgn)) (GI (snd (F k0) + sgn * z)) eq_refl Lk eq_refl eq_refl) in Hr.
      rewrite gv_nil in Hr. cbn [prim_sem] in Hr. injection Hr as <-.
      exists (gmerge row_cmp (gminus row_cmp S (r :: tail)) [GT (gk ++ [GI (fst (F k0) + sgn); GI (snd (F k0) + sgn * z)])]), z.
      split; [reflexivity |]. split; [exact Hz |]. split; [| exact Hgood].
      replace (gminus row_cmp S (r :: tail)) with (gminus row_cmp S (filter (keyb nk k0) S)) by (rewrite <- Eold; reflexivity).
      apply srep_upd; [exact Hs | exact Lk0 |]. right. eexists. split; [reflexivity |].
      rewrite Fk0, Rnew. split; [reflexivity |]. intros E. injection E as E1' E2'.
      rewrite E1', E2' in Ez0. cbn in Ez0. discriminate.
Qed.

(** ** Many pairs *)

Lemma srep_ext : forall nk F F' S, (forall k, F k = F' k) -> srep nk F S -> srep nk F' S.
Proof.
  intros nk F F' S E [vss [Hd [Ss Hm]]]. exists vss. split; [exact Hd |]. split; [exact Ss |].
  intros vs. rewrite Hm. split; intros [k [Lk [Hn ->]]]; exists k; [rewrite <- E | rewrite E]; auto.
Qed.

Lemma vals_eqb_sym : forall a b, vals_eqb a b = vals_eqb b a.
Proof.
  intros a b. destruct (vals_eqb a b) eqn:E1, (vals_eqb b a) eqn:E2; try reflexivity.
  - apply vals_eqb_iff in E1. subst. rewrite (proj2 (vals_eqb_iff b b) eq_refl) in E2. discriminate.
  - apply vals_eqb_iff in E2. subst. rewrite (proj2 (vals_eqb_iff a a) eq_refl) in E1. discriminate.
Qed.

Lemma cnt_cons : forall k k0 v L, cnt k ((k0, v) :: L) = (if vals_eqb k k0 then 1 else 0) + cnt k L.
Proof.
  intros k k0 v L. unfold cnt. cbn [filter]. unfold kin at 1. cbn [fst]. rewrite (vals_eqb_sym k0 k).
  destruct (vals_eqb k k0); reflexivity.
Qed.

Lemma smz_cons : forall zv k k0 v L, smz zv k ((k0, v) :: L) = ((if vals_eqb k k0 then zv v else 0) + smz zv k L)%Z.
Proof.
  intros zv k k0 v L. unfold smz. cbn [filter]. unfold kin at 1. cbn [fst]. rewrite (vals_eqb_sym k0 k).
  destruct (vals_eqb k k0); cbn [map]; unfold sumz; cbn [fold_right snd]; lia.
Qed.

(** The rows after a fold: [F] plus [sgn] times each group's count and sum. *)
Definition fsh (F : list value -> Z * Z) (sgn : Z) (zv : value -> Z) (Ld : list (list value * value)) : list value -> Z * Z :=
  fun k => ((fst (F k) + sgn * Z.of_nat (cnt k Ld))%Z, (snd (F k) + sgn * smz zv k Ld)%Z).

Definition good_fk (fk : fkind) (v : value) : Prop := match fk with FSum _ p => isbad p v = false | _ => True end.

Theorem sfold_ok : forall G rho nk ts fk sgn F Ps Ld S res, sgn <> 0%Z -> srep nk F S ->
  all_some (map (pdec nk) Ps) = Some Ld ->
  foldr_go G rho (supd nk ts fk sgn) (GL S) Ps = Some res ->
  exists S', res = GL S' /\ srep nk (fsh F sgn (zv_of fk) Ld) S' /\ forall kv, In kv Ld -> good_fk fk (snd kv).
Proof.
  intros G rho nk ts fk sgn F Ps. induction Ps as [|x Ps IH]; intros Ld S res Hsg Hs Hd Hr.
  - cbn in Hd. injection Hd as <-. cbn in Hr. injection Hr as <-. exists S. split; [reflexivity |].
    split; [| intros kv []]. apply (srep_ext nk F); [| exact Hs]. intros k. unfold fsh, cnt, smz. cbn. destruct (F k); cbn [fst snd]; f_equal; lia.
  - cbn [map all_some] in Hd. destruct (pdec nk x) as [[k0 v]|] eqn:Hx; [| discriminate].
    destruct (all_some (map (pdec nk) Ps)) as [Ld'|] eqn:Hd'; [| discriminate]. injection Hd as <-.
    cbn [foldr_go] in Hr. destruct (foldr_go G rho (supd nk ts fk sgn) (GL S) Ps) as [acc|] eqn:Ha; [| discriminate].
    destruct (IH Ld' S acc Hsg Hs eq_refl Ha) as [S1 [-> [Hs1 Hg1]]].
    destruct (supd_ok G rho nk ts fk sgn S1 _ x k0 v res Hsg Hs1 Hx Hr) as [S' [z [-> [Hz [Hs' Hg]]]]].
    exists S'. split; [reflexivity |]. split.
    + refine (srep_ext nk _ _ S' _ Hs'). intros k. unfold fadd, fsh. rewrite cnt_cons, smz_cons.
      destruct (vals_eqb k k0); cbn [fst snd]; [rewrite Nat2Z.inj_add, Hz; cbn [Z.of_nat Pos.of_succ_nat]; f_equal; lia | f_equal; lia].
    + intros kv [<- | Hin]; [exact Hg | exact (Hg1 kv Hin)].
Qed.

(** ** The fold head's table *)

Definition hres (fk : fkind) (nk : nat) (row : ge) : ge :=
  match fk with
  | FCount i c => XPrim (PBin OAdd) [XConst (GI i); XPrim (PBin OMul) [XConst (GI c); XProj (nk + 2) nk row]]
  | FSum i _ => XPrim (PBin OAdd) [XConst (GI i); XProj (nk + 2) (nk + 1) row]
  | _ => XBail
  end.

(** From the [S] rows, the list [sl] (an expression of no local): each
    group's key and result, or the zero rule's row when there is no group. *)
Definition hbuild (nk : nat) (fk : fkind) (zrow : option gv) (sl : ge) : ge :=
  XPrim PArr [XMatchL sl
    (match zrow with Some c => XCons (XTup [XConst c]) XNil | None => XNil end)
    (XFoldR sl XNil (XCons (XTup (map (fun i => XProj (nk + 2) i (XVar 0)) (seq 0 nk) ++ [hres fk nk (XVar 0)])) (XVar 1)))].

Lemma vals_cmp_app_len : forall a1 a2 b1 b2, length a1 = length a2 ->
  vals_cmp (a1 ++ b1) (a2 ++ b2) = match vals_cmp a1 a2 with Eq => vals_cmp b1 b2 | c => c end.
Proof.
  induction a1 as [|x a1 IH]; intros [|y a2] b1 b2 L; cbn in L; try discriminate; [reflexivity |].
  injection L as L. cbn [app vals_cmp]. destruct (value_cmp x y); [apply IH, L | reflexivity | reflexivity].
Qed.

Lemma hrow_ok : forall G rho nk fk kc n z w, length kc = nk ->
  geval G (GT (kc ++ [GI n; GI z]) :: rho) (XTup (map (fun i => XProj (nk + 2) i (XVar 0)) (seq 0 nk) ++ [hres fk nk (XVar 0)])) = Some w ->
  sum_kind fk = true -> w = GT (kc ++ [GI (res_of fk n z)]).
Proof.
  intros G rho nk fk kc n z w Lc Hw Hk. rewrite geval_tup, gevals_app in Hw.
  assert (Hc : forall j m, j + m <= nk -> gevals G (GT (kc ++ [GI n; GI z]) :: rho) (map (fun i => XProj (nk + 2) i (XVar 0)) (seq j m)) = Some (firstn m (skipn j kc))).
  { intros j m. revert j. induction m as [|m IHm]; intros j E; [reflexivity |].
    cbn [seq map gevals]. rewrite geval_proj. gsimpg. rewrite length_app, Lc. cbn [length].
    rewrite (proj2 (PeanoNat.Nat.eqb_eq (nk + 2) (nk + 2)) eq_refl).
    rewrite nth_error_app1 by lia. destruct (nth_error kc j) as [c|] eqn:Ec; [| apply nth_error_None in Ec; lia].
    rewrite (IHm (S j) ltac:(lia)), (skipn_nth_cons kc j c Ec). reflexivity. }
  rewrite (Hc 0 nk ltac:(lia)), skipn_O, <- Lc, firstn_all in Hw. cbn [gevals] in Hw.
  destruct fk as [i c | i p | p | p]; try discriminate; cbn [hres] in Hw.
  - rewrite geval_prim in Hw. cbn [gevals] in Hw. gsimp Hw. rewrite geval_prim in Hw. cbn [gevals] in Hw. gsimp Hw.
    rewrite geval_proj in Hw. gsimp Hw. rewrite length_app in Hw. cbn [length] in Hw.
    rewrite (proj2 (PeanoNat.Nat.eqb_eq (length kc + 2) (length kc + 2)) eq_refl), nth_error_app2, PeanoNat.Nat.sub_diag in Hw by lia.
    cbn [nth_error] in Hw. cbn [prim_sem dec eval_binop enc] in Hw.
    destruct (in_range (c * n)); [| discriminate]. cbn [dec eval_binop enc] in Hw. destruct (in_range (i + c * n)); [| discriminate].
    injection Hw as <-. reflexivity.
  - rewrite geval_prim in Hw. cbn [gevals] in Hw. gsimp Hw.
    rewrite geval_proj in Hw. gsimp Hw. rewrite length_app in Hw. cbn [length] in Hw.
    rewrite (proj2 (PeanoNat.Nat.eqb_eq (length kc + 2) (length kc + 2)) eq_refl), nth_error_app2 in Hw by lia.
    replace (length kc + 1 - length kc) with 1 in Hw by lia. cbn [nth_error] in Hw. cbn [prim_sem dec eval_binop enc] in Hw.
    destruct (in_range (i + z)); [| discriminate]. injection Hw as <-. reflexivity.
Qed.

Definition zat (i : nat) (vs : list value) : Z := match nth_error vs i with Some (VInt z) => z | _ => 0%Z end.
Definition hv (nk : nat) (fk : fkind) (vs : list value) : list value :=
  firstn nk vs ++ [VInt (res_of fk (zat nk vs) (zat (S nk) vs))].

Lemma hv_srow : forall nk fk k nz, length k = nk -> hv nk fk (srow k nz) = k ++ [VInt (res_of fk (fst nz) (snd nz))].
Proof.
  intros nk fk k [n z] Lk. unfold hv, srow, zat. cbn [fst snd]. rewrite <- Lk, firstn_app, PeanoNat.Nat.sub_diag, firstn_all.
  cbn [firstn]. rewrite app_nil_r. rewrite !nth_error_app2 by lia. rewrite PeanoNat.Nat.sub_diag.
  replace (S (length k) - length k) with 1 by lia. reflexivity.
Qed.

Lemma hfold_ok : forall G rho nk fk F S, sum_kind fk = true -> srep nk F S ->
  forall res, foldr_go G rho (XCons (XTup (map (fun i => XProj (nk + 2) i (XVar 0)) (seq 0 nk) ++ [hres fk nk (XVar 0)])) (XVar 1)) (GL []) S = Some res ->
  exists hs Svss, res = GL hs /\ all_some (map row_args S) = Some Svss /\ all_some (map row_args hs) = Some (map (hv nk fk) Svss).
Proof.
  intros G rho nk fk F S Hk Hs. pose proof (srep_rows nk F S Hs) as Hrows. clear Hs.
  induction S as [|g S IH]; intros res Hr.
  - cbn in Hr. injection Hr as <-. exists [], []. auto.
  - cbn [foldr_go] in Hr. destruct (foldr_go _ _ _ (GL []) S) as [acc|] eqn:Ha; [| discriminate].
    destruct (IH (fun g' Hg' => Hrows g' (or_intror Hg')) acc eq_refl) as [hs [Svss [-> [HS Hh]]]].
    destruct (Hrows g (or_introl eq_refl)) as [k [Lk [_ Rg]]]. pose proof Rg as [kc [Eg [Lc Dk]]].
    rewrite geval_cons in Hr. gsimp Hr.
    destruct (geval G (g :: GL hs :: rho) _) as [w|] eqn:Hw; [| discriminate].
    rewrite Eg in Hw. pose proof (hrow_ok G (GL hs :: rho) nk fk kc _ _ w Lc Hw Hk) as ->.
    injection Hr as <-. exists (GT (kc ++ [GI (res_of fk (fst (F k)) (snd (F k)))]) :: hs), (srow k (F k) :: Svss).
    split; [reflexivity |]. cbn [map all_some]. rewrite (srow_args _ _ _ _ _ Rg). destruct (F k) as [n z] eqn:EF.
    rewrite HS. split; [reflexivity |]. cbn [row_args]. rewrite decs_app, Dk. cbn [decs map all_some dec].
    rewrite Hh. cbn [map]. rewrite (hv_srow nk fk k (n, z) Lk). reflexivity.
Qed.

Lemma ss_map_rel : forall (R : list value -> list value -> Prop) (f : list value -> list value) l,
  StronglySorted R l -> (forall a b, In a l -> In b l -> R a b -> R (f a) (f b)) -> StronglySorted R (map f l).
Proof.
  intros R f l S H. induction S as [|a l S IH F]; cbn [map]; constructor.
  - apply IH. intros x y Hx Hy. apply H; right; assumption.
  - rewrite Forall_forall in F |- *. intros y Hy. apply in_map_iff in Hy as [b [<- Hb]]. apply H; [left; reflexivity | right; exact Hb | apply F, Hb].
Qed.

Theorem hbuild_ok : forall G rho nk fk zrow sl S F res, sum_kind fk = true -> srep nk F S -> (forall rho', geval G rho' sl = Some (GL S)) ->
  (forall gc, zrow = Some gc -> exists c, dec gc = Some c) ->
  geval G rho (hbuild nk fk zrow sl) = Some res ->
  exists hs vss, res = GA hs /\ all_some (map row_args hs) = Some vss /\ StronglySorted rlt vss /\
    (forall vs, In vs vss <-> (exists k, length k = nk /\ F k <> (0%Z, 0%Z) /\ vs = k ++ [VInt (res_of fk (fst (F k)) (snd (F k)))]) \/
                               (S = [] /\ exists gc c, zrow = Some gc /\ dec gc = Some c /\ vs = [c])).
Proof.
  intros G rho nk fk zrow sl S F res Hk Hs HG Hz Hr. unfold hbuild in Hr. rewrite geval_prim in Hr. cbn [gevals] in Hr.
  rewrite gv_matchl, HG in Hr.
  destruct S as [|g0 S0] eqn:ES.
  - (* no group: the zero rule's row, if any *)
    destruct zrow as [gc|].
    + destruct (Hz gc eq_refl) as [c Hc]. rewrite geval_cons, geval_tup in Hr. cbn [gevals] in Hr. gsimp Hr.
      cbn [prim_sem] in Hr. injection Hr as <-. exists [GT [gc]], [[c]]. split; [reflexivity |].
      split; [cbn; unfold decs; cbn; rewrite Hc; reflexivity |]. split; [repeat constructor |].
      intros vs. split.
      * intros [<- | []]. right. split; [reflexivity |]. exists gc, c. auto.
      * intros [[k [Lk [Hn _]]] | [_ [gc' [c' [E [Hc' ->]]]]]].
        -- exfalso. destruct (srep_find nk F [] k Hs Lk Hn) as [r [[] _]].
        -- injection E as <-. rewrite Hc in Hc'. injection Hc' as <-. left. reflexivity.
    + gsimp Hr. cbn [prim_sem] in Hr. injection Hr as <-. exists [], []. split; [reflexivity |]. split; [reflexivity |].
      split; [constructor |]. intros vs. split; [intros [] |].
      intros [[k [Lk [Hn _]]] | [_ [gc' [c' [E _]]]]]; [| discriminate].
      exfalso. destruct (srep_find nk F [] k Hs Lk Hn) as [r [[] _]].
  - rewrite <- ES in Hs, HG |- *. rewrite geval_foldr, HG, gv_nil in Hr.
    destruct (foldr_go G _ _ (GL []) S) as [fr|] eqn:Hf; [| discriminate].
    destruct (hfold_ok G _ nk fk F S Hk Hs fr Hf) as [hs [Svss [-> [HS Hh]]]].
    cbn [prim_sem] in Hr. injection Hr as <-. exists hs, (map (hv nk fk) Svss). split; [reflexivity |]. split; [exact Hh |].
    destruct Hs as [Svss' [HS' [Ss Hm]]]. rewrite HS in HS'. injection HS' as <-.
    split.
    + apply ss_map_rel; [exact Ss |]. intros a b Ha Hb Hab.
      apply Hm in Ha as [ka [La [_ ->]]]. apply Hm in Hb as [kb [Lb [_ ->]]].
      rewrite (hv_srow nk fk ka _ La), (hv_srow nk fk kb _ Lb). unfold rlt in *. unfold srow in Hab.
      rewrite vals_cmp_app_len in Hab |- * by (rewrite La, Lb; reflexivity).
      destruct (vals_cmp ka kb) eqn:Ek; try exact Hab. apply vals_cmp_eq in Ek. subst kb.
      cbn [vals_cmp value_cmp] in Hab. rewrite !Z.compare_refl in Hab. discriminate.
    + intros vs. rewrite in_map_iff. split.
      * intros [u [<- Hu]]. left. apply Hm in Hu as [k [Lk [Hn ->]]]. exists k. split; [exact Lk |]. split; [exact Hn |].
        apply hv_srow, Lk.
      * intros [[k [Lk [Hn ->]]] | [E _]]; [| subst S; discriminate].
        exists (srow k (F k)). split; [apply hv_srow, Lk |]. apply Hm. exists k. auto.
Qed.

(** ** The pairs a database gives *)

(** The collect rule's code up to its sorted (key, value) pairs, as
    [GirGen.cg_rule] writes it, on the tables of the context [C]. *)
Definition pairs_code (C : cctx) (r : rule) (e : expr) (kts : list ty) (vt : ty) : option ge :=
  let (p, cx) := gbody sel0 [] (body r) in
  match cg_plan C 0 p (fun ns =>
        do ks <- all_some (map (cg_ce ns S) (map (cexp cx) (head_args r)));
        do v <- cg_ce ns S (cexp cx e);
        Some (XCons (XTup [XTup ks; v]) (XVar 0))) with
  | Some pc => Some (XPrim (PSortPairs kts vt) [XWith [XNil] pc])
  | None => None
  end.

Lemma pairs_set : forall h ps ps', (forall f, In f (apply_agg_ps h ps) <-> In f (apply_agg_ps h ps')) ->
  forall kv, In kv ps -> In kv ps'.
Proof.
  intros h ps ps' H [k v] Hin.
  assert (Hf : In (h, k ++ [list_to_value (group ps k)]) (apply_agg_ps h ps)).
  { apply in_apply_agg_ps. exists k. split; [apply in_map_iff; exists (k, v); auto | reflexivity]. }
  apply H, in_apply_agg_ps in Hf as [k' [Hk' Ef]]. injection Ef as Ef. apply app_inj_tail in Ef as [<- El].
  apply list_to_value_inj in El. apply in_group. rewrite <- El. apply in_group, Hin.
Qed.

Theorem pairs_ok : forall C r e kts vt code G rho d res, ragg r = Some e -> pairs_code C r e kts vt = Some code ->
  tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
  geval G rho code = Some res ->
  exists Ps Ld, res = GL Ps /\ all_some (map (pdec (length (head_args r))) Ps) = Some Ld /\
    StronglySorted plt Ld /\ (forall kv, In kv Ld <-> In kv (agg_pairs d r e)).
Proof.
  intros C r e kts vt code G rho d res Hag Hc Ht Ha Sd Hg. unfold pairs_code in Hc.
  destruct (gbody sel0 [] (body r)) as [p cx] eqn:Hb.
  set (nk := length (head_args r)).
  set (cks := map (cexp cx) (head_args r)). set (ce := cexp cx e).
  destruct (cg_plan C 0 p _) as [pc|] eqn:Hpc; [| discriminate]. injection Hc as <-.
  assert (HHD : forall sv svn acc' res' hc, Forall2 decR svn sv ->
            (fun ns => do ks <- all_some (map (cg_ce ns S) cks); do v <- cg_ce ns S ce;
                       Some (XCons (XTup [XTup ks; v]) (XVar 0))) (length sv) = Some hc ->
            geval G (GL acc' :: svn) hc = Some res' ->
            exists out, res' = GL (out ++ acc') /\
              (exists g k v, out = [g] /\ pdec nk g = Some (k, v) /\ ceval_list sv cks = Some k /\ ceval sv ce = Some v)).
  { intros sv svn acc' res' hc F Hhc Hg'.
    cbv beta in Hhc. destruct (all_some (map (cg_ce (length sv) S) cks)) as [ks|] eqn:Eks; [| cbn in Hhc; discriminate].
    cbn [obind] in Hhc. destruct (cg_ce (length sv) S ce) as [vx|] eqn:Ev; [| cbn in Hhc; discriminate].
    cbn [obind] in Hhc. injection Hhc as <-.
    rewrite geval_cons, geval_tup in Hg'. cbn [gevals] in Hg'. rewrite geval_tup in Hg'.
    destruct (gevals G (GL acc' :: svn) ks) as [gks|] eqn:Gks; [| cbn in Hg'; discriminate].
    destruct (geval G (GL acc' :: svn) vx) as [gv'|] eqn:Gv; [| cbn in Hg'; discriminate].
    cbn in Hg'. injection Hg' as <-.
    destruct (cg_exprs_ok cks (length sv) S ks G _ sv gks Eks (envr_slots svn sv acc' F) Gks) as [k [Dk Ck]].
    destruct (cg_ce_ok ce (length sv) S vx G _ sv gv' Ev (envr_slots svn sv acc' F) Gv) as [v [Dv Cv]].
    exists [GT [GT gks; gv']]. split; [reflexivity |]. exists (GT [GT gks; gv']), k, v. split; [reflexivity |].
    split; [| split; assumption].
    cbn. assert (Lk : length gks = nk).
    { rewrite (decs_length _ _ Dk), (ceval_list_length _ _ _ Ck). unfold cks, nk. apply length_map. }
    rewrite (proj2 (PeanoNat.Nat.eqb_eq _ _) Lk), Dk, Dv. reflexivity. }
  rewrite geval_prim in Hg. cbn [gevals] in Hg. rewrite geval_with in Hg. cbn [gevals] in Hg. rewrite gv_nil in Hg.
  destruct (geval G [GL []] pc) as [[| | | | | | | P | | |]|] eqn:Hp; try discriminate.
  cbn [prim_sem] in Hg. injection Hg as <-.
  destruct (cg_plan_ok p C 0 _ pc Hpc G d _ Ht Ha Sd HHD [] [] [] _ eq_refl (Forall2_nil _) Hp) as [outs [HP Fo]].
  rewrite app_nil_r in HP. injection HP as HP.
  destruct (pairs_rows nk cks ce _ outs Fo) as [Good Hpd]. rewrite <- HP in Good, Hpd.
  set (ps := flat_map (fun sv => match ceval_list sv cks, ceval sv ce with Some k, Some v => [(k, v)] | _, _ => [] end)
                      (gexec (tsrc d) p [])) in *.
  destruct (sort_pairs_ok nk P Good) as [SS SI].
  assert (GoodS : Forall (good_pair nk) (sort_dedup pair_cmp P)) by (rewrite Forall_forall in *; intros y Hy; apply Good, SI, Hy).
  assert (HLd : exists Ld, all_some (map (pdec nk) (sort_dedup pair_cmp P)) = Some Ld).
  { clear -GoodS. induction GoodS as [| x l Hx F [Ld IH]]; [exists []; reflexivity |].
    unfold good_pair in Hx. destruct (pdec nk x) as [kv|] eqn:Ex; [| congruence].
    exists (kv :: Ld). cbn. rewrite Ex, IH. reflexivity. }
  destruct HLd as [Ld HLd].
  exists (sort_dedup pair_cmp P), Ld. split; [reflexivity |]. split; [exact HLd |].
  split.
  { apply (ss_map _ plt (pdec nk) _ Ld SS HLd). intros a b [ka va] [kb vb] _ _ Hab Pa Pb.
    rewrite (pair_cmp_dec nk a b ka va kb vb Pa Pb) in Hab. unfold plt. cbn.
    apply lex_cases in Hab. destruct Hab as [H1 | [H1 H2]]; rewrite H1; auto. }
  assert (ILd : forall x, In x Ld <-> In x ps).
  { intros x. rewrite (all_some_in_iff _ _ _ x HLd), (all_some_in_iff _ _ _ x Hpd). split.
    - intros [y [Hy Py]]. exists y. split; [apply SI, Hy | exact Py].
    - intros [y [Hy Py]]. exists y. split; [apply SI, Hy | exact Py]. }
  assert (Hout : forall f, In f (apply_agg_ps (head r) ps) <-> In f (apply_agg_ps (head r) (agg_pairs d r e))).
  { intros f. pose proof (gplan_out_iff sel0 (tsrc d) d r f (tsrc_ok d) sel0_incl) as G0.
    unfold gcompile in G0. rewrite Hb in G0. unfold gplan_out in G0. cbn [gr_plan gr_args gr_agg gr_head] in G0.
    rewrite Hag in G0. cbn [option_map] in G0. fold cks ce in G0. fold ps in G0. rewrite G0.
    rewrite rule_out_iff. unfold apply_rule. rewrite Hag. reflexivity. }
  intros kv. rewrite ILd. split; [apply (pairs_set (head r)); exact Hout |].
  apply (pairs_set (head r)). intros f. symmetry. apply Hout.
Qed.
