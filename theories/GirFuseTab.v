(** * Fusion, rewrite 7 over the table itself ([PGroupFoldT])

    After [GirFuseFold.fuse_fold], report's [spent] is
    [PArr (PGroupFold ts t cadd z [with([nil]; pc)])], where the pair code
    [pc] scans the requests and, for each request passing the guards
    [cs] (method and path), scans the order table [g13] putting one pair
    [((c), (o, a))] per order in front of the accumulator:

      [pc = outp g14 cs (innp g13 kc v1 v2)]

    The rewrite here ([tsub], at a definition's [PArr] argument: [trw],
    [tab_prog], [fuse_tab]) replaces that [PGroupFold] by

      [if (PLen g14 = 1 && the guards hold of request row 0)
       then PGroupFoldT cadd z 3 kc v1 v2 [g13]      (no pairs built)
       else the original]

    Correctness ([tsub_ok], a refinement): when the request table has one
    row and it passes the guards, [pc] runs the inner scan once from
    [nil] ([gtree_ok]), and the inner scan returns the pairs [tpair] of the
    table's rows in table order ([innp_ok], by [GirFuseResp.range_concat]):
    exactly the list [PGroupFoldT] groups, by its definition (Gir.v). With
    several requests (several copies of the pairs) or none, the original
    runs. The Wasm instance of [PGroupFoldT] is the bench library's
    ([WasmTabFold], not proved). *)

From Stdlib Require Import ZArith String List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirFuse GirFuseGroup GirFuseView GirFuseResp GirFuseRespProg GirFuseFold.
Import ListNotations.

(** ** The templates *)

(** One pair per row of table [g] (rows of 3 fields), in front of the accumulator. *)
Definition innp (g kc v1 v2 : nat) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob g]) (XVar 0)
    (XLet (XPrim PGet [XGlob g; XVar 0])
      (XLet (XProj 3 0 (XVar 0)) (XLet (XProj 3 1 (XVar 1)) (XLet (XProj 3 2 (XVar 2))
        (XWith [XVar 5; XVar 0; XVar 1; XVar 2]
          (XCons (XTup [XTup [XVar (3 - kc)]; XTup [XVar (3 - v1); XVar (3 - v2)]]) (XVar 0))))))).

(** The guards [cs] around [x] (locals: the request row, its index, the accumulator). *)
Definition gtree (cs : list ge) (x : ge) : ge := fold_right (fun c e => XIf c e (XVar 2)) x cs.

(** A scan of the request table [g]: [inner] from the accumulator for each row passing [cs]. *)
Definition outp (g : nat) (cs : list ge) (inner : ge) : ge :=
  XRange (XConst (GI 0)) (XPrim PLen [XGlob g]) (XVar 0)
    (XLet (XPrim PGet [XGlob g; XVar 0]) (gtree cs (XWith [XVar 2] inner))).

(** The guards as a test. *)
Definition gtest (cs : list ge) : ge := fold_right (fun c e => XIf c e (XConst (GB false))) (XConst (GB true)) cs.

(** One request, and it passes the guards (evaluated where [pc]'s one round evaluates them). *)
Definition gcond (g : nat) (cs : list ge) : ge :=
  XIf (XPrim (PBin OEq) [XPrim PLen [XGlob g]; XConst (GI 1)])
      (XWith [XConst (GI 0); XNil; XNil] (XLet (XPrim PGet [XGlob g; XVar 0]) (gtest cs)))
      (XConst (GB false)).

Definition tgf (c : ctree) (z : value) (ts : list ty) (t : ty) (g14 g13 kc v1 v2 : nat) (cs : list ge) : ge :=
  XIf (gcond g14 cs) (XPrim (PGroupFoldT c z 3 kc v1 v2) [XGlob g13])
      (XPrim (PGroupFold ts t c z) [XWith [XNil] (outp g14 cs (innp g13 kc v1 v2))]).

(** ** The pairs of a table *)

Lemma all_some_nth : forall (f : gv -> option gv) l P, all_some (map f l) = Some P ->
  length P = length l /\ forall j x, nth_error l j = Some x -> exists y, f x = Some y /\ nth_error P j = Some y.
Proof.
  intros f l. induction l as [|x l IH]; intros P H; cbn [map all_some] in H.
  - injection H as <-. split; [reflexivity |]. intros [|j] y E; discriminate.
  - destruct (f x) as [y|] eqn:Fx; [| discriminate].
    destruct (all_some (map f l)) as [P'|] eqn:E; [| discriminate]. injection H as <-.
    destruct (IH P' eq_refl) as [L N]. split; [cbn [length]; rewrite L; reflexivity |].
    intros [|j] w Ew; cbn [nth_error] in Ew |- *.
    + injection Ew as <-. exists y. split; [exact Fx | reflexivity].
    + exact (N j w Ew).
Qed.

Lemma tab_len : forall tg rows, tab_rows tg = Some rows -> in_range (Z.of_nat (length rows)) = true ->
  prim_sem PLen [tg] = Some (GI (Z.of_nat (length rows))).
Proof.
  intros tg rows T R. destruct tg; cbn [tab_rows] in T; try discriminate; injection T as <-; cbn [prim_sem];
    rewrite R; reflexivity.
Qed.

Lemma tab_get : forall tg rows j, tab_rows tg = Some rows -> prim_sem PGet [tg; GI (Z.of_nat j)] = nth_error rows j.
Proof.
  intros tg rows j T. destruct tg; cbn [tab_rows] in T; try discriminate; injection T as <-; cbn [prim_sem];
    (replace (Z.leb 0 (Z.of_nat j)) with true by (symmetry; apply Z.leb_le; lia)); rewrite Nat2Z.id; reflexivity.
Qed.

Lemma concat_single : forall (P : list gv), concat (map (fun p => [p]) P) = P.
Proof. induction P as [|p P IH]; [reflexivity | cbn [map concat app]; rewrite IH; reflexivity]. Qed.

Lemma nth3 : forall (x a0 a1 a2 : gv) j, j < 3 -> nth_error [x; a2; a1; a0] (3 - j) = nth_error [a0; a1; a2] j.
Proof. intros x a0 a1 a2 [|[|[|j]]] H; try reflexivity. lia. Qed.

(** One round of the inner scan: the row's pair in front. *)
Lemma innp_round : forall G g tg rows kc v1 v2 j r p l rho, kc < 3 -> v1 < 3 -> v2 < 3 ->
  nth_error G g = Some tg -> tab_rows tg = Some rows -> nth_error rows j = Some r -> tpair 3 kc v1 v2 r = Some p ->
  geval G (GI (Z.of_nat j) :: GL l :: rho)
    (XLet (XPrim PGet [XGlob g; XVar 0])
      (XLet (XProj 3 0 (XVar 0)) (XLet (XProj 3 1 (XVar 1)) (XLet (XProj 3 2 (XVar 2))
        (XWith [XVar 5; XVar 0; XVar 1; XVar 2]
          (XCons (XTup [XTup [XVar (3 - kc)]; XTup [XVar (3 - v1); XVar (3 - v2)]]) (XVar 0)))))))
  = Some (GL (p :: l)).
Proof.
  intros G g tg rows kc v1 v2 j r p l rho Lk L1 L2 Eg T Er Tp.
  rewrite (let_some G _ _ _ r).
  2:{ rewrite geval_prim. cbn [gevals geval nth_error]. rewrite Eg. rewrite (tab_get tg rows j T). exact Er. }
  unfold tpair in Tp. destruct r as [| | | | xs | | | | | | ]; try discriminate.
  destruct (Nat.eqb (length xs) 3) eqn:L3; [| discriminate]. apply Nat.eqb_eq in L3.
  destruct xs as [|a0 [|a1 [|a2 [|a3 xs]]]]; cbn [length] in L3; try lia.
  destruct (nth_error [a0; a1; a2] kc) as [k|] eqn:Ek; [| discriminate].
  destruct (nth_error [a0; a1; a2] v1) as [x|] eqn:Ex; [| discriminate].
  destruct (nth_error [a0; a1; a2] v2) as [y|] eqn:Ey; [| discriminate].
  injection Tp as <-.
  rewrite (let_some G _ _ _ a0) by reflexivity.
  rewrite (let_some G _ _ _ a1) by reflexivity.
  rewrite (let_some G _ _ _ a2) by reflexivity.
  rewrite geval_with. cbn [gevals geval nth_error].
  rewrite (nth3 _ a0 a1 a2 kc Lk), (nth3 _ a0 a1 a2 v1 L1), (nth3 _ a0 a1 a2 v2 L2), Ek, Ex, Ey.
  reflexivity.
Qed.

Theorem innp_ok : forall G g tg rows P kc v1 v2 l rho, kc < 3 -> v1 < 3 -> v2 < 3 ->
  nth_error G g = Some tg -> tab_rows tg = Some rows -> in_range (Z.of_nat (length rows)) = true ->
  tpairs 3 kc v1 v2 rows = Some P ->
  geval G (GL l :: rho) (innp g kc v1 v2) = Some (GL (P ++ l)).
Proof.
  intros G g tg rows P kc v1 v2 l rho Lk L1 L2 Eg T R Tp.
  destruct (all_some_nth _ rows P Tp) as [LP NP].
  unfold innp. rewrite geval_range, geval_const, geval_var. cbn [nth_error].
  rewrite geval_prim. cbn [gevals geval]. rewrite Eg, (tab_len tg rows T R).
  rewrite <- (concat_single P).
  apply (range_concat G (GL l :: rho) _ 0 (Z.of_nat (length rows)) (map (fun p => [p]) P)).
  - rewrite length_map, LP. lia.
  - intros j l' Hj. rewrite length_map in Hj.
    destruct (nth_error rows j) as [r|] eqn:Er; [| apply nth_error_None in Er; lia].
    destruct (NP j r Er) as [p [Tr Ep]].
    replace (nth j (map (fun p0 => [p0]) P) []) with [p].
    2:{ symmetry. apply nth_error_nth. rewrite nth_error_map, Ep. reflexivity. }
    replace (0 + Z.of_nat j)%Z with (Z.of_nat j) by lia.
    exact (innp_round G g tg rows kc v1 v2 j r p l' (GL l :: rho) Lk L1 L2 Eg T Er Tr).
Qed.

(** ** The guards *)

Lemma gtree_ok : forall G rho cs x, geval G rho (gtest cs) = Some (GB true) -> geval G rho (gtree cs x) = geval G rho x.
Proof.
  intros G rho cs x. induction cs as [|c cs IH]; intros H; [reflexivity |].
  cbn [gtest gtree fold_right] in H |- *. fold (gtest cs) in H. fold (gtree cs x).
  rewrite geval_if in H |- *.
  destruct (geval G rho c) as [[| [] | | | | | | | | |]|]; try discriminate.
  exact (IH H).
Qed.

(** ** The rewrite *)

Theorem tgf_ok : forall G rho c z ts t g14 g13 kc v1 v2 cs v, kc < 3 -> v1 < 3 -> v2 < 3 ->
  geval G rho (tgf c z ts t g14 g13 kc v1 v2 cs) = Some v ->
  geval G rho (XPrim (PGroupFold ts t c z) [XWith [XNil] (outp g14 cs (innp g13 kc v1 v2))]) = Some v.
Proof.
  intros G rho c z ts t g14 g13 kc v1 v2 cs v Lk L1 L2 H. unfold tgf in H. rewrite geval_if in H.
  destruct (geval G rho (gcond g14 cs)) as [[| [] | | | | | | | | |]|] eqn:C; try discriminate; [| exact H].
  unfold gcond in C. rewrite geval_if in C.
  destruct (geval G rho (XPrim (PBin OEq) [XPrim PLen [XGlob g14]; XConst (GI 1)])) as [[| [] | | | | | | | | |]|] eqn:C1;
    try discriminate.
  (* one request *)
  assert (L14 : forall rho', geval G rho' (XPrim PLen [XGlob g14]) = Some (GI 1)).
  { intros rho'. rewrite geval_prim in C1. cbn [gevals] in C1. rewrite geval_prim in C1. cbn [gevals geval] in C1.
    rewrite geval_prim. cbn [gevals geval].
    destruct (nth_error G g14) as [tg|]; [| discriminate].
    destruct (prim_sem PLen [tg]) as [x|] eqn:Ex; [| discriminate].
    apply eq_z in C1. subst x. reflexivity. }
  (* it passes the guards *)
  rewrite geval_with in C. change (gevals G rho [XConst (GI 0); XNil; XNil]) with (Some [GI 0; GL []; GL []]) in C.
  cbv beta iota in C. rewrite GirFuseGroup.geval_let in C.
  destruct (geval G [GI 0; GL []; GL []] (XPrim PGet [XGlob g14; XVar 0])) as [r|] eqn:ER; [| discriminate].
  (* the table's pairs *)
  rewrite geval_prim in H. cbn [gevals geval] in H.
  destruct (nth_error G g13) as [tg|] eqn:Eg; [| discriminate]. cbn [prim_sem] in H.
  destruct (tab_rows tg) as [rows|] eqn:T; [| discriminate].
  destruct (in_range (Z.of_nat (length rows))) eqn:R; [| discriminate].
  destruct (tpairs 3 kc v1 v2 rows) as [P|] eqn:Tp; [| discriminate].
  (* the original's pairs are those *)
  rewrite (prim1_eval G rho (PGroupFold ts t c z) _ (GL P)); [exact H |].
  rewrite geval_with. change (gevals G rho [XNil]) with (Some [GL []]). cbv beta iota.
  unfold outp. rewrite geval_range, geval_const, geval_var, (L14 [GL []]). cbn [nth_error].
  change (Z.to_nat (1 - 0)) with 1%nat. cbn [range_go]. change (1 - Z.of_nat 1)%Z with 0%Z.
  rewrite (let_some _ _ _ _ r ER). rewrite (gtree_ok _ _ cs _ C).
  rewrite geval_with. cbn [gevals geval nth_error].
  pose proof (innp_ok G g13 tg rows P kc v1 v2 [] [] Lk L1 L2 Eg T R Tp) as HI. rewrite app_nil_r in HI.
  exact HI.
Qed.

Print Assumptions tgf_ok.

(** The parameters of the pair code (untrusted: [teq2] checks the template). *)
Fixpoint gcs (e : ge) : option (list ge * ge) :=
  match e with
  | XIf c x (XVar 2) => match gcs x with Some (cs, y) => Some (c :: cs, y) | None => None end
  | XWith [XVar 2] y => Some ([], y)
  | _ => None
  end.

Definition tpar (pc : ge) : option (nat * nat * nat * nat * nat * list ge) :=
  match pc with
  | XRange _ (XPrim PLen [XGlob g14]) _ (XLet _ body) =>
      match gcs body with
      | Some (cs, XRange _ (XPrim PLen [XGlob g13]) _ (XLet _ (XLet _ (XLet _ (XLet _ (XWith _
          (XCons (XTup [XTup [XVar a]; XTup [XVar b; XVar d]]) _))))))) =>
          Some (g14, g13, 3 - a, 3 - b, 3 - d, cs)
      | _ => None
      end
  | _ => None
  end.

(** Where the bench library has [PGroupFoldT]'s instance (untrusted,
    [WasmTabFold]): the value fields are the other two, in order. *)
Definition tchoose (kc v1 v2 : nat) : bool :=
  match kc, v1, v2 with 0, 1, 2 | 1, 0, 2 | 2, 0, 1 => true | _, _, _ => false end.

Definition tsub (a : ge) : option ge :=
  match a with
  | XPrim (PGroupFold ts t c z) [XWith [XNil] pc] =>
      match tpar pc with
      | Some (g14, g13, kc, v1, v2, cs) =>
          if tchoose kc v1 v2 && Nat.ltb kc 3 && Nat.ltb v1 3 && Nat.ltb v2 3 && teq2 pc (outp g14 cs (innp g13 kc v1 v2))
          then Some (tgf c z ts t g14 g13 kc v1 v2 cs) else None
      | None => None
      end
  | _ => None
  end.

Lemma tsub_inv : forall a a', tsub a = Some a' ->
  exists ts t c z pc, a = XPrim (PGroupFold ts t c z) [XWith [XNil] pc] /\
    match tpar pc with
    | Some (g14, g13, kc, v1, v2, cs) =>
        if tchoose kc v1 v2 && Nat.ltb kc 3 && Nat.ltb v1 3 && Nat.ltb v2 3 && teq2 pc (outp g14 cs (innp g13 kc v1 v2))
        then Some (tgf c z ts t g14 g13 kc v1 v2 cs) else None
    | None => None
    end = Some a'.
Proof.
  intros a a'. unfold tsub.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros H; try discriminate.
  do 5 eexists. split; [reflexivity | exact H].
Qed.

Theorem tsub_ok : forall a a', tsub a = Some a' -> forall G rho v, geval G rho a' = Some v -> geval G rho a = Some v.
Proof.
  intros a a' B G rho v H. destruct (tsub_inv a a' B) as [ts [t [c [z [pc [-> B']]]]]].
  destruct (tpar pc) as [[[[[[g14 g13] kc] v1] v2] cs]|]; [| discriminate].
  destruct (tchoose kc v1 v2 && Nat.ltb kc 3 && Nat.ltb v1 3 && Nat.ltb v2 3 && teq2 pc (outp g14 cs (innp g13 kc v1 v2))) eqn:C;
    [| discriminate].
  injection B' as <-. repeat rewrite andb_true_iff in C. destruct C as [[[[_ Lk] L1] L2] T].
  apply Nat.ltb_lt in Lk, L1, L2. apply teq2_ok in T. subst pc.
  exact (tgf_ok G rho c z ts t g14 g13 kc v1 v2 cs v Lk L1 L2 H).
Qed.

Print Assumptions tsub_ok.

(** At a definition: the argument of its [PArr] under the guard of rewrite 7. *)
Definition trw (e : ge) : option ge :=
  match e with
  | XIf ck (XGLet (XPrim PArr [a]) b) f =>
      match tsub a with Some a' => Some (XIf ck (XGLet (XPrim PArr [a']) b) f) | None => None end
  | _ => None
  end.

Lemma trw_inv : forall e e', trw e = Some e' ->
  exists ck a b f a', e = XIf ck (XGLet (XPrim PArr [a]) b) f /\ tsub a = Some a' /\ e' = XIf ck (XGLet (XPrim PArr [a']) b) f.
Proof.
  intros e e'. unfold trw.
  repeat (match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x end);
    intros H; try discriminate.
  match type of H with context [tsub ?x] => destruct (tsub x) as [a'|] eqn:E end; [| discriminate].
  injection H as <-.
  do 5 eexists. split; [reflexivity | split; [exact E | reflexivity]].
Qed.

Theorem trw_ok : forall e e', trw e = Some e' -> forall G rho v, geval G rho e' = Some v -> geval G rho e = Some v.
Proof.
  intros e e' B G rho v H. destruct (trw_inv e e' B) as [ck [a [b [f [a' [-> [Ta ->]]]]]]].
  rewrite geval_if in H |- *.
  destruct (geval G rho ck) as [[| [] | | | | | | | | |]|]; try exact H.
  rewrite geval_glet in H |- *.
  destruct (geval G rho (XPrim PArr [a'])) as [X|] eqn:EX; [| discriminate].
  assert (EA : geval G rho (XPrim PArr [a]) = Some X).
  { rewrite geval_prim in EX |- *. cbn [gevals] in EX |- *.
    destruct (geval G rho a') as [x|] eqn:Ea; [| discriminate].
    rewrite (tsub_ok a a' Ta G rho x Ea). exact EX. }
  rewrite EA. exact H.
Qed.

(** ** The pass *)

Definition tdef (d : ge) : ge := match trw d with Some d' => d' | None => d end.

Lemma tdefs_ok : forall ds G G', run_defs G (map tdef ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros G G' H; [exact H |]. cbn [map run_defs] in H |- *.
  unfold tdef in H. destruct (trw d) as [d'|] eqn:R.
  - destruct (geval G [] d') as [v|] eqn:E; [| discriminate]. rewrite (trw_ok d d' R G [] v E). exact (IH (G ++ [v]) G' H).
  - destruct (geval G [] d) as [v|] eqn:E; [| discriminate]. exact (IH (G ++ [v]) G' H).
Qed.

Definition tab_prog (p : gprog) : gprog := mk_gprog (map tdef (gp_defs p)) (gp_main p).

Theorem tab_prog_ok : forall p inputs v, run_prog (tab_prog p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros [ds m] inputs v H. unfold run_prog, tab_prog in *. cbn [gp_defs gp_main] in *.
  destruct (run_defs inputs (map tdef ds)) as [G|] eqn:E; [| discriminate].
  rewrite (tdefs_ok ds inputs G E). exact H.
Qed.

(** The whole pass for a step program of [ni] inputs: [fuse_fold], then
    rewrite 7 over the table. *)
Definition fuse_tab (ni : nat) (p : gprog) : gprog := tab_prog (fuse_fold ni p).

Theorem fuse_tab_ok : forall p inputs v, run_prog (fuse_tab (length inputs) p) inputs = Some v -> run_prog p inputs = Some v.
Proof. intros p inputs v H. apply fuse_fold_ok, tab_prog_ok, H. Qed.

Corollary fuse_tab_step_ok : forall p ins tabs r,
  GirGen.ir_step_ref (fuse_tab (length ins + length tabs) p) ins tabs = Some r -> GirGen.ir_step_ref p ins tabs = Some r.
Proof.
  intros p ins tabs r H. unfold GirGen.ir_step_ref in *.
  assert (L : length ins + length tabs = length (map raw_rows ins ++ tabs)) by (rewrite length_app, length_map; reflexivity).
  rewrite L in H. destruct (run_prog (fuse_tab _ p) _) as [v|] eqn:E; [| discriminate].
  rewrite (fuse_tab_ok _ _ _ E). exact H.
Qed.

Print Assumptions fuse_tab_ok.
Print Assumptions fuse_tab_step_ok.
