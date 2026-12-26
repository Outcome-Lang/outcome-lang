(** * GirLookup: a scan by key searches its table once

    The generator's scan by key ([GirGen.cand_range]) searches its table
    twice, for the first row with the key and for the end of them, and then
    reads each row from the table. On a table sorted by its rows, [lk_expr]
    replaces both searches by one [PLookup]: the rows with the key, as a
    part of the table; the loop then runs over that part.

    Which tables are sorted is found by a small analysis of the program
    itself ([ab_of]): for every expression, what its value is ([vkind]: a value
    that decodes, a row, a list or table of rows, sorted or not). The
    program's inputs are the facts' rows, sorted, and the carried tables,
    taken to be as [flags] say; [ab_closed] checks that a step's next tables
    are again as [flags] say, so that they are on every tick.

    - [abs_ok]: a value is what the analysis says;
    - [lk_ok]: where the rewritten expression has a value, the original has
      the same;
    - [lk_step_ok], [closed_ok], [lk_load_ok]: the rewritten step computes
      the original's results, and the next tables are as [flags] say, from
      the first load on. *)
From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Gir GirFacts GirGen GirProof Lookup.
From OC Require GirFuse GirSimp GirWasmFrag.
Import ListNotations.

(** ** What a value is known to be *)

Inductive vkind : Type :=
| KBot                       (* no value *)
| KAny
| KDec                         (* decodes *)
| KRow                       (* a tuple whose fields decode *)
| KPair (a b : vkind)              (* a pair *)
| KList (e : vkind) (s : bool)     (* a list; [s]: of rows, strictly sorted *)
| KTab (s : bool)              (* a table of rows; [s]: strictly sorted *)
| KRaw.                      (* the rows of facts, strictly sorted *)

Definition srows (l : list gv) : Prop := Forall good_row l /\ StronglySorted nlt l.

Fixpoint sat (a : vkind) (v : gv) : Prop :=
  match a with
  | KBot => False
  | KAny => True
  | KDec => exists u, dec v = Some u
  | KRow => good_row v
  | KPair a b => exists x y, v = GT [x; y] /\ sat a x /\ sat b y
  | KList e s => exists l, v = GL l /\ Forall (sat e) l /\ (s = true -> srows l)
  | KTab s => exists l, tab_rows v = Some l /\ Forall good_row l /\ (s = true -> srows l)
  | KRaw => exists vss, v = raw_rows vss /\ StronglySorted rlt vss
  end.

Fixpoint ab_le (a b : vkind) : bool :=
  match a, b with
  | KBot, _ | _, KAny | KDec, KDec | KRow, KRow | KRaw, KRaw => true
  | KPair a b, KPair c d => ab_le a c && ab_le b d
  | KPair a b, KDec | KPair a b, KRow => ab_le a KDec && ab_le b KDec
  | KList e s, KList f t => ab_le e f && (s || negb t)
  | KList e _, KDec => ab_le e KDec
  | KTab s, KTab t => s || negb t
  | _, _ => false
  end.

Fixpoint ab_join (a b : vkind) : vkind :=
  if ab_le a b then b else if ab_le b a then a else
  match a, b with
  | KPair a b, KPair c d => KPair (ab_join a c) (ab_join b d)
  | KList e s, KList f t => KList (ab_join e f) (s && t)
  | KTab s, KTab t => KTab (s && t)
  | _, _ => if ab_le a KDec && ab_le b KDec then KDec else KAny
  end.

Lemma all_dec : forall l, Forall (fun x => exists u, dec x = Some u) l -> exists vs, decs l = Some vs.
Proof.
  induction l as [|x l IH]; intros H; [exists []; reflexivity |]. inversion H as [|? ? [u Hu] Hl]; subst.
  destruct (IH Hl) as [vs E]. exists (u :: vs). unfold decs in *. cbn [map all_some]. rewrite Hu, E. reflexivity.
Qed.

Lemma decs_all : forall l vs, decs l = Some vs -> Forall (fun x => exists u, dec x = Some u) l.
Proof.
  unfold decs. induction l as [|x l IH]; intros vs H; [constructor |]. cbn [map all_some] in H.
  destruct (dec x) as [u|] eqn:E; [| discriminate]. destruct (all_some (map dec l)) as [ws|]; [| discriminate].
  constructor; [exists u; exact E | exact (IH ws eq_refl)].
Qed.

Lemma dec_pair : forall x y u w, dec x = Some u -> dec y = Some w -> dec (GT [x; y]) = Some (VPair u w).
Proof. intros x y u w E F. cbn [dec]. rewrite E, F. reflexivity. Qed.

Lemma le_ok : forall a b v, ab_le a b = true -> sat a v -> sat b v.
Proof.
  induction a as [| | | | a IHa c IHc | e IHe s | s |]; intros b v H S; destruct b as [| | | | a' c' | e' s' | s' |];
    cbn [ab_le] in H; try discriminate; try exact I; try exact S; try (destruct S; fail).
  - (* a pair decodes *) destruct S as [x [y [-> [Sx Sy]]]]. apply andb_true_iff in H as [H1 H2].
    destruct (IHa _ _ H1 Sx) as [u Hu], (IHc _ _ H2 Sy) as [w Hw]. exists (VPair u w). apply dec_pair; assumption.
  - destruct S as [x [y [-> [Sx Sy]]]]. apply andb_true_iff in H as [H1 H2].
    destruct (IHa _ _ H1 Sx) as [u Hu], (IHc _ _ H2 Sy) as [w Hw]. exists [x; y], [u; w]. split; [reflexivity |].
    unfold decs. cbn [map all_some]. rewrite Hu, Hw. reflexivity.
  - destruct S as [x [y [-> [Sx Sy]]]]. apply andb_true_iff in H as [H1 H2]. exists x, y. eauto.
  - (* a list decodes *) destruct S as [l [-> [Hl _]]].
    destruct (all_dec l) as [vs E]; [eapply Forall_impl; [| exact Hl]; intros x Hx; exact (IHe KDec x H Hx) |].
    exists (list_to_value vs). rewrite dec_gl, E. reflexivity.
  - destruct S as [l [-> [Hl Hs]]]. apply andb_true_iff in H as [H1 H2]. exists l. split; [reflexivity |].
    split; [eapply Forall_impl; [| exact Hl]; intros x Hx; exact (IHe _ _ H1 Hx) |].
    intros ->. apply Hs. destruct s; [reflexivity | discriminate].
  - destruct S as [l [El [Hl Hs]]]. exists l. split; [exact El |]. split; [exact Hl |].
    intros ->. apply Hs. destruct s; [reflexivity | discriminate].
Qed.

Lemma join_ok : forall a b v, sat a v \/ sat b v -> sat (ab_join a b) v.
Proof.
  assert (Base : forall a b (c : vkind) v, (sat a v \/ sat b v -> sat c v) -> sat a v \/ sat b v ->
    sat (if ab_le a b then b else if ab_le b a then a else c) v).
  { intros a b c v Hc H. destruct (ab_le a b) eqn:E1; [destruct H as [H | H]; [exact (le_ok _ _ _ E1 H) | exact H] |].
    destruct (ab_le b a) eqn:E2; [destruct H as [H | H]; [exact H | exact (le_ok _ _ _ E2 H)] | exact (Hc H)]. }
  assert (Fin : forall a b v, sat a v \/ sat b v -> sat (if ab_le a KDec && ab_le b KDec then KDec else KAny) v).
  { intros a b v H. destruct (ab_le a KDec && ab_le b KDec) eqn:E; [| exact I]. apply andb_true_iff in E as [E1 E2].
    destruct H as [H | H]; [exact (le_ok _ _ _ E1 H) | exact (le_ok _ _ _ E2 H)]. }
  induction a as [| | | | a IHa c IHc | e IHe s | s |]; intros b v; cbn [ab_join]; apply Base; destruct b as [| | | | a' c' | e' s' | s' |];
    try apply Fin.
  - intros [[x [y [-> [Sx Sy]]]] | [x [y [-> [Sx Sy]]]]]; exists x, y; (split; [reflexivity |]); split;
      (apply IHa || apply IHc); auto.
  - intros [[l [-> [Hl Hs]]] | [l [-> [Hl Hs]]]]; exists l; (split; [reflexivity |]);
      (split; [eapply Forall_impl; [| exact Hl]; intros x Hx; apply IHe; auto |]);
      intros Z; apply andb_true_iff in Z as [Z1 Z2]; auto.
  - intros [[l [El [Hl Hs]]] | [l [El [Hl Hs]]]]; exists l; (split; [exact El |]); (split; [exact Hl |]);
      intros Z; apply andb_true_iff in Z as [Z1 Z2]; auto.
Qed.

(** ** The analysis *)

(** An element of a list. *)
Definition ab_elt (a : vkind) : vkind := match a with KList e _ => e | _ => if ab_le a KDec then KDec else KAny end.
(** What a decoding value's parts are. *)
Definition ab_part (a : vkind) : vkind := if ab_le a KDec then KDec else KAny.
Definition ab_tail (a : vkind) : vkind := match a with KList e s => KList e s | _ => ab_part a end.

(** A loop from [i], each round by [f]: a value that a round keeps. *)
Definition ab_loop (i : vkind) (f : vkind -> vkind) : vkind :=
  let a1 := ab_join i (f i) in
  let r1 := f a1 in
  if ab_le r1 a1 then a1 else let a2 := ab_join a1 r1 in if ab_le (f a2) a2 then a2 else KAny.

Definition ab_tup (l : list vkind) : vkind :=
  match l with [a; b] => KPair a b | _ => if forallb (fun a => ab_le a KDec) l then KRow else KAny end.

Definition ab_proj (i : nat) (a : vkind) : vkind :=
  match a, i with
  | KBot, _ => KBot
  | KPair x _, 0 => x
  | KPair _ y, 1 => y
  | KDec, _ | KRow, _ => KDec
  | _, _ => KAny
  end.

Definition ab_prim (p : prim) (vs : list vkind) : vkind :=
  match p, vs with
  | PUn _, _ | PBin _, _ | PArith _, _ | PCmp, _ | PRowEq, _ | PLen, _ | PRowCmp _, _
  | PBsearch _ _, _ | PRBsearch _, _ | PTabEq _, _ | PAppend _, _ => KDec
  | PSortRows _, [KList e _] => if ab_le e KRow then KList e true else KAny
  | PSortPairs _ _, [KList e _] => KList e false
  | PSortPairs _ _, [a] => ab_part a
  | PMergeRows _, [KList e s; KList f t] => KList (ab_join e f) (s && t)
  | PMinusRows _, [KList e s; _] => KList e s
  | PArr, [KList e s] => if s || ab_le e KRow then KTab s else KAny
  | PToList, [KTab s] => KList KRow s
  | PGet, [KTab _; _] => KRow
  | PRowEnc _, _ => KRow
  | PInsRows _, [KTab s; KList e t] => if t || ab_le e KRow then KTab (s && t) else KAny
  | _, _ => KAny
  end.

(** The encoding of the facts' rows, in order. *)
Definition ab_enc_body (i b : ge) : bool :=
  match i, b with XNil, XCons (XPrim (PRowEnc _) [XVar 0]) (XVar 1) => true | _, _ => false end.

Lemma enc_body_inv : forall i b, ab_enc_body i b = true ->
  i = XNil /\ exists ts, b = XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1).
Proof.
  intros i b H. unfold ab_enc_body in H.
  repeat match type of H with
  | match ?x with _ => _ end = true => destruct x; try discriminate H
  end.
  split; [reflexivity | eexists; reflexivity].
Qed.

(** A loop that keeps some of a list's elements, in order. *)
Fixpoint ab_keeps (b : ge) : bool :=
  match b with
  | XVar 1 | XCons (XVar 0) (XVar 1) => true
  | XIf _ a b => ab_keeps a && ab_keeps b
  | _ => false
  end.
Definition ab_is_nil (e : ge) : bool := match e with XNil => true | _ => false end.
Definition ab_is_raw (a : vkind) : bool := match a with KRaw => true | _ => false end.
Definition ab_is_srt (a : vkind) : bool := match a with KList _ true => true | _ => false end.

Fixpoint ab_of (S E : list vkind) (e : ge) {struct e} : vkind :=
  match e with
  | XVar i => nth i E KAny
  | XGlob i => nth i S KAny
  | XConst c => match dec c with Some _ => KDec | None => KAny end
  | XNil => KList KBot true
  | XBail => KBot
  | XLet a b => ab_of S (ab_of S E a :: E) b
  | XWith es b => ab_of S (map (ab_of S E) es) b
  | XIf _ a b => ab_join (ab_of S E a) (ab_of S E b)
  | XTup es => ab_tup (map (ab_of S E) es)
  | XProj _ i a => ab_proj i (ab_of S E a)
  | XInl a | XInr a => ab_part (ab_of S E a)
  | XCase a l r => let p := ab_part (ab_of S E a) in ab_join (ab_of S (p :: E) l) (ab_of S (p :: E) r)
  | XCons h t =>
      match ab_of S E t with
      | KList e _ => KList (ab_join (ab_of S E h) e) false
      | t' => if ab_le (ab_of S E h) KDec && ab_le t' KDec then KDec else KAny
      end
  | XFoldR l i b =>
      let la := ab_of S E l in
      if ab_is_raw la && ab_enc_body i b then KList KRow true
      else if ab_is_srt la && ab_is_nil i && ab_keeps b then la
      else ab_loop (ab_of S E i) (fun acc => ab_of S (ab_elt la :: acc :: E) b)
  | XRange _ _ i b => ab_loop (ab_of S E i) (fun acc => ab_of S (KDec :: acc :: E) b)
  | XWhile _ s _ b => ab_loop (ab_of S E s) (fun st => ab_of S (st :: E) b)
  | XGLet a b => ab_of (S ++ [ab_of S E a]) E b
  | XMatchL l n c => let la := ab_of S E l in ab_join (ab_of S E n) (ab_of S (ab_elt la :: ab_tail la :: E) c)
  | XPrim p es => ab_prim p (map (ab_of S E) es)
  end.

(** ** The analysis is right *)

Definition esat (E : list vkind) (rho : list gv) : Prop := forall i v, nth_error rho i = Some v -> sat (nth i E KAny) v.

Lemma esat_nil : forall rho, esat [] rho.
Proof. intros rho [|i] v _; exact I. Qed.

Lemma esat_cons : forall a E v rho, sat a v -> esat E rho -> esat (a :: E) (v :: rho).
Proof. intros a E v rho Ha HE [|i] w H; cbn in *; [injection H as <-; exact Ha | exact (HE i w H)]. Qed.

Lemma esat_all : forall E rho, Forall2 sat E rho -> esat E rho.
Proof. intros E rho H. induction H; [apply esat_nil | apply esat_cons; assumption]. Qed.

Lemma part_ok : forall a v u, sat a v -> dec v = Some u -> sat (ab_part a) v.
Proof. intros a v u _ H. unfold ab_part. destruct (ab_le a KDec); [exists u; exact H | exact I]. Qed.

Lemma elt_ok : forall a l, sat a (GL l) -> Forall (sat (ab_elt a)) l.
Proof.
  assert (Any : forall l, Forall (sat KAny) l) by (intros l; apply Forall_forall; intros; exact I).
  assert (Dec : forall a l, sat a (GL l) -> Forall (sat (if ab_le a KDec then KDec else KAny)) l).
  { intros a l H. destruct (ab_le a KDec) eqn:E; [| apply Any]. destruct (le_ok _ _ _ E H) as [u Hu].
    rewrite dec_gl in Hu. destruct (decs l) as [vs|] eqn:D; [| discriminate]. exact (decs_all l vs D). }
  intros a l H. destruct a; try exact (Dec _ _ H). destruct H as [l' [E [Hl _]]]. injection E as <-. exact Hl.
Qed.

Lemma ltail_ok : forall a x l, sat a (GL (x :: l)) -> sat (ab_tail a) (GL l).
Proof.
  assert (Dec : forall a x l, sat a (GL (x :: l)) -> sat (ab_part a) (GL l)).
  { intros a x l H. unfold ab_part. destruct (ab_le a KDec) eqn:E; [| exact I]. destruct (le_ok _ _ _ E H) as [u Hu].
    rewrite dec_gl in Hu. destruct (decs (x :: l)) as [vs|] eqn:D; [| discriminate].
    pose proof (decs_all _ _ D) as F. inversion F; subst. destruct (all_dec l) as [ws W]; [assumption |].
    exists (list_to_value ws). rewrite dec_gl, W. reflexivity. }
  intros a x l H. destruct a; try exact (Dec _ _ _ H). destruct H as [l' [E [Hl Hs]]]. injection E as <-.
  inversion Hl; subst. exists l. split; [reflexivity |]. split; [assumption |]. intros Z. destruct (Hs Z) as [Hg Hn].
  inversion Hg; subst. inversion Hn; subst. split; assumption.
Qed.

Lemma loop_init : forall i f v, sat i v -> sat (ab_loop i f) v.
Proof.
  intros i f v H. unfold ab_loop. cbn zeta. assert (H1 : sat (ab_join i (f i)) v) by (apply join_ok; auto).
  destruct (ab_le _ _); [exact H1 |]. destruct (ab_le _ _); [apply join_ok; auto | exact I].
Qed.

Lemma loop_step : forall i f (r : gv -> option gv), (forall a v w, sat a v -> r v = Some w -> sat (f a) w) ->
  forall v w, sat (ab_loop i f) v -> r v = Some w -> sat (ab_loop i f) w.
Proof.
  intros i f r Hf v w. unfold ab_loop. cbn zeta. generalize (ab_join i (f i)). intros a1.
  destruct (ab_le (f a1) a1) eqn:E1; [intros H Hr; exact (le_ok _ _ _ E1 (Hf _ _ _ H Hr)) |].
  generalize (ab_join a1 (f a1)). intros a2.
  destruct (ab_le (f a2) a2) eqn:E2; [intros H Hr; exact (le_ok _ _ _ E2 (Hf _ _ _ H Hr)) | intros; exact I].
Qed.

Lemma int_is : forall n, sat KDec (GI n).
Proof. intros n. exists (VInt n). reflexivity. Qed.

Lemma enc_is : forall v u, enc v = Some u -> sat KDec u.
Proof. intros v u H. exists v. exact (enc_dec v u H). Qed.

Lemma proj_ok : forall a l i v, sat a (GT l) -> nth_error l i = Some v -> sat (ab_proj i a) v.
Proof.
  assert (Row : forall l i v, good_row (GT l) -> nth_error l i = Some v -> sat KDec v).
  { intros l i v [l' [vs [E D]]] H. injection E as <-. apply decs_all in D. rewrite Forall_forall in D.
    exact (D v (nth_error_In _ _ H)). }
  intros a l i v H N. destruct a as [| | | | a b | e s | s |]; cbn [ab_proj].
  - destruct H.
  - exact I.
  - apply (Row l i v); [| exact N]. destruct H as [u H]. destruct l as [|x [|y [|z l]]]; try discriminate. cbn [dec] in H.
    destruct (dec x) as [p|] eqn:Ex; [| discriminate]. destruct (dec y) as [q|] eqn:Ey; [| discriminate].
    exists [x; y], [p; q]. split; [reflexivity |]. unfold decs. cbn [map all_some]. rewrite Ex, Ey. reflexivity.
  - exact (Row l i v H N).
  - destruct H as [x [y [E [Sx Sy]]]]. injection E as ->. destruct i as [|[|i]]; cbn [nth_error] in N.
    + injection N as <-. exact Sx.
    + injection N as <-. exact Sy.
    + destruct i; discriminate.
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma tup_ok : forall l vs, Forall2 sat l vs -> sat (ab_tup l) (GT vs).
Proof.
  assert (Gen : forall l vs, Forall2 sat l vs -> sat (if forallb (fun a => ab_le a KDec) l then KRow else KAny) (GT vs)).
  { intros l vs H. destruct (forallb _ l) eqn:E; [| exact I]. destruct (all_dec vs) as [ws W].
    { revert E. induction H as [|a v l vs Ha H IH]; intros E; [constructor |]. cbn [forallb] in E. apply andb_true_iff in E as [E1 E2].
      constructor; [exact (le_ok _ _ _ E1 Ha) | exact (IH E2)]. }
    exists vs, ws. split; [reflexivity | exact W]. }
  intros l vs H. destruct l as [|a [|b [|c l]]]; try exact (Gen _ _ H).
  inversion H as [|? x ? vs1 Ha H1]; subst. inversion H1 as [|? y ? vs2 Hb H2]; subst. inversion H2; subst.
  exists x, y. auto.
Qed.

Lemma good_of : forall e s l, s || ab_le e KRow = true -> Forall (sat e) l -> (s = true -> srows l) -> Forall good_row l.
Proof.
  intros e s l H Hl Hs. destruct s; [exact (proj1 (Hs eq_refl)) |]. cbn [orb] in H.
  eapply Forall_impl; [| exact Hl]. intros x Hx. exact (le_ok _ _ _ H Hx).
Qed.

Lemma pairs_in : forall l x, In x (sort_dedup pair_cmp l) -> In x l.
Proof.
  assert (Gins : forall x l y, In y (gins pair_cmp x l) -> y = x \/ In y l).
  { intros x l. induction l as [|z l IH]; intros y H; cbn in H; [destruct H as [H | []]; auto |].
    destruct (pair_cmp x z); cbn in *; [intuition auto | intuition auto |]. destruct H as [H | H]; [auto |]. apply IH in H. tauto. }
  intros l x. unfold sort_dedup. destruct (gsorted pair_cmp l); [auto |].
  induction l as [|y l IH]; [auto |]. cbn [fold_right]. intros H. apply Gins in H as [-> | H]; cbn; auto.
Qed.

Lemma aprim_ok : forall p l vs v, Forall2 sat l vs -> prim_sem p vs = Some v -> sat (ab_prim p l) v.
Proof.
  intros p l vs v H E. destruct p; try exact I; cbn [ab_prim].
  - (* PUn *) destruct vs as [|a [|b vs]]; try discriminate. cbn [prim_sem] in E.
    destruct (dec a); [| discriminate]. destruct (eval_unop _ _); [| discriminate]. exact (enc_is _ _ E).
  - (* PBin *) destruct vs as [|a [|b [|c vs]]]; try discriminate. cbn [prim_sem] in E.
    destruct (dec a); [| discriminate]. destruct (dec b); [| discriminate]. destruct (eval_binop _ _ _); [| discriminate]. exact (enc_is _ _ E).
  - (* PCmp *) destruct vs as [|a [|b [|c vs]]]; try discriminate. cbn [prim_sem] in E.
    destruct (dec a); [| discriminate]. destruct (dec b); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PSortRows *) destruct l as [|a [|b l]]; try exact I; destruct a as [| | | | | e s | |]; try exact I.
    destruct (ab_le e KRow) eqn:Le; [| exact I]. inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1; subst.
    destruct Ha as [r [-> [Hr _]]]. cbn [prim_sem] in E. injection E as <-.
    assert (Hg : Forall good_row r) by (eapply Forall_impl; [| exact Hr]; intros x Hx; exact (le_ok _ _ _ Le Hx)).
    destruct (sort_rows_ok r Hg) as [Ss Si]. exists (sort_dedup row_cmp r). split; [reflexivity |]. split.
    + apply Forall_forall. intros x Hx. apply Si in Hx. rewrite Forall_forall in Hr. exact (Hr x Hx).
    + intros _. split; [| exact Ss]. apply Forall_forall. intros x Hx. apply Si in Hx. rewrite Forall_forall in Hg. exact (Hg x Hx).
  - (* PSortPairs *) destruct vs as [|v1 [|v2 vs]]; [discriminate | | destruct v1; discriminate].
    destruct v1 as [| | | | | | | r | | |]; try discriminate. cbn [prim_sem] in E. injection E as <-.
    destruct l as [|a [|b l]]; try exact I; [| inversion H as [|? ? ? ? _ H1]; subst; inversion H1].
    inversion H as [|? ? ? ? Ha _]; subst.
    assert (Dn : sat (ab_part a) (GL (sort_dedup pair_cmp r))).
    { unfold ab_part. destruct (ab_le a KDec) eqn:Le; [| exact I]. destruct (le_ok _ _ _ Le Ha) as [u Hu]. rewrite dec_gl in Hu.
      destruct (decs r) as [ws|] eqn:D; [| discriminate]. apply decs_all in D. rewrite Forall_forall in D.
      destruct (all_dec (sort_dedup pair_cmp r)) as [zs Z]; [apply Forall_forall; intros x Hx; exact (D x (pairs_in _ _ Hx)) |].
      exists (list_to_value zs). rewrite dec_gl, Z. reflexivity. }
    destruct a; try exact Dn. destruct Ha as [r' [Er [Hr _]]]. injection Er as <-.
    exists (sort_dedup pair_cmp r). split; [reflexivity |]. split; [| discriminate].
    apply Forall_forall. intros x Hx. rewrite Forall_forall in Hr. exact (Hr x (pairs_in _ _ Hx)).
  - (* PMergeRows *) destruct l as [|a [|b [|c l]]]; try exact I; destruct a as [| | | | | e s | |]; try exact I;
      destruct b as [| | | | | f t | |]; try exact I.
    inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1 as [|? v2 ? vs2 Hb H2]; subst. inversion H2; subst.
    destruct Ha as [r [-> [Hr Sr]]], Hb as [q [-> [Hq Sq]]]. cbn [prim_sem] in E. injection E as <-.
    exists (gmerge row_cmp r q). split; [reflexivity |]. split.
    + apply Forall_forall. intros x Hx. apply join_ok. rewrite Forall_forall in Hr, Hq.
      assert (In x r \/ In x q) as [Z | Z]; [| left; exact (Hr x Z) | right; exact (Hq x Z)].
      clear - Hx. revert q x Hx. induction r as [|y r IHr]; intros q x Hx; [right; exact Hx |].
      induction q as [|z q IHq]; [left; exact Hx |]. cbn [gmerge] in Hx. destruct (row_cmp y z).
      * destruct Hx as [-> | Hx]; [left; left; reflexivity |]. apply IHr in Hx. cbn. tauto.
      * destruct Hx as [-> | Hx]; [left; left; reflexivity |]. apply IHr in Hx. cbn in *. tauto.
      * destruct Hx as [-> | Hx]; [right; left; reflexivity |]. apply IHq in Hx. cbn in *. tauto.
    + intros Z. apply andb_true_iff in Z as [Z1 Z2]. destruct (Sr Z1) as [G1 S1], (Sq Z2) as [G2 S2]. split.
      * apply Forall_forall. intros x Hx.
        apply (gmerge_in row_cmp good_row row_cmp_heq r q G1 G2 x) in Hx as [Hx | Hx];
          [rewrite Forall_forall in G1; exact (G1 x Hx) | rewrite Forall_forall in G2; exact (G2 x Hx)].
      * exact (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans r q G1 G2 S1 S2).
  - (* PMinusRows *) destruct l as [|a [|b [|c l]]]; try exact I; destruct a as [| | | | | e s | |]; try exact I.
    inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1 as [|? v2 ? vs2 Hb H2]; subst. inversion H2; subst.
    destruct Ha as [r [-> [Hr Sr]]]. destruct v2 as [| | | | | | | q | | |]; try discriminate. cbn [prim_sem] in E. injection E as <-.
    exists (gminus row_cmp r q). split; [reflexivity |]. split.
    + apply Forall_forall. intros x Hx. apply gminus_incl in Hx. rewrite Forall_forall in Hr. exact (Hr x Hx).
    + intros Z. destruct (Sr Z) as [G1 S1]. split; [| exact (gminus_sorted row_cmp r q S1)].
      apply Forall_forall. intros x Hx. apply gminus_incl in Hx. rewrite Forall_forall in G1. exact (G1 x Hx).
  - (* PRowEq *) destruct vs as [|[] [|[] [|c vs]]]; try discriminate. cbn [prim_sem] in E.
    destruct (decs l0); [| discriminate]. destruct (decs l1); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PArr *) destruct l as [|a [|b l]]; try exact I; destruct a as [| | | | | e s | |]; try exact I.
    destruct (s || ab_le e KRow) eqn:Le; [| exact I]. inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1; subst.
    destruct Ha as [r [-> [Hr Sr]]]. cbn [prim_sem] in E. injection E as <-.
    exists r. split; [reflexivity |]. split; [exact (good_of e s r Le Hr Sr) | exact Sr].
  - (* PToList *) destruct l as [|a [|b l]]; try exact I; destruct a as [| | | | | | s |]; try exact I.
    inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1; subst. destruct Ha as [r [Er [Hr Sr]]].
    exists r. split; [destruct v1; try discriminate; cbn in Er, E; congruence |]. split; [exact Hr | exact Sr].
  - (* PLen *) destruct vs as [|v1 [|v2 vs]]; try discriminate; [| destruct v1; discriminate].
    destruct v1; try discriminate; cbn [prim_sem] in E; destruct (in_range _); try discriminate; injection E as <-; eexists; reflexivity.
  - (* PGet *) destruct l as [|a [|b [|c l]]]; try exact I; destruct a as [| | | | | | s |]; try exact I.
    inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1 as [|? v2 ? vs2 Hb H2]; subst. inversion H2; subst.
    destruct Ha as [r [Er [Hr Sr]]]. rewrite Forall_forall in Hr.
    destruct v1; try discriminate; cbn [tab_rows] in Er; injection Er as ->; destruct v2; try discriminate; cbn [prim_sem] in E;
      destruct (Z.leb 0 n); try discriminate; exact (Hr v (nth_error_In _ _ E)).
  - (* PRowEnc *) destruct vs as [|v1 [|v2 vs]]; try discriminate; [| destruct v1; discriminate].
    destruct v1; try discriminate. cbn [prim_sem] in E.
    destruct (raws l0) as [us|]; [| discriminate]. destruct (row_enc ts us) as [gs|] eqn:R; [| discriminate]. injection E as <-.
    exists gs, us. split; [reflexivity | exact (row_enc_decs _ _ _ R)].
  - (* PInsRows *) destruct l as [|a [|b [|c l]]]; try exact I; destruct a as [| | | | | | s |]; try exact I;
      destruct b as [| | | | | f t | |]; try exact I.
    destruct (t || ab_le f KRow) eqn:Le; [| exact I].
    inversion H as [|? v1 ? vs1 Ha H1]; subst. inversion H1 as [|? v2 ? vs2 Hb H2]; subst. inversion H2; subst.
    destruct Ha as [r [Er [Hr Sr]]], Hb as [q [-> [Hq Sq]]]. pose proof (good_of f t q Le Hq Sq) as Gq.
    assert (R : tab_rows v = Some (gmerge row_cmp r q)).
    { destruct v1; try discriminate; cbn [tab_rows] in Er; injection Er as ->; cbn [prim_sem] in E;
        destruct (_ && _); try discriminate; injection E as <-; reflexivity. }
    exists (gmerge row_cmp r q). split; [exact R |]. split.
    + apply Forall_forall. intros x Hx. apply (gmerge_in row_cmp good_row row_cmp_heq r q Hr Gq x) in Hx as [Hx | Hx];
        [rewrite Forall_forall in Hr; exact (Hr x Hx) | rewrite Forall_forall in Gq; exact (Gq x Hx)].
    + intros Z. apply andb_true_iff in Z as [Z1 Z2]. destruct (Sr Z1) as [G1 S1], (Sq Z2) as [G2 S2]. split.
      * apply Forall_forall. intros x Hx. apply (gmerge_in row_cmp good_row row_cmp_heq r q Hr Gq x) in Hx as [Hx | Hx];
          [rewrite Forall_forall in Hr; exact (Hr x Hx) | rewrite Forall_forall in Gq; exact (Gq x Hx)].
      * exact (gmerge_sorted row_cmp good_row row_cmp_heq row_cmp_hanti row_cmp_htrans r q Hr Gq S1 S2).
  - (* PRowCmp *) destruct vs as [|[] [|[] [|c vs]]]; try discriminate. cbn [prim_sem] in E.
    destruct (decs l0); [| discriminate]. destruct (decs l1); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PBsearch *) destruct vs as [|a [|b [|c vs]]]; try discriminate. rewrite prim_bsearch in E.
    destruct (tab_rows a); [| discriminate]. unfold bs_result in E. destruct (gbs _ _ _ _ _); [| discriminate].
    destruct (in_range _); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PRBsearch *) destruct vs as [|a [|b [|c vs]]]; try discriminate. rewrite prim_rbsearch in E.
    destruct (tab_rows a); [| discriminate]. unfold bs_result in E. destruct (gbs _ _ _ _ _); [| discriminate].
    destruct (in_range _); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PTabEq *) destruct vs as [|a [|b [|c vs]]]; try discriminate. cbn [prim_sem] in E.
    destruct (tab_rows a); [| discriminate]. destruct (tab_rows b); [| discriminate]. injection E as <-. eexists; reflexivity.
  - (* PArith *) assert (E' : match decs vs with Some us => match teval us t with Some r => enc r | None => None end | None => None end = Some v)
      by (destruct vs; exact E).
    destruct (decs vs); [| discriminate]. destruct (teval _ _); [| discriminate]. exact (enc_is _ _ E').
  - (* PAppend *) destruct vs as [|[] vs]; try discriminate. cbn [prim_sem] in E.
    destruct (render vs ps); [| discriminate]. injection E as <-. eexists; reflexivity.
Qed.

(** The encoding loop, on the rows of facts. *)
Lemma enc_loop : forall G rho ts vss l, foldr_go G rho (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1)) (GL [])
    (map (fun vs => GL (map GRaw vs)) vss) = Some l ->
  StronglySorted rlt vss -> exists r, l = GL r /\ srows r /\ map row_args r = map Some vss.
Proof.
  assert (Raws : forall vs, raws (map GRaw vs) = Some vs).
  { unfold raws. induction vs as [|v vs IH]; [reflexivity |]. cbn [map all_some]. rewrite IH. reflexivity. }
  intros G rho ts. induction vss as [|vs vss IH]; intros l H S; cbn [map foldr_go] in H.
  - injection H as <-. exists []. split; [reflexivity |]. split; [split; constructor | reflexivity].
  - fold (foldr_go G rho (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1)) (GL [])) in H.
    destruct (foldr_go _ _ _ _ _) as [acc|] eqn:E; [| discriminate]. inversion S as [|? ? S' F]; subst.
    destruct (IH acc eq_refl S') as [r [-> [[Gr Sr] Mr]]].
    cbn [geval nth_error prim_sem] in H. rewrite Raws in H. destruct (row_enc ts vs) as [gs|] eqn:R; [| discriminate]. injection H as <-.
    apply row_enc_decs in R. exists (GT gs :: r). split; [reflexivity |]. split.
    + split; [constructor; [exists gs, vs; auto | exact Gr] |]. constructor; [exact Sr |].
      apply Forall_forall. intros x Hx. rewrite Forall_forall in F, Gr. destruct (Gr x Hx) as [xs [ws [-> D]]].
      unfold nlt. rewrite (row_cmp_dec _ _ _ _ R D). apply F.
      apply (in_map row_args) in Hx. rewrite Mr in Hx. cbn [row_args] in Hx. rewrite D in Hx.
      apply in_map_iff in Hx as [ws' [Q Hw]]. injection Q as ->. exact Hw.
    + cbn [map row_args]. rewrite R, Mr. reflexivity.
Qed.

(** A loop that keeps some of the elements. *)
Lemma keep_loop : forall G rho b, ab_keeps b = true -> forall xs v, foldr_go G rho b (GL []) xs = Some v ->
  forall (P : gv -> Prop), Forall P xs -> exists r, v = GL r /\ Forall P r /\ (forall x, In x r -> In x xs) /\ (srows xs -> srows r).
Proof.
  intros G rho b Hk.
  assert (Kb : forall x acc v, geval G (x :: GL acc :: rho) b = Some v -> v = GL acc \/ v = GL (x :: acc)).
  { intros x acc. clear - Hk. induction b; try discriminate; intros v H.
    - destruct i as [|[|i]]; try discriminate. cbn in H. injection H as <-. left; reflexivity.
    - cbn [ab_keeps] in Hk. apply andb_true_iff in Hk as [K1 K2]. cbn [geval] in H.
      destruct (geval _ _ b1) as [[| [|] | | | | | | | | |]|]; try discriminate; [exact (IHb2 K1 v H) | exact (IHb3 K2 v H)].
    - cbn [ab_keeps] in Hk. destruct b1; try discriminate. destruct i; try discriminate. destruct b2; try discriminate.
      destruct i as [|[|i]]; try discriminate. cbn in H. injection H as <-. right; reflexivity. }
  induction xs as [|x xs IH]; intros v H P HP; cbn [foldr_go] in H.
  - injection H as <-. exists []. split; [reflexivity |]. split; [constructor |]. split; [auto | auto].
  - fold (foldr_go G rho b (GL [])) in H. destruct (foldr_go G rho b (GL []) xs) as [acc|] eqn:E; [| discriminate].
    inversion HP as [|? ? Px Pxs]; subst. destruct (IH acc eq_refl P Pxs) as [r [-> [Pr [Ir Sr]]]].
    assert (Tl : srows (x :: xs) -> srows xs).
    { intros [G1 S1]. inversion G1; subst. inversion S1; subst. split; assumption. }
    destruct (Kb _ _ _ H) as [-> | ->].
    + exists r. split; [reflexivity |]. split; [exact Pr |]. split; [intros y Hy; right; auto | auto].
    + exists (x :: r). split; [reflexivity |]. split; [constructor; assumption |].
      split; [intros y [-> | Hy]; [left; reflexivity | right; auto] |]. intros S0. destruct (Sr (Tl S0)) as [G2 S2]. destruct S0 as [G1 S1].
      inversion G1; subst. inversion S1 as [|? ? S3 F]; subst. split; constructor; try assumption.
      apply Forall_forall. intros y Hy. rewrite Forall_forall in F. exact (F y (Ir y Hy)).
Qed.

Lemma foldr_inv : forall G rho b vi (Pe Pa : gv -> Prop), Pa vi ->
  (forall x acc v, Pe x -> Pa acc -> geval G (x :: acc :: rho) b = Some v -> Pa v) ->
  forall xs v, Forall Pe xs -> foldr_go G rho b vi xs = Some v -> Pa v.
Proof.
  intros G rho b vi Pe Pa H0 Hs. induction xs as [|x xs IH]; intros v F H; cbn [foldr_go] in H; [injection H as <-; exact H0 |].
  fold (foldr_go G rho b vi) in H. destruct (foldr_go G rho b vi xs) as [acc|]; [| discriminate]. inversion F; subst.
  eapply Hs; [eassumption | apply IH; [assumption | reflexivity] | exact H].
Qed.

Definition abs_spec (e : ge) : Prop :=
  forall S E G rho v, Forall2 sat S G -> esat E rho -> geval G rho e = Some v -> sat (ab_of S E e) v.

Lemma abs_es : forall es, Forall abs_spec es -> forall S E G rho vs, Forall2 sat S G -> esat E rho ->
  gevals G rho es = Some vs -> Forall2 sat (map (ab_of S E) es) vs.
Proof.
  intros es H. induction H as [|e es He Hes IH]; intros S E G rho vs HG HE Hv; cbn [gevals] in Hv.
  - injection Hv as <-. constructor.
  - destruct (geval G rho e) as [v|] eqn:Ev; [| discriminate]. destruct (gevals G rho es) as [ws|] eqn:Ew; [| discriminate].
    injection Hv as <-. constructor; [exact (He _ _ _ _ _ HG HE Ev) | exact (IH _ _ _ _ _ HG HE Ew)].
Qed.

Theorem abs_ok : forall e, abs_spec e.
Proof.
  apply GirWasmFrag.ge_ind'; unfold abs_spec.
  - intros i S E G rho v HG HE H. exact (HE i v H).
  - intros i S E G rho v HG HE H. exact (esat_all _ _ HG i v H).
  - intros c S E G rho v HG HE H. cbn in H. injection H as <-. cbn [ab_of]. destruct (dec c) as [u|] eqn:D; [exists u; exact D | exact I].
  - intros a b Ha Hb S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [x|] eqn:Ea; [| discriminate].
    cbn [ab_of]. eapply Hb; [exact HG | apply esat_cons; [exact (Ha _ _ _ _ _ HG HE Ea) | exact HE] | exact H].
  - intros es b Hes Hb S E G rho v HG HE H. rewrite geval_with in H. destruct (gevals G rho es) as [vs|] eqn:Ev; [| discriminate].
    cbn [ab_of]. eapply Hb; [exact HG | exact (esat_all _ _ (abs_es es Hes _ _ _ _ _ HG HE Ev)) | exact H].
  - intros c a b Hc Ha Hb S E G rho v HG HE H. cbn [geval] in H. cbn [ab_of]. apply join_ok.
    destruct (geval G rho c) as [[| [|] | | | | | | | | |]|]; try discriminate; eauto.
  - intros es Hes S E G rho v HG HE H. rewrite geval_tup in H. destruct (gevals G rho es) as [vs|] eqn:Ev; [| discriminate].
    injection H as <-. cbn [ab_of]. apply tup_ok. exact (abs_es es Hes _ _ _ _ _ HG HE Ev).
  - intros n i a Ha S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [w|] eqn:Ea; [| discriminate].
    destruct w as [| | | | l | | | | | |]; try discriminate. destruct (Nat.eqb (length l) n); [| discriminate].
    cbn [ab_of]. exact (proj_ok _ l i v (Ha _ _ _ _ _ HG HE Ea) H).
  - intros a Ha S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [w|] eqn:Ea; [| discriminate]. injection H as <-.
    cbn [ab_of]. unfold ab_part. destruct (ab_le (ab_of S E a) KDec) eqn:Le; [| exact I]. destruct (le_ok _ _ _ Le (Ha _ _ _ _ _ HG HE Ea)) as [u Hu].
    exists (VInl u). cbn [dec]. rewrite Hu. reflexivity.
  - intros a Ha S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [w|] eqn:Ea; [| discriminate]. injection H as <-.
    cbn [ab_of]. unfold ab_part. destruct (ab_le (ab_of S E a) KDec) eqn:Le; [| exact I]. destruct (le_ok _ _ _ Le (Ha _ _ _ _ _ HG HE Ea)) as [u Hu].
    exists (VInr u). cbn [dec]. rewrite Hu. reflexivity.
  - intros a l r Ha Hl Hr S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [w|] eqn:Ea; [| discriminate].
    pose proof (Ha _ _ _ _ _ HG HE Ea) as Sa. cbn [ab_of]. cbn zeta. apply join_ok.
    assert (P : forall x, w = GInl x \/ w = GInr x -> sat (ab_part (ab_of S E a)) x).
    { intros x Hx. unfold ab_part. destruct (ab_le (ab_of S E a) KDec) eqn:Le; [| exact I]. destruct (le_ok _ _ _ Le Sa) as [u Hu].
      destruct Hx as [-> | ->]; cbn [dec] in Hu; (destruct (dec x) as [q|] eqn:D; [exists q; exact D | discriminate]). }
    destruct w; try discriminate; [left; eapply Hl | right; eapply Hr]; try exact HG; try exact H; apply esat_cons; auto.
  - intros S E G rho v HG HE H. injection H as <-. exists []. split; [reflexivity |]. split; [constructor |]. intros _. split; constructor.
  - intros h t Hh Ht S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho h) as [x|] eqn:Eh; [| discriminate].
    destruct (geval G rho t) as [w|] eqn:Et; [| discriminate]. destruct w as [| | | | | | | l | | |]; try discriminate. injection H as <-.
    pose proof (Hh _ _ _ _ _ HG HE Eh) as Sh. pose proof (Ht _ _ _ _ _ HG HE Et) as St. cbn [ab_of].
    assert (Dn : sat (if ab_le (ab_of S E h) KDec && ab_le (ab_of S E t) KDec then KDec else KAny) (GL (x :: l))).
    { destruct (_ && _) eqn:Le; [| exact I]. apply andb_true_iff in Le as [L1 L2].
      destruct (le_ok _ _ _ L1 Sh) as [u Hu], (le_ok _ _ _ L2 St) as [w Hw]. rewrite dec_gl in Hw. destruct (decs l) as [ws|] eqn:D; [| discriminate].
      exists (list_to_value (u :: ws)). rewrite dec_gl. unfold decs in *. cbn [map all_some]. rewrite Hu, D. reflexivity. }
    destruct (ab_of S E t) as [| | | | | e s | |] eqn:At; try exact Dn. destruct St as [l' [El [Hl _]]]. injection El as <-.
    exists (x :: l). split; [reflexivity |]. split; [| discriminate]. constructor; [apply join_ok; left; exact Sh |].
    eapply Forall_impl; [| exact Hl]. intros y Hy. apply join_ok. right. exact Hy.
  - intros l i b Hl Hi Hb S E G rho v HG HE H. rewrite geval_foldr in H. destruct (geval G rho l) as [w|] eqn:El; [| discriminate].
    destruct w as [| | | | | | | xs | | |]; try discriminate. destruct (geval G rho i) as [vi|] eqn:Ei; [| discriminate].
    pose proof (Hl _ _ _ _ _ HG HE El) as Sl. pose proof (Hi _ _ _ _ _ HG HE Ei) as Si. cbn [ab_of]. cbn zeta.
    destruct (ab_is_raw (ab_of S E l) && ab_enc_body i b) eqn:R.
    { apply andb_true_iff in R as [R1 R2]. destruct (ab_of S E l); try discriminate. destruct Sl as [vss [Ev Sv]].
      apply enc_body_inv in R2 as [-> [ts ->]]. injection Ei as <-. injection Ev as ->. destruct (enc_loop _ _ _ _ _ H Sv) as [r [-> [Sr _]]]. exists r. split; [reflexivity |]. split; [exact (proj1 Sr) | auto]. }
    clear R. destruct (ab_is_srt (ab_of S E l) && ab_is_nil i && ab_keeps b) eqn:R.
    { apply andb_true_iff in R as [R R3]. apply andb_true_iff in R as [R1 R2]. destruct (ab_of S E l) as [| | | | | e s | |]; try discriminate.
      destruct s; try discriminate. destruct i; try discriminate. injection Ei as <-. destruct Sl as [l' [Ev [Fl Srt]]]. injection Ev as <-.
      destruct (keep_loop _ _ _ R3 _ _ H (sat e) Fl) as [r [-> [Fr [_ Sr]]]]. exists r. split; [reflexivity |]. split; [exact Fr | auto]. }
    clear R. pose proof (elt_ok _ _ Sl) as Fe. set (x := ab_elt (ab_of S E l)) in *. set (f := fun acc => ab_of S (x :: acc :: E) b).
    refine (foldr_inv G rho b vi (sat x) (sat (ab_loop (ab_of S E i) f)) (loop_init _ _ _ Si) _ xs v Fe H).
    intros y acc w Sy Sacc Hw. eapply (loop_step _ _ (fun a => geval G (y :: a :: rho) b)); [| exact Sacc | exact Hw].
    intros a u w' Sa Hu. eapply Hb; [exact HG | apply esat_cons; [exact Sy | apply esat_cons; [exact Sa | exact HE]] | exact Hu].
  - intros lo hi i b _ _ Hi Hb S E G rho v HG HE H. rewrite geval_range in H.
    destruct (geval G rho lo) as [[]|]; try discriminate. destruct (geval G rho hi) as [[]|]; try discriminate.
    destruct (geval G rho i) as [vi|] eqn:Ei; [| discriminate]. pose proof (Hi _ _ _ _ _ HG HE Ei) as Si. cbn [ab_of].
    revert v H. induction (Z.to_nat (n0 - n)) as [|k IH]; intros v H; cbn [range_go] in H.
    + injection H as <-. apply loop_init. exact Si.
    + fold (range_go G rho b n0 vi) in H. destruct (range_go G rho b n0 vi k) as [acc|]; [| discriminate].
      eapply (loop_step _ _ (fun a => geval G (GI (n0 - Z.of_nat (Datatypes.S k)) :: a :: rho) b)); [| exact (IH acc eq_refl) | exact H].
      intros a w w' Sa Hw. eapply Hb; [exact HG | apply esat_cons; [apply int_is | apply esat_cons; [exact Sa | exact HE]] | exact Hw].
  - intros n s c b _ Hs _ Hb S E G rho v HG HE H. cbn [geval] in H.
    destruct (geval G rho n) as [[]|]; try discriminate. destruct (geval G rho s) as [s0|] eqn:Es; [| discriminate].
    pose proof (loop_init _ (fun st => ab_of S (st :: E) b) _ (Hs _ _ _ _ _ HG HE Es)) as Si. cbn [ab_of]. clear Es.
    revert s0 Si H. induction (Z.to_nat n0) as [|k IH]; intros s0 Si H; [discriminate |].
    destruct (geval G (s0 :: rho) c) as [[| [|] | | | | | | | | |]|]; try discriminate; [| injection H as <-; exact Si].
    destruct (geval G (s0 :: rho) b) as [s1|] eqn:E1; [| discriminate]. apply (IH s1); [| exact H].
    eapply (loop_step _ _ (fun a => geval G (a :: rho) b)); [| exact Si | exact E1].
    intros a w w' Sa Hw. eapply Hb; [exact HG | apply esat_cons; [exact Sa | exact HE] | exact Hw].
  - intros a b Ha Hb S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho a) as [x|] eqn:Ea; [| discriminate].
    cbn [ab_of]. eapply Hb; [| exact HE | exact H]. apply Forall2_app; [exact HG | constructor; [exact (Ha _ _ _ _ _ HG HE Ea) | constructor]].
  - intros l n c Hl Hn Hc S E G rho v HG HE H. cbn [geval] in H. destruct (geval G rho l) as [w|] eqn:El; [| discriminate].
    destruct w as [| | | | | | | xs | | |]; try discriminate. pose proof (Hl _ _ _ _ _ HG HE El) as Sl. cbn [ab_of]. cbn zeta. apply join_ok.
    destruct xs as [|x xs]; [left; exact (Hn _ _ _ _ _ HG HE H) | right].
    pose proof (Forall_inv (elt_ok _ _ Sl)) as Fx. pose proof (ltail_ok _ _ _ Sl) as Ft.
    exact (Hc _ _ _ _ _ HG (esat_cons _ _ _ _ Fx (esat_cons _ _ _ _ Ft HE)) H).
  - intros p es Hes S E G rho v HG HE H. rewrite geval_prim in H. destruct (gevals G rho es) as [vs|] eqn:Ev; [| discriminate].
    cbn [ab_of]. exact (aprim_ok p _ vs v (abs_es es Hes _ _ _ _ _ HG HE Ev) H).
  - intros S E G rho v HG HE H. discriminate.
Qed.

(** ** The rewriting *)

(** Keys, compared by structure (those the generator writes). *)
Fixpoint lk_key_eqb (a b : ge) : bool :=
  match a, b with
  | XVar i, XVar j | XGlob i, XGlob j => Nat.eqb i j
  | XConst c, XConst d => GirSimp.gc_eqb c d
  | XProj n i a, XProj m j b => Nat.eqb n m && Nat.eqb i j && lk_key_eqb a b
  | _, _ => false
  end.

Lemma key_eqb_eq : forall a b, lk_key_eqb a b = true -> a = b.
Proof.
  induction a; intros b H; destruct b; try discriminate; cbn [lk_key_eqb] in H.
  - apply Nat.eqb_eq in H. congruence.
  - apply Nat.eqb_eq in H. congruence.
  - apply GirSimp.gc_eqb_eq in H. congruence.
  - apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    apply Nat.eqb_eq in H1, H2. apply IHa in H3. congruence.
Qed.

(** A scan by key: its table, its rows' width, the key. *)
Definition lk_scan (lo hi : ge) : option (nat * nat * ge) :=
  match lo, hi with
  | XLet k (XPrim (PBsearch n false) [XGlob T; XVar 0]), XLet k' (XPrim (PBsearch _ true) [XGlob T'; XVar 0]) =>
      if lk_key_eqb k k' && Nat.eqb T T' then Some (T, n, k) else None
  | _, _ => None
  end.

Lemma scan_of_ok : forall lo hi T n k, lk_scan lo hi = Some (T, n, k) -> exists m,
  lo = XLet k (XPrim (PBsearch n false) [XGlob T; XVar 0]) /\ hi = XLet k (XPrim (PBsearch m true) [XGlob T; XVar 0]).
Proof.
  intros lo hi T n k H. unfold lk_scan in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end.
  injection H as <- <- <-. subst.
  match goal with E : _ && _ = true |- _ => apply andb_true_iff in E as [E1 E2] end.
  apply key_eqb_eq in E1. apply Nat.eqb_eq in E2. subst. eexists. split; reflexivity.
Qed.

(** The loop's body on a part of table [T]: its rows, read from the table
    at the index (local [d]), come from the part (local [d + 2]) at the
    same local; the index has no other use. Two more locals are below the
    loop's own: the part and the key. *)
Definition lk_is_row (T d : nat) (p : prim) (es : list ge) : bool :=
  match p, es with PGet, [XGlob U; XVar j] => Nat.eqb U T && Nat.eqb j d | _, _ => false end.

Fixpoint lk_view (T d : nat) (e : ge) {struct e} : option ge :=
  match e with
  | XVar j => if Nat.eqb j d then None else Some (XVar (if Nat.ltb j (2 + d) then j else 2 + j))
  | XGlob _ | XConst _ | XNil | XBail => Some e
  | XLet a b => match lk_view T d a, lk_view T (1 + d) b with Some a, Some b => Some (XLet a b) | _, _ => None end
  | XWith es b => match all_some (map (lk_view T d) es) with Some es => Some (XWith es b) | None => None end
  | XIf c a b =>
      match lk_view T d c, lk_view T d a, lk_view T d b with Some c, Some a, Some b => Some (XIf c a b) | _, _, _ => None end
  | XTup es => match all_some (map (lk_view T d) es) with Some es => Some (XTup es) | None => None end
  | XProj n i a => match lk_view T d a with Some a => Some (XProj n i a) | None => None end
  | XInl a => match lk_view T d a with Some a => Some (XInl a) | None => None end
  | XInr a => match lk_view T d a with Some a => Some (XInr a) | None => None end
  | XCase a l r =>
      match lk_view T d a, lk_view T (1 + d) l, lk_view T (1 + d) r with Some a, Some l, Some r => Some (XCase a l r) | _, _, _ => None end
  | XCons a b => match lk_view T d a, lk_view T d b with Some a, Some b => Some (XCons a b) | _, _ => None end
  | XFoldR l i b =>
      match lk_view T d l, lk_view T d i, lk_view T (2 + d) b with Some l, Some i, Some b => Some (XFoldR l i b) | _, _, _ => None end
  | XRange lo hi i b =>
      match lk_view T d lo, lk_view T d hi, lk_view T d i, lk_view T (2 + d) b with
      | Some lo, Some hi, Some i, Some b => Some (XRange lo hi i b) | _, _, _, _ => None end
  | XWhile n s c b =>
      match lk_view T d n, lk_view T d s, lk_view T (1 + d) c, lk_view T (1 + d) b with
      | Some n, Some s, Some c, Some b => Some (XWhile n s c b) | _, _, _, _ => None end
  | XGLet a b => match lk_view T d a, lk_view T d b with Some a, Some b => Some (XGLet a b) | _, _ => None end
  | XMatchL l n c =>
      match lk_view T d l, lk_view T d n, lk_view T (2 + d) c with Some l, Some n, Some c => Some (XMatchL l n c) | _, _, _ => None end
  | XPrim p es =>
      if lk_is_row T d p es then Some (XPrim PGet [XVar (2 + d); XVar d])
      else match all_some (map (lk_view T d) es) with Some es => Some (XPrim p es) | None => None end
  end.

Definition ab_is_tab (a : vkind) : bool := match a with KTab true => true | _ => false end.

(** [S]: what the globals are. *)
Fixpoint lk_expr (S : list vkind) (e : ge) {struct e} : ge :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => e
  | XLet a b => XLet (lk_expr S a) (lk_expr S b)
  | XWith es b => XWith (map (lk_expr S) es) (lk_expr S b)
  | XIf c a b => XIf (lk_expr S c) (lk_expr S a) (lk_expr S b)
  | XTup es => XTup (map (lk_expr S) es)
  | XProj n i a => XProj n i (lk_expr S a)
  | XInl a => XInl (lk_expr S a)
  | XInr a => XInr (lk_expr S a)
  | XCase a l r => XCase (lk_expr S a) (lk_expr S l) (lk_expr S r)
  | XCons a b => XCons (lk_expr S a) (lk_expr S b)
  | XFoldR l i b => XFoldR (lk_expr S l) (lk_expr S i) (lk_expr S b)
  | XRange lo hi i b =>
      let i' := lk_expr S i in let b' := lk_expr S b in
      match lk_scan lo hi with
      | Some (T, n, k) =>
          match (if ab_is_tab (nth T S KAny) then lk_view T 0 b' else None) with
          | Some b'' =>
              XLet k (XLet (XPrim (PLookup n) [XGlob T; XVar 0])
                (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (GirFuse.ren (fun j => 2 + j) i') b''))
          | None => XRange lo hi i' b'
          end
      | None => XRange (lk_expr S lo) (lk_expr S hi) i' b'
      end
  | XWhile n s c b => XWhile (lk_expr S n) (lk_expr S s) (lk_expr S c) (lk_expr S b)
  | XGLet a b => XGLet (lk_expr S a) (lk_expr (S ++ [ab_of S [] a]) b)
  | XMatchL l n c => XMatchL (lk_expr S l) (lk_expr S n) (lk_expr S c)
  | XPrim p es => XPrim p (map (lk_expr S) es)
  end.

(** ** The body on a part of the table computes the same *)

Section Loops.
  Variables (G r1 r2 : list gv) (b1 b2 : ge).
  Lemma foldr_go2 : forall vi, (forall x acc, geval G (x :: acc :: r2) b2 = geval G (x :: acc :: r1) b1) ->
    forall xs, foldr_go G r2 b2 vi xs = foldr_go G r1 b1 vi xs.
  Proof.
    intros vi H. induction xs as [|x xs IH]; [reflexivity |]. cbn [foldr_go].
    fold (foldr_go G r2 b2 vi). fold (foldr_go G r1 b1 vi). rewrite IH. destruct (foldr_go G r1 b1 vi xs); [apply H | reflexivity].
  Qed.
  Lemma range_go2 : forall h vi, (forall x acc, geval G (x :: acc :: r2) b2 = geval G (x :: acc :: r1) b1) ->
    forall k, range_go G r2 b2 h vi k = range_go G r1 b1 h vi k.
  Proof.
    intros h vi H. induction k as [|k IH]; [reflexivity |]. cbn [range_go].
    fold (range_go G r2 b2 h vi). fold (range_go G r1 b1 h vi). rewrite IH. destruct (range_go G r1 b1 h vi k); [apply H | reflexivity].
  Qed.
  Lemma while2 : forall n1 n2 s1 s2 c1 c2, geval G r2 n2 = geval G r1 n1 -> geval G r2 s2 = geval G r1 s1 ->
    (forall x, geval G (x :: r2) c2 = geval G (x :: r1) c1) -> (forall x, geval G (x :: r2) b2 = geval G (x :: r1) b1) ->
    geval G r2 (XWhile n2 s2 c2 b2) = geval G r1 (XWhile n1 s1 c1 b1).
  Proof.
    intros n1 n2 s1 s2 c1 c2 Hn Hs Hc Hb. cbn [geval]. rewrite Hn, Hs.
    destruct (geval G r1 n1) as [wn|]; [| reflexivity]. destruct wn as [| | z | | | | | | | |]; try reflexivity.
    destruct (geval G r1 s1) as [w|]; [| reflexivity].
    clear Hs. revert w. induction (Z.to_nat z) as [|k IH]; intros w; [reflexivity |].
    rewrite Hc, Hb. destruct (geval G (w :: r1) c1) as [t|]; [| reflexivity].
    destruct t as [| q | | | | | | | | |]; try reflexivity. destruct q; [| reflexivity].
    destruct (geval G (w :: r1) b1) as [w'|]; [apply IH | reflexivity].
  Qed.
End Loops.

Section View.
  Variables (T : nat) (tg j1 j2 acc vw kv : gv) (r : list gv).
  Hypothesis Hget : prim_sem PGet [vw; j2] = prim_sem PGet [tg; j1].

  Definition view_spec (e : ge) : Prop := forall d e' pre G, lk_view T d e = Some e' -> length pre = d -> nth_error G T = Some tg ->
    geval G (pre ++ j2 :: acc :: vw :: kv :: r) e' = geval G (pre ++ j1 :: acc :: r) e.

  Lemma view_es : forall es, Forall view_spec es -> forall d es' pre G, all_some (map (lk_view T d) es) = Some es' ->
    length pre = d -> nth_error G T = Some tg ->
    gevals G (pre ++ j2 :: acc :: vw :: kv :: r) es' = gevals G (pre ++ j1 :: acc :: r) es.
  Proof.
    intros es H. induction H as [|e es He Hes IH]; intros d es' pre G H Hd HT; cbn [map all_some] in H.
    - injection H as <-. reflexivity.
    - destruct (lk_view T d e) as [e'|] eqn:E; [| discriminate]. destruct (all_some _) as [es2|] eqn:Es; [| discriminate]. injection H as <-.
      cbn [gevals]. rewrite (He d e' pre G E Hd HT), (IH d es2 pre G Es Hd HT). reflexivity.
  Qed.

  Ltac sub1 := match goal with H : match lk_view T ?d ?e with _ => _ end = Some _ |- _ => let E := fresh "V" in destruct (lk_view T d e) eqn:E; [| discriminate H] end.

  Theorem view_ok : forall e, view_spec e.
  Proof.
    apply GirWasmFrag.ge_ind'; unfold view_spec.
    - intros i d e' pre G H Hd HT. cbn [lk_view] in H. destruct (Nat.eqb_spec i d) as [|NE]; [discriminate |]. injection H as <-. subst d.
      destruct (Nat.ltb_spec i (S (S (length pre)))) as [L|L]; cbn [geval].
      + destruct (Nat.lt_ge_cases i (length pre)) as [L2|L2]; [rewrite !nth_error_app1 by exact L2; reflexivity |].
        assert (i = length pre + 1) by lia. subst i. rewrite !nth_error_app2 by lia.
        replace (length pre + 1 - length pre) with 1 by lia. reflexivity.
      + rewrite !nth_error_app2 by lia. assert (Q : exists q, i = length pre + 2 + q) by (exists (i - length pre - 2); lia).
        destruct Q as [q ->]. replace (S (S (length pre + 2 + q)) - length pre) with (4 + q) by lia.
        replace (length pre + 2 + q - length pre) with (2 + q) by lia. reflexivity.
    - intros i d e' pre G H Hd HT. injection H as <-. reflexivity.
    - intros c d e' pre G H Hd HT. injection H as <-. reflexivity.
    - intros a b Ha Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval].
      rewrite (Ha _ _ pre G V Hd HT). destruct (geval G (pre ++ j1 :: acc :: r) a) as [x|]; [| reflexivity].
      exact (Hb _ _ (x :: pre) G V0 ltac:(cbn; lia) HT).
    - intros es b Hes _ d e' pre G H Hd HT. cbn [lk_view] in H. destruct (all_some _) as [es'|] eqn:Es; [| discriminate]. injection H as <-.
      rewrite !geval_with, (view_es es Hes d es' pre G Es Hd HT). reflexivity.
    - intros c a b Hc Ha Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval].
      rewrite (Hc _ _ pre G V Hd HT), (Ha _ _ pre G V0 Hd HT), (Hb _ _ pre G V1 Hd HT). reflexivity.
    - intros es Hes d e' pre G H Hd HT. cbn [lk_view] in H. destruct (all_some _) as [es'|] eqn:Es; [| discriminate]. injection H as <-.
      rewrite !geval_tup, (view_es es Hes d es' pre G Es Hd HT). reflexivity.
    - intros n i a Ha d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval]. rewrite (Ha _ _ pre G V Hd HT). reflexivity.
    - intros a Ha d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval]. rewrite (Ha _ _ pre G V Hd HT). reflexivity.
    - intros a Ha d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval]. rewrite (Ha _ _ pre G V Hd HT). reflexivity.
    - intros a l q Ha Hl Hr d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval]. rewrite (Ha _ _ pre G V Hd HT).
      destruct (geval G (pre ++ j1 :: acc :: r) a) as [x|]; [| reflexivity]. destruct x; try reflexivity.
      + exact (Hl _ _ (x :: pre) G V0 ltac:(cbn; lia) HT).
      + exact (Hr _ _ (x :: pre) G V1 ltac:(cbn; lia) HT).
    - intros d e' pre G H Hd HT. injection H as <-. reflexivity.
    - intros a b Ha Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval].
      rewrite (Ha _ _ pre G V Hd HT), (Hb _ _ pre G V0 Hd HT). reflexivity.
    - intros l i b Hl Hi Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. rewrite !geval_foldr.
      rewrite (Hl _ _ pre G V Hd HT), (Hi _ _ pre G V0 Hd HT). destruct (geval G _ l) as [w|]; [| reflexivity]. destruct w; try reflexivity.
      destruct (geval G _ i); [| reflexivity]. apply foldr_go2. intros x a. exact (Hb _ _ (x :: a :: pre) G V1 ltac:(cbn; lia) HT).
    - intros lo hi i b Hlo Hhi Hi Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. rewrite !geval_range.
      rewrite (Hlo _ _ pre G V Hd HT), (Hhi _ _ pre G V0 Hd HT), (Hi _ _ pre G V1 Hd HT).
      destruct (geval G _ lo) as [w|]; [| reflexivity]. destruct w; try reflexivity.
      destruct (geval G _ hi) as [w|]; [| reflexivity]. destruct w; try reflexivity.
      destruct (geval G _ i); [| reflexivity]. apply range_go2. intros x a. exact (Hb _ _ (x :: a :: pre) G V2 ltac:(cbn; lia) HT).
    - intros n s c b Hn Hs Hc Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. apply while2.
      + exact (Hn _ _ pre G V Hd HT).
      + exact (Hs _ _ pre G V0 Hd HT).
      + intros x. exact (Hc _ _ (x :: pre) G V1 ltac:(cbn; lia) HT).
      + intros x. exact (Hb _ _ (x :: pre) G V2 ltac:(cbn; lia) HT).
    - intros a b Ha Hb d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval]. rewrite (Ha _ _ pre G V Hd HT).
      destruct (geval G (pre ++ j1 :: acc :: r) a) as [x|]; [| reflexivity]. apply (Hb _ _ pre _ V0 Hd).
      rewrite nth_error_app1; [exact HT | apply nth_error_Some; congruence].
    - intros l n c Hl Hn Hc d e' pre G H Hd HT. cbn [lk_view] in H. repeat sub1. injection H as <-. cbn [geval].
      rewrite (Hl _ _ pre G V Hd HT), (Hn _ _ pre G V0 Hd HT). destruct (geval G (pre ++ j1 :: acc :: r) l) as [w|]; [| reflexivity].
      destruct w as [| | | | | | | xs | | |]; try reflexivity. destruct xs as [|x xs]; [reflexivity |].
      exact (Hc _ _ (x :: GL xs :: pre) G V1 ltac:(cbn; lia) HT).
    - intros p es Hes d e' pre G H Hd HT. cbn [lk_view] in H. destruct (lk_is_row T d p es) eqn:R.
      + injection H as <-. unfold lk_is_row in R. destruct p; try discriminate. destruct es as [|e1 [|e2 [|? ?]]]; try discriminate;
          destruct e1; try discriminate; try (destruct e2; discriminate). destruct e2; try discriminate.
        apply andb_true_iff in R as [R1 R2]. apply Nat.eqb_eq in R1, R2. subst i i0 d.
        rewrite !geval_prim. cbn [gevals geval]. rewrite HT, !nth_error_app2 by lia.
        replace (S (S (length pre)) - length pre) with 2 by lia. rewrite Nat.sub_diag. cbn [nth_error]. exact Hget.
      + destruct (all_some _) as [es'|] eqn:Es; [| discriminate]. injection H as <-.
        rewrite !geval_prim, (view_es es Hes d es' pre G Es Hd HT). reflexivity.
    - intros d e' pre G H Hd HT. injection H as <-. reflexivity.
  Qed.
End View.

(** ** On a sorted table the two searches bound the lookup's rows *)

Lemma below_back : forall u k x y, good_row x -> good_row y -> nlt x y -> first_below u k y = true -> first_below u k x = true.
Proof.
  intros u k x y [l1 [v1 [-> D1]]] [l2 [v2 [-> D2]]] L H. unfold nlt in L. rewrite (row_cmp_dec _ _ _ _ D1 D2) in L.
  destruct l1 as [|a l1]; [reflexivity |]. destruct l2 as [|b l2].
  { unfold decs in D2. cbn in D2. injection D2 as <-. destruct v1; discriminate. }
  unfold decs in D1, D2. cbn [map all_some] in D1, D2.
  destruct (dec a) as [va|] eqn:Ea; [| discriminate]. destruct (all_some (map dec l1)) as [w1|]; [| discriminate]. injection D1 as <-.
  destruct (dec b) as [vb|] eqn:Eb; [| discriminate]. destruct (all_some (map dec l2)) as [w2|]; [| discriminate]. injection D2 as <-.
  cbn [first_below] in *. rewrite Ea. rewrite Eb in H. destruct (dec k) as [vk|]; [| discriminate].
  assert (Le : value_cmp va vb <> Gt) by (cbn [vals_cmp] in L; destruct (value_cmp va vb); congruence).
  destruct (value_cmp vb vk) eqn:C; try discriminate.
  - subst u. assert (value_cmp va vk <> Gt) by (eapply value_cmp_le_trans; [exact Le | congruence]). destruct (value_cmp va vk); congruence.
  - rewrite (value_cmp_le_lt va vb vk Le C). reflexivity.
Qed.

Lemma parted_sorted : forall u k t, srows t -> parted (first_below u k) t = true.
Proof.
  intros u k t [G S]. induction t as [|x t IH]; [reflexivity |]. inversion G as [|? ? Gx Gt]; subst. inversion S as [|? ? St Fx]; subst.
  cbn [parted]. destruct (first_below u k x) eqn:E; [exact (IH Gt St) |].
  apply forallb_forall. intros y Hy. apply negb_true_iff. destruct (first_below u k y) eqn:Ey; [| reflexivity].
  rewrite Forall_forall in Gt, Fx. rewrite (below_back u k x y Gx (Gt y Hy) (Fx y Hy) Ey) in E. discriminate.
Qed.

Lemma gbs_count : forall p t, parted p t = true -> forall f lo hi, lo <= count p t <= hi -> hi <= length t ->
  (Z.of_nat (hi - lo) < 2 ^ Z.of_nat f)%Z -> gbs (S f) p t lo hi = Some (count p t).
Proof.
  intros p t H. induction f as [|f IH]; intros lo hi Hc Hh Hf.
  - change (2 ^ Z.of_nat 0)%Z with 1%Z in Hf. cbn [gbs]. replace (Nat.ltb lo hi) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia.
  - change (gbs (S (S f)) p t lo hi) with
      (if Nat.ltb lo hi then
         let m := Nat.div2 (lo + hi) in
         match nth_error t m with Some x => if p x then gbs (S f) p t (S m) hi else gbs (S f) p t lo m | None => None end
       else Some lo).
    destruct (Nat.ltb_spec lo hi) as [L|L]; [| f_equal; lia]. cbn zeta. pose proof (div2_le (lo + hi)) as D.
    destruct (nth_error t (Nat.div2 (lo + hi))) as [x|] eqn:E; [| apply nth_error_None in E; lia].
    pose proof (parted_nth p t H _ _ E) as Hx.
    assert (P : (2 ^ Z.of_nat (S f) = 2 * 2 ^ Z.of_nat f)%Z) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
    destruct (p x); [assert (Nat.div2 (lo + hi) < count p t) by (apply Hx; reflexivity) | assert (~ Nat.div2 (lo + hi) < count p t) by (intros Z; apply Hx in Z; discriminate)];
      apply IH; lia.
Qed.

Lemma bs_is : forall u k t, srows t -> in_range (Z.of_nat (length t)) = true ->
  bs_result (gbs bs_fuel (first_below u k) t 0 (length t)) = Some (GI (Z.of_nat (count (first_below u k) t))).
Proof.
  intros u k t S R. pose proof (count_le (first_below u k) t) as C. rewrite bs_fuel_eq.
  unfold in_range, int_min, int_max in R. apply andb_true_iff in R as [R1 R2]. apply Z.leb_le in R1, R2.
  rewrite (gbs_count _ _ (parted_sorted u k t S) 63 0 (length t)) by first [lia | change (Z.of_nat 63) with 63%Z; lia].
  unfold bs_result. replace (in_range _) with true; [reflexivity |].
  symmetry. unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Lemma scan_ok : forall G rho T tg n m k i b b' v, nth_error G T = Some tg -> sat (KTab true) tg -> lk_view T 0 b = Some b' ->
  geval G rho (XLet k (XLet (XPrim (PLookup n) [XGlob T; XVar 0])
    (XRange (XConst (GI 0)) (XPrim PLen [XVar 0]) (GirFuse.ren (fun j => 2 + j) i) b'))) = Some v ->
  geval G rho (XRange (XLet k (XPrim (PBsearch n false) [XGlob T; XVar 0])) (XLet k (XPrim (PBsearch m true) [XGlob T; XVar 0])) i b) = Some v.
Proof.
  intros G rho T tg n m k i b b' v HT [t [Et [_ Hs]]] Hv H. specialize (Hs eq_refl).
  rewrite geval_range. cbn [geval] in H |- *. destruct (geval G rho k) as [kv|]; [| discriminate].
  cbn [nth_error] in H |- *. rewrite HT in *. rewrite prim_lookup, Et in H. rewrite !prim_bsearch, Et.
  destruct (in_range (Z.of_nat (length t))) eqn:R; [| discriminate].
  rewrite (bs_is false kv t Hs R), (bs_is true kv t Hs R).
  assert (Ok : lookup_ok kv t = true) by (unfold lookup_ok; rewrite !parted_sorted by exact Hs; reflexivity).
  rewrite (lookup_rows_filter kv t Ok) in H. destruct (lookup_window kv t Ok) as [Hab W]. cbn zeta in Hab, W. rewrite W in H. clear W.
  pose proof (count_le (first_below true kv) t) as Hb.
  set (a := count (first_below false kv) t) in *. set (e := count (first_below true kv) t) in *. clearbody a e.
  set (L := firstn (e - a) (skipn a t)) in *.
  assert (Ln : length L = e - a) by (unfold L; rewrite length_firstn, length_skipn; lia).
  cbn [prim_sem] in H. destruct (in_range (Z.of_nat (length L))); [| discriminate].
  rewrite (GirFuse.geval_ren i (fun j => 2 + j) G rho (GA L :: kv :: rho)) in H by (intros j _; reflexivity).
  destruct (geval G rho i) as [vi|]; [| discriminate].
  change ((fix go (k0 : nat) : option gv := match k0 with
    | 0 => Some vi
    | Datatypes.S k' => match go k' with
      | Some acc => geval G (GI (Z.of_nat (length L) - Z.of_nat (Datatypes.S k')) :: acc :: GA L :: kv :: rho) b' | None => None end end)
    (Z.to_nat (Z.of_nat (length L) - 0))) with
    (range_go G (GA L :: kv :: rho) b' (Z.of_nat (length L)) vi (Z.to_nat (Z.of_nat (length L) - 0))) in H.
  assert (Go : forall c, c <= length L ->
    range_go G (GA L :: kv :: rho) b' (Z.of_nat (length L)) vi c = range_go G rho b (Z.of_nat e) vi c).
  { induction c as [|c IH]; intros Hc; [reflexivity |]. cbn [range_go].
    fold (range_go G (GA L :: kv :: rho) b' (Z.of_nat (length L)) vi). fold (range_go G rho b (Z.of_nat e) vi).
    rewrite IH by lia. destruct (range_go G rho b (Z.of_nat e) vi c) as [acc|]; [| reflexivity].
    refine (view_ok T tg _ _ acc (GA L) kv rho _ b 0 b' [] G Hv eq_refl HT).
    assert (Z1 : (0 <=? Z.of_nat (length L) - Z.of_nat (S c))%Z = true) by (apply Z.leb_le; lia).
    assert (Z2 : (0 <=? Z.of_nat e - Z.of_nat (S c))%Z = true) by (apply Z.leb_le; lia).
    assert (N : nth_error L (Z.to_nat (Z.of_nat (length L) - Z.of_nat (S c))) = nth_error t (Z.to_nat (Z.of_nat e - Z.of_nat (S c)))).
    { unfold L at 1. rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite nth_error_skipn. f_equal. lia. }
    destruct tg; try discriminate; cbn [tab_rows] in Et; injection Et as ->; cbn [prim_sem]; rewrite Z1, Z2; exact N. }
  rewrite Go in H by lia. replace (Z.to_nat (Z.of_nat e - Z.of_nat a)) with (Z.to_nat (Z.of_nat (length L) - 0)) by lia. exact H.
Qed.

(** ** The rewritten expression computes the original's value *)

Definition lk_spec (e : ge) : Prop :=
  forall S G rho v, Forall2 sat S G -> geval G rho (lk_expr S e) = Some v -> geval G rho e = Some v.

Lemma lk_es : forall es, Forall lk_spec es -> forall S G rho vs, Forall2 sat S G ->
  gevals G rho (map (lk_expr S) es) = Some vs -> gevals G rho es = Some vs.
Proof.
  intros es H. induction H as [|e es He Hes IH]; intros S G rho vs HG Hv; [exact Hv |]. cbn [map gevals] in *.
  destruct (geval G rho (lk_expr S e)) as [v|] eqn:E; [| discriminate]. destruct (gevals G rho (map (lk_expr S) es)) as [ws|] eqn:Es; [| discriminate].
  rewrite (He _ _ _ _ HG E), (IH _ _ _ _ HG Es). exact Hv.
Qed.

Lemma range_mono : forall G rho b b' h vi, (forall x acc v, geval G (x :: acc :: rho) b' = Some v -> geval G (x :: acc :: rho) b = Some v) ->
  forall k v, range_go G rho b' h vi k = Some v -> range_go G rho b h vi k = Some v.
Proof.
  intros G rho b b' h vi Hb. induction k as [|k IH]; intros v H; [exact H |]. cbn [range_go] in *.
  fold (range_go G rho b h vi). fold (range_go G rho b' h vi) in H. destruct (range_go G rho b' h vi k) as [acc|] eqn:E; [| discriminate].
  rewrite (IH acc eq_refl). exact (Hb _ _ _ H).
Qed.

Ltac take := match goal with H : match geval ?G ?r (lk_expr ?S ?e) with _ => _ end = Some _ |- _ =>
  let E := fresh "E" in destruct (geval G r (lk_expr S e)) eqn:E; [| discriminate H] end.
Ltac use IH := match goal with HG : Forall2 sat ?S ?G, E : geval ?G ?r (lk_expr ?S ?e) = Some _ |- context [geval ?G ?r ?e] => rewrite (IH _ _ _ _ HG E) end.

Theorem lk_ok : forall e, lk_spec e.
Proof.
  apply GirWasmFrag.ge_ind'; unfold lk_spec.
  - intros i S G rho v HG H. exact H.
  - intros i S G rho v HG H. exact H.
  - intros c S G rho v HG H. exact H.
  - intros a b Ha Hb S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha. exact (Hb _ _ _ _ HG H).
  - intros es b Hes Hb S G rho v HG H. cbn [lk_expr] in H. rewrite geval_with in *.
    destruct (gevals G rho (map (lk_expr S) es)) as [vs|] eqn:E; [| discriminate]. rewrite (lk_es es Hes _ _ _ _ HG E). exact (Hb _ _ _ _ HG H).
  - intros c a b Hc Ha Hb S G rho v HG H. cbn [lk_expr geval] in *. take. use Hc.
    destruct g as [| [|] | | | | | | | | |]; try discriminate; [exact (Ha _ _ _ _ HG H) | exact (Hb _ _ _ _ HG H)].
  - intros es Hes S G rho v HG H. cbn [lk_expr] in H. rewrite geval_tup in *.
    destruct (gevals G rho (map (lk_expr S) es)) as [vs|] eqn:E; [| discriminate]. rewrite (lk_es es Hes _ _ _ _ HG E). exact H.
  - intros n i a Ha S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha. exact H.
  - intros a Ha S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha. exact H.
  - intros a Ha S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha. exact H.
  - intros a l r Ha Hl Hr S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha.
    destruct g; try discriminate; [exact (Hl _ _ _ _ HG H) | exact (Hr _ _ _ _ HG H)].
  - intros S G rho v HG H. exact H.
  - intros a b Ha Hb S G rho v HG H. cbn [lk_expr geval] in *. take. use Ha. take. use Hb. exact H.
  - intros l i b Hl Hi Hb S G rho v HG H. cbn [lk_expr] in H. rewrite geval_foldr in *. take. use Hl. destruct g; try discriminate. take. use Hi.
    clear E E0. revert v H. induction l0 as [|x xs IH]; intros v H; [exact H |]. cbn [foldr_go] in *.
    fold (foldr_go G rho (lk_expr S b) g) in H. fold (foldr_go G rho b g). destruct (foldr_go G rho (lk_expr S b) g xs) as [acc|]; [| discriminate].
    rewrite (IH acc eq_refl). exact (Hb _ _ _ _ HG H).
  - intros lo hi i b Hlo Hhi Hi Hb S G rho v HG H. cbn [lk_expr] in H. cbn zeta in H.
    assert (Body : forall x acc w, geval G (x :: acc :: rho) (lk_expr S b) = Some w -> geval G (x :: acc :: rho) b = Some w)
      by (intros x acc w; exact (Hb _ _ _ _ HG)).
    assert (Same : forall w, geval G rho (XRange lo hi (lk_expr S i) (lk_expr S b)) = Some w -> geval G rho (XRange lo hi i b) = Some w).
    { intros w Hw. rewrite geval_range in *. destruct (geval G rho lo) as [[]|]; try discriminate. destruct (geval G rho hi) as [[]|]; try discriminate.
      take. use Hi. exact (range_mono _ _ _ _ _ _ Body _ _ Hw). }
    destruct (lk_scan lo hi) as [[[T n] k]|] eqn:Sc.
    + destruct (ab_is_tab (nth T S KAny)) eqn:It; [| exact (Same v H)]. destruct (lk_view T 0 (lk_expr S b)) as [b'|] eqn:V; [| exact (Same v H)].
      apply scan_of_ok in Sc as [m [-> ->]]. apply Same.
      assert (HT : exists tg, nth_error G T = Some tg /\ sat (KTab true) tg).
      { destruct (nth_error G T) as [tg|] eqn:E.
        - exists tg. split; [reflexivity |]. pose proof (esat_all _ _ HG T tg E) as St. destruct (nth T S KAny) as [| | | | | | [|] |]; try discriminate. exact St.
        - exfalso. apply nth_error_None in E. rewrite <- (Forall2_length HG) in E. rewrite nth_overflow in It by exact E. discriminate. }
      destruct HT as [tg [HT St]]. exact (scan_ok G rho T tg n m k (lk_expr S i) (lk_expr S b) b' v HT St V H).
    + rewrite geval_range in *. take. use Hlo. destruct g; try discriminate. take. use Hhi. destruct g; try discriminate. take. use Hi.
      exact (range_mono _ _ _ _ _ _ Body _ _ H).
  - intros n s c b Hn Hs Hc Hb S G rho v HG H. cbn [lk_expr geval] in *. take. use Hn. destruct g; try discriminate. take. use Hs.
    clear E E0. revert g H. induction (Z.to_nat n0) as [|k IH]; intros g H; [discriminate |].
    destruct (geval G (g :: rho) (lk_expr S c)) as [t|] eqn:Ec; [| discriminate]. rewrite (Hc _ _ _ _ HG Ec).
    destruct t as [| [|] | | | | | | | | |]; try discriminate; [| exact H].
    destruct (geval G (g :: rho) (lk_expr S b)) as [g'|] eqn:Eb; [| discriminate]. rewrite (Hb _ _ _ _ HG Eb). exact (IH g' H).
  - intros a b Ha Hb S G rho v HG H. cbn [lk_expr geval] in *. take. pose proof (Ha _ _ _ _ HG E) as Ea. rewrite Ea.
    eapply Hb; [| exact H]. apply Forall2_app; [exact HG | constructor; [| constructor]].
    exact (abs_ok a S [] G rho g HG (esat_nil rho) Ea).
  - intros l n c Hl Hn Hc S G rho v HG H. cbn [lk_expr geval] in *. take. use Hl. destruct g as [| | | | | | | xs | | |]; try discriminate.
    destruct xs; [exact (Hn _ _ _ _ HG H) | exact (Hc _ _ _ _ HG H)].
  - intros p es Hes S G rho v HG H. cbn [lk_expr] in H. rewrite geval_prim in *.
    destruct (gevals G rho (map (lk_expr S) es)) as [vs|] eqn:E; [| discriminate]. rewrite (lk_es es Hes _ _ _ _ HG E). exact H.
  - intros S G rho v HG H. exact H.
Qed.

(** ** Programs *)

(** What a program's globals are, from its inputs'. *)
Fixpoint ab_defs (S : list vkind) (ds : list ge) : list vkind :=
  match ds with [] => S | d :: ds' => ab_defs (S ++ [ab_of S [] d]) ds' end.

Fixpoint lk_defs (S : list vkind) (ds : list ge) : list ge :=
  match ds with [] => [] | d :: ds' => lk_expr S d :: lk_defs (S ++ [ab_of S [] d]) ds' end.

Definition lk_prog (S : list vkind) (p : gprog) : gprog :=
  mk_gprog (lk_defs S (gp_defs p)) (lk_expr (ab_defs S (gp_defs p)) (gp_main p)).

Lemma adefs_ok : forall ds S G G', Forall2 sat S G -> run_defs G ds = Some G' -> Forall2 sat (ab_defs S ds) G'.
Proof.
  induction ds as [|d ds IH]; intros S G G' HG H; cbn [run_defs ab_defs] in *; [injection H as <-; exact HG |].
  destruct (geval G [] d) as [v|] eqn:E; [| discriminate]. eapply IH; [| exact H].
  apply Forall2_app; [exact HG | constructor; [exact (abs_ok d S [] G [] v HG (esat_nil _) E) | constructor]].
Qed.

Lemma lk_defs_ok : forall ds S G G', Forall2 sat S G -> run_defs G (lk_defs S ds) = Some G' -> run_defs G ds = Some G'.
Proof.
  induction ds as [|d ds IH]; intros S G G' HG H; cbn [run_defs lk_defs] in *; [exact H |].
  destruct (geval G [] (lk_expr S d)) as [v|] eqn:E; [| discriminate]. pose proof (lk_ok d S G [] v HG E) as Ed. rewrite Ed.
  eapply IH; [| exact H].
  apply Forall2_app; [exact HG | constructor; [exact (abs_ok d S [] G [] v HG (esat_nil _) Ed) | constructor]].
Qed.

Theorem lk_prog_ok : forall S p inputs v, Forall2 sat S inputs ->
  run_prog (lk_prog S p) inputs = Some v -> run_prog p inputs = Some v.
Proof.
  intros S p inputs v HG H. unfold run_prog, lk_prog in *. cbn [gp_defs gp_main] in H.
  destruct (run_defs inputs (lk_defs S (gp_defs p))) as [G|] eqn:E; [| discriminate].
  pose proof (lk_defs_ok _ _ _ _ HG E) as Ed. rewrite Ed. exact (lk_ok _ _ _ _ _ (adefs_ok _ _ _ _ HG Ed) H).
Qed.

(** A program's results, one by one. *)
Fixpoint ab_outs (S : list vkind) (e : ge) : option (list vkind) :=
  match e with
  | XTup es => Some (map (ab_of S []) es)
  | XGLet a b => ab_outs (S ++ [ab_of S [] a]) b
  | _ => None
  end.

Lemma outs_ok : forall e S G v l, Forall2 sat S G -> ab_outs S e = Some l -> geval G [] e = Some v ->
  exists vs, v = GT vs /\ Forall2 sat l vs.
Proof.
  induction e; intros S G v l HG Ho H; try discriminate; cbn [ab_outs] in Ho.
  - injection Ho as <-. rewrite geval_tup in H. destruct (gevals G [] es) as [vs|] eqn:E; [| discriminate]. injection H as <-.
    exists vs. split; [reflexivity |]. eapply abs_es; [apply Forall_forall; intros x _; apply abs_ok | exact HG | apply esat_nil | exact E].
  - cbn [geval] in H. destruct (geval G [] e1) as [x|] eqn:E; [| discriminate]. eapply IHe2; [| exact Ho | exact H].
    apply Forall2_app; [exact HG | constructor; [exact (abs_ok e1 S [] G [] x HG (esat_nil _) E) | constructor]].
Qed.

(** ** Carried tables: what they are on every tick *)

Definition ab_prog_outs (S : list vkind) (p : gprog) : option (list vkind) := ab_outs (ab_defs S (gp_defs p)) (gp_main p).

(** A step's inputs: [nr] relations' rows, then the carried tables. *)
Definition ab_ins (nr : nat) (flags : list vkind) : list vkind := repeat KRaw nr ++ flags.

Definition ab_nexts (nr : nat) (flags : list vkind) (step : gprog) : option (list vkind) :=
  match ab_prog_outs (ab_ins nr flags) step with Some l => Some (skipn (length l - length flags) l) | None => None end.

Definition ab_fits (a b : list vkind) : bool :=
  Nat.eqb (length a) (length b) && forallb (fun p => ab_le (fst p) (snd p)) (combine a b).

Definition ab_closed (nr : nat) (flags : list vkind) (step : gprog) : bool :=
  match ab_nexts nr flags step with Some nx => ab_fits nx flags | None => false end.

Definition ab_weaken (p : vkind * vkind) : vkind :=
  let (f, n) := p in if ab_le n f then f else if ab_le n (KTab false) && ab_le f (KTab false) then KTab false else KAny.

Fixpoint ab_settle (fuel nr : nat) (flags : list vkind) (step : gprog) : list vkind :=
  match fuel with
  | O => flags
  | S fuel' =>
      if ab_closed nr flags step then flags else
      match ab_nexts nr flags step with Some nx => ab_settle fuel' nr (map ab_weaken (combine flags nx)) step | None => flags end
  end.

(** What the carried tables are: as the load leaves them, and weaker until
    a step keeps them so. *)
Definition lk_flags (nr ns : nat) (load step : gprog) : option (list vkind) :=
  match ab_prog_outs (repeat KRaw ns) load with
  | Some l =>
      let flags := ab_settle (S (2 * ns)) nr l step in
      if Nat.eqb (length flags) ns && ab_fits l flags && ab_closed nr flags step then Some flags else None
  | None => None
  end.

Definition lk_step (nr ns : nat) (load step : gprog) : gprog :=
  match lk_flags nr ns load step with Some flags => lk_prog (ab_ins nr flags) step | None => step end.

Definition kept (nr ns : nat) (load step : gprog) (tabs : list gv) : Prop :=
  match lk_flags nr ns load step with Some flags => Forall2 sat flags tabs | None => True end.

Lemma fits_ok : forall a b vs, ab_fits a b = true -> Forall2 sat a vs -> Forall2 sat b vs.
Proof.
  intros a b vs H Ha. unfold ab_fits in H. apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1.
  revert b H1 H2. induction Ha as [|x v a vs Hx Ha IH]; intros [|y b] H1 H2; try discriminate; [constructor |].
  cbn [combine forallb fst snd] in H2. apply andb_true_iff in H2 as [H2 H3]. constructor; [exact (le_ok _ _ _ H2 Hx) | apply IH; [now injection H1 | exact H3]].
Qed.

Lemma Forall2_skipn : forall (A B : Type) (P : A -> B -> Prop) n l m, Forall2 P l m -> Forall2 P (skipn n l) (skipn n m).
Proof. intros A B P. induction n as [|n IH]; intros l m H; [exact H |]. destruct H; [constructor | exact (IH _ _ H0)]. Qed.

Lemma ins_ok : forall nr flags raws tabs, length raws = nr -> Forall (sat KRaw) raws -> Forall2 sat flags tabs ->
  Forall2 sat (ab_ins nr flags) (raws ++ tabs).
Proof.
  intros nr flags raws tabs <- Hr Ht. unfold ab_ins. apply Forall2_app; [| exact Ht].
  induction Hr as [|r raws Hx Hr IH]; [constructor | constructor; [exact Hx | exact IH]].
Qed.

Theorem closed_ok : forall nr flags step raws tabs v, ab_closed nr flags step = true ->
  length raws = nr -> Forall (sat KRaw) raws -> Forall2 sat flags tabs -> run_prog step (raws ++ tabs) = Some v ->
  exists res, v = GT res /\ Forall2 sat flags (skipn (length res - length tabs) res).
Proof.
  intros nr flags step raws tabs v Hc Hn Hr Ht H. unfold ab_closed, ab_nexts, ab_prog_outs in Hc. unfold run_prog in H.
  destruct (run_defs (raws ++ tabs) (gp_defs step)) as [G|] eqn:E; [| discriminate].
  pose proof (adefs_ok _ _ _ _ (ins_ok _ _ _ _ Hn Hr Ht) E) as HG.
  destruct (ab_outs _ (gp_main step)) as [l|] eqn:O; [| discriminate]. destruct (outs_ok _ _ _ _ _ HG O H) as [res [-> Hres]].
  exists res. split; [reflexivity |]. apply (fits_ok _ _ _ Hc). rewrite <- (Forall2_length Hres), <- (Forall2_length Ht).
  apply Forall2_skipn. exact Hres.
Qed.

(** The rewritten step: the original's results, and tables kept as they are. *)
Theorem lk_step_ok : forall nr ns load step raws tabs v, length raws = nr -> Forall (sat KRaw) raws -> kept nr ns load step tabs ->
  run_prog (lk_step nr ns load step) (raws ++ tabs) = Some v ->
  run_prog step (raws ++ tabs) = Some v /\
  forall res, v = GT res -> kept nr ns load step (skipn (length res - length tabs) res).
Proof.
  intros nr ns load step raws tabs v Hn Hr Hk H. unfold kept, lk_step in *. destruct (lk_flags nr ns load step) as [flags|] eqn:F; [| split; [exact H | auto]].
  pose proof (lk_prog_ok _ _ _ _ (ins_ok _ _ _ _ Hn Hr Hk) H) as Hs. split; [exact Hs |]. intros res ->.
  unfold lk_flags in F. destruct (ab_prog_outs (repeat KRaw ns) load); [| discriminate]. cbn zeta in F.
  destruct (_ && ab_closed nr _ step) eqn:C; [| discriminate]. injection F as <-. apply andb_true_iff in C as [_ C].
  destruct (closed_ok _ _ _ _ _ _ C Hn Hr Hk Hs) as [res' [Er Hres]]. injection Er as <-. exact Hres.
Qed.

Theorem lk_load_ok : forall nr ns load step raws tabs, length raws = ns -> Forall (sat KRaw) raws ->
  run_prog load raws = Some (GT tabs) -> kept nr ns load step tabs.
Proof.
  intros nr ns load step raws tabs Hn Hr H. unfold kept, lk_flags. destruct (ab_prog_outs (repeat KRaw ns) load) as [l|] eqn:O; [| exact I].
  cbn zeta. destruct (_ && ab_closed nr _ step) eqn:C; [| exact I]. apply andb_true_iff in C as [C _]. apply andb_true_iff in C as [_ C].
  apply (fits_ok _ _ _ C). unfold ab_prog_outs in O. unfold run_prog in H. destruct (run_defs raws (gp_defs load)) as [G|] eqn:E; [| discriminate].
  assert (H0 : Forall2 sat (repeat KRaw ns) raws).
  { pose proof (ins_ok ns [] raws [] Hn Hr (Forall2_nil _)) as Z. unfold ab_ins in Z. rewrite !app_nil_r in Z. exact Z. }
  destruct (outs_ok _ _ _ _ _ (adefs_ok _ _ _ _ H0 E) O H) as [vs [Ev Hvs]]. injection Ev as <-. exact Hvs.
Qed.

(** ** On facts: a state loaded, then any ticks *)

Lemma take_rel_ok : forall r d, StronglySorted flt d ->
  StronglySorted rlt (fst (take_rel r d)) /\ StronglySorted flt (snd (take_rel r d)) /\
  (forall vs, In vs (fst (take_rel r d)) -> In (r, vs) d) /\ (forall f, In f (snd (take_rel r d)) -> In f d).
Proof.
  intros r. induction d as [|f d IH]; intros S; cbn [take_rel].
  - split; [constructor |]. split; [constructor |]. split; intros ? [].
  - inversion S as [|? ? S' F]; subst. destruct (IH S') as [A [B [C D]]]. destruct (str_cmp (fst f) r) eqn:E.
    + destruct (take_rel r d) as [a d''] eqn:T. cbn [fst snd] in *. apply str_cmp_eq in E.
      split.
      * constructor; [exact A |]. apply Forall_forall. intros vs Hv. rewrite Forall_forall in F. pose proof (F _ (C vs Hv)) as L.
        destruct f as [q us]. cbn [fst snd] in *. subst q. unfold flt, fact_cmp, fact_cmp_def in L. cbn [fst snd] in L.
        rewrite str_cmp_refl in L. exact L.
      * split; [exact B |]. split; [| intros g Hg; right; exact (D g Hg)].
        intros vs [<- | Hv]; [left; destruct f; cbn in *; congruence | right; exact (C vs Hv)].
    + split; [exact A |]. split; [exact B |]. split; [intros vs Hv; right; exact (C vs Hv) | intros g Hg; right; exact (D g Hg)].
    + cbn [fst snd]. split; [constructor |]. split; [exact S |]. split; [intros ? [] | auto].
Qed.

Lemma split_rels_raw : forall rs d, StronglySorted flt d -> Forall (sat KRaw) (map raw_rows (split_rels rs d)).
Proof.
  induction rs as [|r rs IH]; intros d S; [constructor |]. cbn [split_rels]. destruct (take_rel_ok r d S) as [A [B _]].
  destruct (take_rel r d) as [a d']. cbn [fst snd] in *. cbn [map]. constructor; [exists a; split; [reflexivity | exact A] | exact (IH d' B)].
Qed.

Lemma split_rels_length : forall rs d, length (split_rels rs d) = length rs.
Proof. induction rs as [|r rs IH]; intros d; [reflexivity |]. cbn [split_rels]. destruct (take_rel r d). cbn [length]. rewrite IH. reflexivity. Qed.

(** A codec with the step rewritten, and what it keeps of its tables. *)
Definition lk_codec (g : gcodec) : gcodec :=
  mk_gcodec (lk_step (length (gk_rels g)) (length (gk_states g)) (gk_load g) (gk_step g))
    (gk_load g) (gk_dump g) (gk_rels g) (gk_outs g) (gk_states g).

Definition lk_kept (g : gcodec) (tabs : ctabs) : Prop :=
  kept (length (gk_rels g)) (length (gk_states g)) (gk_load g) (gk_step g) tabs.

Theorem lk_codec_load : forall g s tabs, StronglySorted flt s -> genc_load (lk_codec g) s = Some tabs ->
  genc_load g s = Some tabs /\ lk_kept g tabs.
Proof.
  intros g s tabs S H. split; [exact H |]. unfold genc_load, lk_codec, ir_load, ir_load_ref in H. cbn [gk_load gk_states] in H.
  destruct (run_prog (gk_load g) _) as [v|] eqn:E; [| discriminate]. destruct v; try discriminate. injection H as <-.
  eapply lk_load_ok; [| apply split_rels_raw; exact S | exact E]. rewrite length_map. apply split_rels_length.
Qed.

Theorem lk_codec_tick : forall g tabs inputs tabs' added gone out, lk_kept g tabs ->
  genc_tick (lk_codec g) tabs inputs = Some (tabs', added, gone, out) ->
  genc_tick g tabs inputs = Some (tabs', added, gone, out) /\ lk_kept g tabs'.
Proof.
  intros g tabs inputs tabs' added gone out Hk H. unfold genc_tick, lk_codec, ir_step, ir_step_ref in *. cbn [gk_step gk_rels gk_outs gk_states] in *.
  destruct (run_prog (lk_step _ _ _ _) _) as [v|] eqn:E; [| discriminate].
  apply lk_step_ok in E as [E Hn];
    [| rewrite length_map; apply split_rels_length | apply split_rels_raw; exact (proj2 (norm_spec inputs)) | exact Hk].
  rewrite E. split; [exact H |]. destruct v as [| | | | res | | | | | |]; try discriminate.
  destruct (all_some _); [| discriminate]. injection H as <- _ _ _. exact (Hn res eq_refl).
Qed.

Print Assumptions abs_ok.
Print Assumptions lk_prog_ok.
Print Assumptions lk_codec_load.
Print Assumptions lk_codec_tick.
