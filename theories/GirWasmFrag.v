(** * The compiler is sound on a scalar fragment of GIR

    The first top-level theorem connecting [GirWasm]'s compiled code to
    [Gir.run_prog]: for programs whose expressions are variables, globals,
    integer/boolean/unit constants, [XLet], [XIf], [XBail], integer
    comparisons, boolean equality, [&&], [||] and [not] (no allocation, no
    loop, no call), a normal return of the compiled entry gives exactly
    [run_prog]'s value, laid out at the synthesized type. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** The fragment *)

Fixpoint frag (e : ge) : bool :=
  match e with
  | XVar _ | XGlob _ | XBail => true
  | XConst g => match g with GU | GB _ | GI _ => true | _ => false end
  | XLet a b => frag a && frag b
  | XIf a b c => frag a && frag b && frag c
  | XPrim (PBin (OLt | OLe | OEq | OAnd | OOr)) [a; b] => frag a && frag b
  | XPrim (PUn ONot) [a] => frag a
  | _ => false
  end.

Definition scal (t : gty) : bool := match t with YBot | YU | YB | YI => true | _ => false end.

(** A scalar's flat values (they read no memory). *)
Definition sval (t : gty) (ws : list val) (v : gv) : Prop := rflat (fun _ => x00) 0 t ws v.

Definition nolib : prim_lib := mk_prim_lib [] (fun _ _ => None).

(** The environment: each local's type, first Wasm local, and value. *)
Definition env (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => scal (fst e) = true /\ (snd e + nflat (fst e) <= length ls)%nat /\
                      sval (fst e) (lslice ls (snd e) (nflat (fst e))) v) Es vs.

Definition ebound (n : nat) (Es : list (gty * nat)) : Prop :=
  Forall (fun e => (snd e + nflat (fst e) <= n)%nat) Es.

(** ** Scalars *)

Lemma sval_nflat : forall t ws v, sval t ws v -> length ws = nflat t.
Proof.
  intros t ws v H. destruct t; cbn in H;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; reflexivity.
Qed.

Lemma sval_types : forall t ws v, sval t ws v -> map typeof ws = flat t.
Proof.
  intros t ws v H. destruct t; cbn in H;
    repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end;
    try contradiction; reflexivity.
Qed.

Lemma wrap_signed64 : forall n, in_range n = true -> signed I64 (wrap I64 n) = n.
Proof.
  intros n H. unfold in_range, int_min, int_max in H. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2.
  unfold signed, wrap, modulus, width. rewrite Z.mod_mod by lia.
  replace (64 - 1) with 63 by lia.
  destruct (Z.leb_spec 0 n) as [P | P].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec n (2 ^ 63)); lia.
  - assert (E : n mod 2 ^ 64 = n + 2 ^ 64).
    { rewrite Z.mod_eq by lia. assert (n / 2 ^ 64 = -1) by (symmetry; apply Z.div_unique with (r := n + 2 ^ 64); lia). lia. }
    rewrite E. destruct (Z.ltb_spec (n + 2 ^ 64) (2 ^ 63)); lia.
Qed.

(** ** Induction over expressions, through their lists *)

Lemma ge_ind' : forall (P : ge -> Prop),
  (forall i, P (XVar i)) -> (forall i, P (XGlob i)) -> (forall c, P (XConst c)) ->
  (forall a b, P a -> P b -> P (XLet a b)) ->
  (forall es b, Forall P es -> P b -> P (XWith es b)) ->
  (forall c a b, P c -> P a -> P b -> P (XIf c a b)) ->
  (forall es, Forall P es -> P (XTup es)) ->
  (forall n i a, P a -> P (XProj n i a)) ->
  (forall a, P a -> P (XInl a)) -> (forall a, P a -> P (XInr a)) ->
  (forall a l r, P a -> P l -> P r -> P (XCase a l r)) ->
  P XNil -> (forall h t, P h -> P t -> P (XCons h t)) ->
  (forall l i b, P l -> P i -> P b -> P (XFoldR l i b)) ->
  (forall lo hi i b, P lo -> P hi -> P i -> P b -> P (XRange lo hi i b)) ->
  (forall n s c b, P n -> P s -> P c -> P b -> P (XWhile n s c b)) ->
  (forall a b, P a -> P b -> P (XGLet a b)) ->
  (forall l n c, P l -> P n -> P c -> P (XMatchL l n c)) ->
  (forall p es, Forall P es -> P (XPrim p es)) ->
  P XBail ->
  forall e, P e.
Proof.
  intros P HV HG HC HL HW HI HT HP HIl HIr HCa HN HCo HF HR HWh HGL HM HPr HB.
  fix IH 1. intros e.
  assert (all : forall l : list ge, Forall P l).
  { fix ALL 1. intros [|x r]; constructor; [apply IH | apply ALL]. }
  destruct e.
  - apply HV.
  - apply HG.
  - apply HC.
  - apply HL; apply IH.
  - apply HW; [apply all | apply IH].
  - apply HI; apply IH.
  - apply HT, all.
  - apply HP, IH.
  - apply HIl, IH.
  - apply HIr, IH.
  - apply HCa; apply IH.
  - apply HN.
  - apply HCo; apply IH.
  - apply HF; apply IH.
  - apply HR; apply IH.
  - apply HWh; apply IH.
  - apply HGL; apply IH.
  - apply HM; apply IH.
  - apply HPr, all.
  - apply HB.
Qed.

(** ** Locals *)

Definition lset (ls : list val) (k : nat) (ws : list val) : list val :=
  firstn k ls ++ ws ++ skipn (k + length ws) ls.

Lemma set_val_lset : forall ls i v w, nth_error ls i = Some w -> typeof w = typeof v ->
  set_val ls i v = Some (lset ls i [v]).
Proof.
  unfold lset. induction ls as [|x ls IH]; intros [|i] v w E T; cbn in *; try discriminate.
  - injection E as ->. rewrite T. destruct (typeof v); reflexivity.
  - rewrite (IH i v w E T). reflexivity.
Qed.

Lemma lset1_length : forall ls k v, (k < length ls)%nat -> length (lset ls k [v]) = length ls.
Proof. intros. unfold lset. rewrite !length_app, length_firstn, length_skipn. cbn. lia. Qed.

Lemma nth_error_lset1_same : forall ls k v, (k < length ls)%nat -> nth_error (lset ls k [v]) k = Some v.
Proof.
  intros. unfold lset. rewrite nth_error_app2 by (rewrite length_firstn; lia).
  rewrite length_firstn, Nat.min_l by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma nth_error_lset1_other : forall ls k v i, (k < length ls)%nat -> i <> k -> nth_error (lset ls k [v]) i = nth_error ls i.
Proof.
  intros ls k v i Hk Hi. unfold lset. destruct (Nat.lt_ge_cases i k) as [L | L].
  - rewrite nth_error_app1 by (rewrite length_firstn; lia). rewrite nth_error_firstn.
    destruct (Nat.ltb_spec i k); [reflexivity | lia].
  - rewrite nth_error_app2 by (rewrite length_firstn; lia). rewrite length_firstn, Nat.min_l by lia.
    destruct (i - k)%nat as [|j] eqn:E; [lia |]. cbn [app nth_error].
    rewrite nth_error_skipn. f_equal. cbn [length]. lia.
Qed.


(** ** Scalar locals *)

(** Local [k] holds [v] at scalar type [t] (units take no local). *)
Definition sloc (ls : list val) (t : gty) (k : nat) (v : gv) : Prop :=
  match t with
  | YU => v = GU
  | YB | YI => exists w, nth_error ls k = Some w /\ sval t [w] v
  | _ => False
  end.

Definition senv (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => sloc ls (fst e) (snd e) v) Es vs.

Definition sbound (n : nat) (Es : list (gty * nat)) : Prop := Forall (fun e => nflat (fst e) = O \/ (snd e < n)%nat) Es.

Definition sc (Es : list (gty * nat)) : Prop := Forall (fun e => scal (fst e) = true) Es.

Definition frame (n : nat) (ls ls' : list val) : Prop := forall i, (i < n)%nat -> nth_error ls' i = nth_error ls i.

Lemma sloc_frame : forall ls ls' t k v n, frame n ls ls' -> nflat t = O \/ (k < n)%nat -> sloc ls t k v -> sloc ls' t k v.
Proof.
  intros ls ls' t k v n F Hk H. destruct t; cbn in *; auto; destruct H as [w [E S]]; exists w;
    (destruct Hk as [Hk | Hk]; [discriminate |]); rewrite F; auto.
Qed.

Lemma senv_frame : forall ls ls' Es vs n, frame n ls ls' -> sbound n Es -> senv ls Es vs -> senv ls' Es vs.
Proof.
  intros ls ls' Es vs n F B H. induction H as [|e v Es vs He Hr IH]; constructor.
  - inversion B; subst. eapply sloc_frame; eauto.
  - apply IH. inversion B; auto.
Qed.

Lemma sbound_mono : forall n n' Es, (n <= n')%nat -> sbound n Es -> sbound n' Es.
Proof. intros n n' Es L B. unfold sbound in *. rewrite Forall_forall in *. intros e He. specialize (B e He). destruct B as [B | B]; [left; exact B | right; lia]. Qed.

Lemma frame_trans : forall n ls1 ls2 ls3, frame n ls1 ls2 -> frame n ls2 ls3 -> frame n ls1 ls3.
Proof. intros n ls1 ls2 ls3 F1 F2 i Hi. rewrite F2, F1; auto. Qed.

Lemma frame_mono : forall n n' ls ls', (n <= n')%nat -> frame n' ls ls' -> frame n ls ls'.
Proof. intros n n' ls ls' L F i Hi. apply F. lia. Qed.

Lemma senv_nth : forall ls Es vs i e, senv ls Es vs -> nth_error Es i = Some e ->
  exists v, nth_error vs i = Some v /\ sloc ls (fst e) (snd e) v.
Proof.
  intros ls Es vs i e H. revert i. induction H as [|e0 v Es vs He Hr IH]; intros [|i] E; cbn in E; try discriminate.
  - injection E as <-. exists v. auto.
  - apply IH. exact E.
Qed.

Lemma senv_app : forall ls Es Es' vs vs', senv ls Es vs -> senv ls Es' vs' -> senv ls (Es ++ Es') (vs ++ vs').
Proof. intros. apply Forall2_app; assumption. Qed.

(** ** Instructions on scalars *)

Lemma wp_lget : forall M run k rest s st P w, nth_error (s_locals s) k = Some w ->
  wp M run rest s (w :: st) P -> wp M run (ILocalGet k :: rest) s st P.
Proof. intros. apply wp_cons. cbn. rewrite H. exact H0. Qed.

Lemma wp_lset : forall M run k rest s st P v w, nth_error (s_locals s) k = Some w -> typeof w = typeof v ->
  wp M run rest (with_locals s (lset (s_locals s) k [v])) st P -> wp M run (ILocalSet k :: rest) s (v :: st) P.
Proof. intros. apply wp_cons. cbn. rewrite (set_val_lset _ _ _ _ H H0). exact H1. Qed.

(** An [if] with no result: the branch ends with an empty stack. *)
Lemma wp_if : forall M run a b rest s z st P,
  (if wrap I32 z =? 0
   then wp M run b s [] (fun s1 st1 => st1 = [] /\ wp M run rest s1 st P)
   else wp M run a s [] (fun s1 st1 => st1 = [] /\ wp M run rest s1 st P)) ->
  wp M run (IIf None a b :: rest) s (V32 z :: st) P.
Proof.
  intros M run a b rest s z st P H. apply wp_cons. cbn [step].
  destruct (wrap I32 z =? 0); unfold wp in H;
    match goal with |- match block_out _ _ (seq ?ei ?c ?s ?st) with _ => _ end =>
      destruct (seq ei c s st) as [s1 st1 | k s1 st1 | s1 st1 | |] end; cbn; auto; try contradiction;
    destruct H as [-> H]; exact H.
Qed.

Lemma wrap32_b01 : forall b : bool, wrap I32 (if b then 1 else 0) = if b then 1 else 0.
Proof. destruct b; reflexivity. Qed.

Lemma wrap64_wrap : forall z, wrap I64 (wrap I64 z) = wrap I64 z.
Proof. intros. unfold wrap. apply Z.mod_mod. unfold modulus; cbn; lia. Qed.

Lemma value_eqb_int : forall x y, value_eqb (VInt x) (VInt y) = Z.eqb x y.
Proof.
  intros. unfold value_eqb. destruct (value_eq_dec (VInt x) (VInt y)) as [E | E].
  - injection E as ->. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. congruence.
Qed.

Lemma value_eqb_bool : forall x y, value_eqb (VBool x) (VBool y) = Bool.eqb x y.
Proof.
  intros. unfold value_eqb. destruct (value_eq_dec (VBool x) (VBool y)) as [E | E].
  - injection E as ->. destruct y; reflexivity.
  - destruct x, y; cbn; congruence.
Qed.

Lemma scal_join : forall a b t, scal a = true -> a <> YBot -> join a b = Some t -> t = a.
Proof. intros a b t Ha Hb H. destruct a; try discriminate; destruct b; cbn in H; congruence. Qed.

Lemma scal_join_r : forall a b t, scal b = true -> b <> YBot -> join a b = Some t -> scal a = true -> t = b.
Proof. intros a b t Hb Hb' H Ha. destruct b; try discriminate; destruct a; cbn in H; congruence. Qed.

Lemma sval_not_bot : forall ws v, ~ sval YBot ws v.
Proof. intros ws v H. exact H. Qed.

(** ** The fragment's soundness *)

Definition post (G rho : list gv) (e : ge) (t : gty) (cF : list vt) (n : nat) (s : state) (st : list val)
    (s' : state) (st' : list val) : Prop :=
  s_globals s' = s_globals s /\ s_mem s' = s_mem s /\ map typeof (s_locals s') = cF /\
  frame n (s_locals s) (s_locals s') /\
  exists v ws, geval G rho e = Some v /\ st' = rev ws ++ st /\ sval t ws v.

Definition grows (c c' : cst) : Prop := exists sfx, c_locals c' = c_locals c ++ sfx.

Lemma grows_refl : forall c, grows c c.
Proof. intros. exists []. rewrite app_nil_r. reflexivity. Qed.

Lemma grows_trans : forall a b c, grows a b -> grows b c -> grows a c.
Proof. intros a b c [x Hx] [y Hy]. exists (x ++ y). rewrite Hy, Hx, app_assoc. reflexivity. Qed.

Lemma grows_fresh : forall t c, grows c (snd (fresh t c)).
Proof. intros. exists (flat t). reflexivity. Qed.

Lemma grows_length : forall c c', grows c c' -> (length (c_locals c) <= length (c_locals c'))%nat.
Proof. intros c c' [x Hx]. rewrite Hx, length_app. lia. Qed.

(** The types of the function's locals, [cF], extend the compiler's. *)
Lemma local_at : forall c cF ls k t, grows c (mk_cst cF [] []) -> map typeof ls = cF ->
  nth_error (c_locals c) k = Some t -> exists w, nth_error ls k = Some w /\ typeof w = t.
Proof.
  intros c cF ls k t [x Hx] Hm Hk. cbn in Hx.
  assert (E : nth_error cF k = Some t) by (rewrite Hx; rewrite nth_error_app1; [exact Hk | apply nth_error_Some; congruence]).
  rewrite <- Hm in E. rewrite nth_error_map in E. destruct (nth_error ls k) as [w|]; [| discriminate].
  injection E as <-. eauto.
Qed.

Lemma typeof_lset : forall ls k v w, nth_error ls k = Some w -> typeof w = typeof v ->
  map typeof (lset ls k [v]) = map typeof ls.
Proof.
  intros ls k v w E T. assert (Hk : (k < length ls)%nat) by (apply nth_error_Some; congruence).
  apply nth_error_ext. intros i. rewrite !nth_error_map.
  destruct (Nat.eq_dec i k) as [-> | D].
  - rewrite nth_error_lset1_same by exact Hk. rewrite E. cbn. congruence.
  - rewrite nth_error_lset1_other by assumption. reflexivity.
Qed.

Lemma frame_lset : forall n ls k v, (n <= k)%nat -> (k < length ls)%nat -> frame n ls (lset ls k [v]).
Proof. intros n ls k v L Hk i Hi. apply nth_error_lset1_other; [exact Hk | lia]. Qed.

Lemma sval_YB : forall ws v, sval YB ws v -> exists b : bool, ws = [V32 (if b then 1 else 0)] /\ v = GB b.
Proof.
  intros ws v H. cbn in H.
  repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
  subst. eauto.
Qed.

Lemma sval_YI : forall ws v, sval YI ws v -> exists n, ws = [V64 (wrap I64 n)] /\ v = GI n /\ in_range n = true.
Proof.
  intros ws v H. cbn in H.
  repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end.
  destruct H as [H ->]. eauto.
Qed.

Lemma sval_YU : forall ws v, sval YU ws v -> ws = [] /\ v = GU.
Proof.
  intros ws v H. cbn in H.
  repeat match goal with H : match ?x with _ => _ end |- _ => destruct x; try contradiction end. auto.
Qed.

Lemma post_same : forall G rho e t cF n s st v ws, map typeof (s_locals s) = cF ->
  geval G rho e = Some v -> sval t ws v -> post G rho e t cF n s st s (rev ws ++ st).
Proof.
  intros. unfold post. split; [reflexivity |]. split; [reflexivity |]. split; [assumption |].
  split; [intros i _; reflexivity |]. exists v, ws. auto.
Qed.

Lemma var_gen : forall M run t k s st v (Q : state -> list val -> Prop),
  sloc (s_locals s) t k v -> (forall ws, sval t ws v -> Q s (rev ws ++ st)) ->
  wp M run (get_vars k (nflat t)) s st Q.
Proof.
  intros M run t k s st v Q Hl HQ.
  destruct t; cbn in Hl; try contradiction.
  - subst v. apply (HQ []). exact I.
  - destruct Hl as [w [E S]]. cbn. apply wp_lget with (w := w); [exact E |]. apply (HQ [w]). exact S.
  - destruct Hl as [w [E S]]. cbn. apply wp_lget with (w := w); [exact E |]. apply (HQ [w]). exact S.
Qed.

Lemma coerce_scal : forall a t k, scal a = true -> coerce a t k = [].
Proof. intros a t k H. destruct a; try discriminate; reflexivity. Qed.

Lemma scal_jc : forall ta tb t, scal ta = true -> scal tb = true -> jc ta tb = Some t ->
  scal t = true /\ (ta <> YBot -> t = ta) /\ (tb <> YBot -> t = tb).
Proof.
  intros ta tb t Ha Hb H. destruct ta; try discriminate; destruct tb; try discriminate; cbn in H;
    try discriminate; injection H as <-; repeat split; congruence.
Qed.

Lemma sval_bot : forall ws v, sval YBot ws v -> False.
Proof. intros ws v H. exact H. Qed.

(** The code of a scalar variable. *)
Lemma var_ok : forall M run t k s st cF n G rho e v,
  map typeof (s_locals s) = cF -> sloc (s_locals s) t k v -> geval G rho e = Some v ->
  wp M run (get_vars k (nflat t)) s st (post G rho e t cF n s st).
Proof.
  intros M run t k s st cF n G rho e v Hm Hl He.
  destruct t; cbn in Hl; try contradiction.
  - subst v. apply (post_same G rho e YU cF n s st GU []); auto. exact I.
  - destruct Hl as [w [E S]]. cbn. apply wp_lget with (w := w); [exact E |].
    apply (post_same G rho e YB cF n s st v [w]); auto.
  - destruct Hl as [w [E S]]. cbn. apply wp_lget with (w := w); [exact E |].
    apply (post_same G rho e YI cF n s st v [w]); auto.
Qed.

(** Binding a scalar of type [ta] (on the stack) into the fresh local [k]
    ([k] is past every local in use), then continuing. *)
Lemma bind_ok : forall M run ta k c1 cF s1 st va wsa (Q : state -> list val -> Prop) n,
  scal ta = true -> sval ta wsa va ->
  k = length (c_locals c1) -> (n <= k)%nat ->
  grows (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) (mk_cst cF [] []) ->
  map typeof (s_locals s1) = cF ->
  (forall s2, map typeof (s_locals s2) = cF -> frame k (s_locals s1) (s_locals s2) ->
              sloc (s_locals s2) ta k va -> s_globals s2 = s_globals s1 -> s_mem s2 = s_mem s1 -> Q s2 st) ->
  wp M run (set_vars k (nflat ta)) s1 (rev wsa ++ st) Q.
Proof.
  intros M run ta k c1 cF s1 st va wsa Q n Hs Hv Hk Hn Hg Hm HQ.
  destruct ta; try discriminate.
  - exfalso. exact Hv.
  - apply sval_YU in Hv as [-> ->]. unfold wp; cbn. apply HQ; auto. intros i _; reflexivity. reflexivity.
  - apply sval_YB in Hv as [b [-> ->]]. cbn.
    assert (Hl : nth_error (c_locals (mk_cst (c_locals c1 ++ flat YB) (c_data c1) (c_insts c1))) k = Some I32)
      by (cbn; rewrite nth_error_app2 by lia; rewrite Hk, Nat.sub_diag; reflexivity).
    destruct (local_at _ _ _ _ _ Hg Hm Hl) as [w0 [E0 T0]].
    apply wp_lset with (w := w0); [exact E0 | rewrite T0; reflexivity |]. unfold wp; cbn.
    assert (Hk1 : (k < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    apply HQ.
    + cbn. rewrite (typeof_lset _ _ _ w0 E0) by (rewrite T0; reflexivity). exact Hm.
    + cbn. apply frame_lset; [lia | exact Hk1].
    + cbn. exists (V32 (if b then 1 else 0)). split; [apply nth_error_lset1_same, Hk1 | reflexivity].
    + reflexivity.
    + reflexivity.
  - apply sval_YI in Hv as [z [-> [-> Hr]]]. cbn.
    assert (Hl : nth_error (c_locals (mk_cst (c_locals c1 ++ flat YI) (c_data c1) (c_insts c1))) k = Some I64)
      by (cbn; rewrite nth_error_app2 by lia; rewrite Hk, Nat.sub_diag; reflexivity).
    destruct (local_at _ _ _ _ _ Hg Hm Hl) as [w0 [E0 T0]].
    apply wp_lset with (w := w0); [exact E0 | rewrite T0; reflexivity |]. unfold wp; cbn.
    assert (Hk1 : (k < length (s_locals s1))%nat) by (apply nth_error_Some; congruence).
    apply HQ.
    + cbn. rewrite (typeof_lset _ _ _ w0 E0) by (rewrite T0; reflexivity). exact Hm.
    + cbn. apply frame_lset; [lia | exact Hk1].
    + cbn. exists (V64 (wrap I64 z)). split; [apply nth_error_lset1_same, Hk1 | cbn; auto].
    + reflexivity.
    + reflexivity.
Qed.

(** ** The fragment's primitives *)

Lemma wrap64_inj : forall x y, in_range x = true -> in_range y = true -> (wrap I64 x =? wrap I64 y) = (x =? y).
Proof.
  intros x y Hx Hy. destruct (Z.eqb_spec x y) as [-> | D]; [apply Z.eqb_refl |].
  apply Z.eqb_neq. intros E. apply D. rewrite <- (wrap_signed64 x Hx), <- (wrap_signed64 y Hy), E. reflexivity.
Qed.

Definition fop (o : Expr.binop) : bool := match o with OLt | OLe | OEq | OAnd | OOr => true | _ => false end.

Lemma cprim_frag2 : forall o ta tb c1 rt cp c2 M run s st wsa wsb va vb,
  fop o = true -> cprim nolib (PBin o) [ta; tb] c1 = Some (rt, cp, c2) ->
  sval ta wsa va -> sval tb wsb vb ->
  scal rt = true /\ c2 = c1 /\
  wp M run cp s (rev wsb ++ rev wsa ++ st)
    (fun s' st' => s' = s /\ exists v ws, prim_sem (PBin o) [va; vb] = Some v /\ st' = rev ws ++ st /\ sval rt ws v).
Proof.
  intros o ta tb c1 rt cp c2 M run s st wsa wsb va vb Ho Hc Sa Sb.
  destruct ta; try (exfalso; exact Sa); destruct tb; try (exfalso; exact Sb);
    destruct o; try discriminate; cbn in Hc; try discriminate; injection Hc as <- <- <-;
    split; try reflexivity; split; try reflexivity;
    repeat match goal with
    | H : sval YI _ _ |- _ => apply sval_YI in H as [? [-> [-> ?]]]
    | H : sval YB _ _ |- _ => apply sval_YB in H as [? [-> ->]]
    end;
    apply wp_cons; cbn; rewrite ?wrap64_wrap, ?wrap32_b01.
  all: split; [reflexivity |].
  all: try (rewrite !wrap_signed64 by assumption).
  all: try (rewrite wrap64_inj by assumption).
  all: repeat match goal with |- context [if ?a then 1 else 0] => is_var a; destruct a end.
  all: eexists _, [_]; split; [cbn; rewrite ?value_eqb_int, ?value_eqb_bool; reflexivity | split; reflexivity].
Qed.

Lemma cprim_not : forall ta c1 rt cp c2 M run s st wsa va,
  cprim nolib (PUn ONot) [ta] c1 = Some (rt, cp, c2) -> sval ta wsa va ->
  scal rt = true /\ c2 = c1 /\
  wp M run cp s (rev wsa ++ st)
    (fun s' st' => s' = s /\ exists v ws, prim_sem (PUn ONot) [va] = Some v /\ st' = rev ws ++ st /\ sval rt ws v).
Proof.
  intros ta c1 rt cp c2 M run s st wsa va Hc Sa.
  destruct ta; try (exfalso; exact Sa); cbn in Hc; try discriminate; injection Hc as <- <- <-.
  split; [reflexivity |]. split; [reflexivity |].
  apply sval_YB in Sa as [b [-> ->]]. apply wp_cons. destruct b; cbn;
    (split; [reflexivity |]); eexists _, [_]; (split; [reflexivity |]); split; reflexivity.
Qed.

Lemma cexp_prim2 : forall db Gs Rs o a b c, fop o = true ->
  cexp nolib db Gs Rs (XPrim (PBin o) [a; b]) c =
  (do '(ta, ca, c1) <- cexp nolib db Gs Rs a c;
   do '(tb, cb, c2) <- cexp nolib db Gs Rs b c1;
   do '(rt, cp, c3) <- cprim nolib (PBin o) [ta; tb] c2;
   Some (rt, ca ++ (cb ++ cp), c3)).
Proof.
  intros db Gs Rs o a b c Ho. destruct o; try discriminate; cbn [cexp];
    (destruct (cexp nolib db Gs Rs a c) as [[[ta ca] c1]|]; [| reflexivity]);
    (destruct (cexp nolib db Gs Rs b c1) as [[[tb cb] c2]|]; [| reflexivity]);
    cbn -[cprim]; (destruct (cprim nolib _ [ta; tb] c2) as [[[rt cp] c3]|]; [| reflexivity]);
    rewrite app_nil_r, <- app_assoc; reflexivity.
Qed.

Lemma sc_nth : forall Es i e, sc Es -> nth_error Es i = Some e -> scal (fst e) = true.
Proof. intros Es i e H E. unfold sc in H. rewrite Forall_forall in H. apply H. eapply nth_error_In; eauto. Qed.

Lemma frag_ok : forall e db Gs Rs c t code c',
  frag e = true -> sc Gs -> sc Rs -> cexp nolib db Gs Rs e c = Some (t, code, c') ->
  scal t = true /\ grows c c' /\
  forall M run G rho s st cF,
    grows c' (mk_cst cF [] []) -> map typeof (s_locals s) = cF ->
    senv (s_locals s) Gs G -> senv (s_locals s) Rs rho ->
    sbound (length (c_locals c)) Gs -> sbound (length (c_locals c)) Rs ->
    wp M run code s st (post G rho e t cF (length (c_locals c)) s st).
Proof.
  intros e. induction e using ge_ind'; intros db Gs Rs cc t code c' Hf HsG HsR Hc; cbn [frag] in Hf; try discriminate.
  - (* XVar *)
    cbn [cexp] in Hc. destruct (nth_error Rs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
    split; [exact (sc_nth _ _ _ HsR E) |]. split; [apply grows_refl |].
    intros M run G rho s st cF Hg Hm HG HR BG BR.
    destruct (senv_nth _ _ _ _ _ HR E) as [v [Ev Hl]].
    eapply var_ok; [exact Hm | exact Hl | cbn; exact Ev].
  - (* XGlob *)
    cbn [cexp] in Hc. destruct (nth_error Gs i) as [[t0 k]|] eqn:E; [| discriminate]. injection Hc as <- <- <-.
    split; [exact (sc_nth _ _ _ HsG E) |]. split; [apply grows_refl |].
    intros M run G rho s st cF Hg Hm HG HR BG BR.
    destruct (senv_nth _ _ _ _ _ HG E) as [v [Ev Hl]].
    eapply var_ok; [exact Hm | exact Hl | cbn; exact Ev].
  - (* XConst *)
    destruct c; try discriminate; cbn [cexp cconst] in Hc.
    + injection Hc as <- <- <-. split; [reflexivity |]. split; [apply grows_refl |].
      intros. apply (post_same G rho _ YU cF _ s st GU []); auto. exact I.
    + injection Hc as <- <- <-. split; [reflexivity |]. split; [apply grows_refl |].
      intros. apply wp_cons. destruct b; cbn.
      * apply (post_same G rho _ YB cF _ s st (GB true) [V32 1]); auto; reflexivity.
      * apply (post_same G rho _ YB cF _ s st (GB false) [V32 0]); auto; reflexivity.
    + destruct (in_range n) eqn:R; [| discriminate]. injection Hc as <- <- <-.
      split; [reflexivity |]. split; [apply grows_refl |].
      intros. apply wp_cons. cbn [step exec_basic mkval].
      apply (post_same G rho _ YI cF _ s st (GI n) [V64 (wrap I64 n)]); auto. cbn. auto.
  - (* XLet *)
    apply andb_true_iff in Hf as [Ha Hb]. cbn [cexp] in Hc.
    destruct (cexp nolib db Gs Rs e1 cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cexp nolib db Gs ((ta, length (c_locals c1)) :: Rs) e2
               (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    destruct (IHe1 db Gs Rs cc ta ca c1 Ha HsG HsR E1) as [Sa [Ga Wa]].
    assert (HsR' : sc ((ta, length (c_locals c1)) :: Rs)) by (constructor; assumption).
    destruct (IHe2 db Gs _ _ tb cb c3 Hb HsG HsR' E2) as [Sb [Gb Wb]].
    assert (G12 : grows c1 (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) by (exists (flat ta); reflexivity).
    split; [exact Sb |]. split; [eapply grows_trans; [exact Ga | eapply grows_trans; [exact G12 | exact Gb]] |].
    intros M run G rho s st cF Hg Hm HG HR BG BR.
    assert (Hg2 : grows (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1)) (mk_cst cF [] []))
      by (eapply grows_trans; [exact Gb | exact Hg]).
    assert (Hg1 : grows c1 (mk_cst cF [] [])) by (eapply grows_trans; [exact G12 | exact Hg2]).
    assert (Lc : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply grows_length, Ga).
    apply wp_app. eapply wp_mono; [| apply (Wa M run G rho s st cF Hg1 Hm HG HR BG BR)].
    intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [va [wsa [Ev [-> Sv]]]]]]]].
    apply wp_app. apply (bind_ok M run ta (length (c_locals c1)) c1 cF s1 st va wsa _ (length (c_locals cc)) Sa Sv
                           eq_refl Lc Hg2 Hm1).
    intros s2 Hm2 F2 L2 Eg2 Em2.
    assert (F02 : frame (length (c_locals cc)) (s_locals s) (s_locals s2))
      by (eapply frame_trans; [exact F1 | eapply frame_mono; [exact Lc | exact F2]]).
    eapply wp_mono; [| apply (Wb M run G (va :: rho) s2 st cF Hg Hm2)].
    + intros s3 st3 [Eg3 [Em3 [Hm3 [F3 [vb [wsb [Evb [-> Svb]]]]]]]].
      split; [congruence |]. split; [congruence |]. split; [exact Hm3 |].
      split; [eapply frame_trans; [exact F02 | eapply frame_mono; [| exact F3]]; cbn; rewrite length_app; lia |].
      exists vb, wsb. split; [cbn; rewrite Ev; exact Evb | auto].
    + eapply senv_frame; [exact F02 | exact BG | exact HG].
    + constructor; [exact L2 | eapply senv_frame; [exact F02 | exact BR | exact HR]].
    + eapply sbound_mono; [| exact BG]. cbn. rewrite length_app. lia.
    + constructor; [cbn; rewrite length_app; destruct ta; try discriminate; cbn; (left; reflexivity) || (right; lia) |].
      eapply sbound_mono; [| exact BR]. cbn. rewrite length_app. lia.
  - (* XIf *)
    apply andb_true_iff in Hf as [Hf Hb]. apply andb_true_iff in Hf as [Hc0 Ha].
    cbn [cexp] in Hc.
    destruct (cexp nolib db Gs Rs e1 cc) as [[[tc cc0] c1]|] eqn:E1; [| discriminate].
    destruct (gty_eqb tc YBot) eqn:Bot.
    { apply gty_eqb_eq in Bot. subst tc. injection Hc as <- <- <-.
      destruct (IHe1 db Gs Rs cc YBot cc0 c1 Hc0 HsG HsR E1) as [_ [G1 W1]].
      split; [reflexivity |]. split; [exact G1 |].
      intros M run G rho s st cF Hg Hm HG HR BG BR.
      apply wp_app. eapply wp_mono; [| exact (W1 M run G rho s st cF Hg Hm HG HR BG BR)].
      intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [vc [wsc [Ev [Est R]]]]]]]].
      exfalso. exact (sval_bot _ _ R). }
    destruct (cexp nolib db Gs Rs e2 c1) as [[[ta ca] c2]|] eqn:E2; [| discriminate].
    destruct (cexp nolib db Gs Rs e3 c2) as [[[tb cb] c3]|] eqn:E3; [| discriminate].
    destruct (jc ta tb) as [t0|] eqn:J; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (sub tc YB) eqn:Sc; [| discriminate]. injection Hc as <- <- <-.
    destruct (IHe1 db Gs Rs cc tc cc0 c1 Hc0 HsG HsR E1) as [Stc [G1 W1]].
    destruct (IHe2 db Gs Rs c1 ta ca c2 Ha HsG HsR E2) as [Sta [G2 W2]].
    destruct (IHe3 db Gs Rs c2 tb cb c3 Hb HsG HsR E3) as [Stb [G3 W3]].
    destruct (scal_jc ta tb t0 Sta Stb J) as [St [Jta Jtb]].
    rewrite (coerce_scal ta t0 _ Sta), (coerce_scal tb t0 _ Stb). cbn [app].
    set (c4 := mk_cst (c_locals c3 ++ flat t0) (c_data c3) (c_insts c3)).
    assert (G34 : grows c3 c4) by (exists (flat t0); reflexivity).
    split; [exact St |].
    split; [eapply grows_trans; [exact G1 | eapply grows_trans; [exact G2 | eapply grows_trans; [exact G3 | exact G34]]] |].
    intros M run G rho s st cF Hg Hm HG HR BG BR.
    assert (Hg3 : grows c3 (mk_cst cF [] [])) by (eapply grows_trans; [exact G34 | exact Hg]).
    assert (Hg2 : grows c2 (mk_cst cF [] [])) by (eapply grows_trans; [exact G3 | exact Hg3]).
    assert (Hg1 : grows c1 (mk_cst cF [] [])) by (eapply grows_trans; [exact G2 | exact Hg2]).
    assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply grows_length, G1).
    assert (L12 : (length (c_locals c1) <= length (c_locals c2))%nat) by (apply grows_length, G2).
    assert (L23 : (length (c_locals c2) <= length (c_locals c3))%nat) by (apply grows_length, G3).
    apply wp_app. eapply wp_mono; [| apply (W1 M run G rho s st cF Hg1 Hm HG HR BG BR)].
    intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [vc [wsc [Evc [-> Svc]]]]]]]].
    assert (Htc : tc = YB) by (destruct tc; cbn in Sc, Bot; congruence). subst tc.
    apply sval_YB in Svc as [bc [-> ->]]. cbn [rev app].
    assert (HG1 : senv (s_locals s1) Gs G) by (eapply senv_frame; [exact F1 | exact BG | exact HG]).
    assert (HR1 : senv (s_locals s1) Rs rho) by (eapply senv_frame; [exact F1 | exact BR | exact HR]).
    (* after either branch: its value bound into local k, then pushed *)
    assert (Hk : forall s2 vx wsx tx, (tx <> YBot -> t0 = tx) -> sval tx wsx vx ->
                 map typeof (s_locals s2) = cF -> frame (length (c_locals cc)) (s_locals s) (s_locals s2) ->
                 s_globals s2 = s_globals s -> s_mem s2 = s_mem s ->
                 geval G rho (XIf e1 e2 e3) = Some vx ->
                 wp M run (set_vars (length (c_locals c3)) (nflat t0)) s2 (rev wsx ++ [])
                   (fun s3 st3 => st3 = [] /\ wp M run (get_vars (length (c_locals c3)) (nflat t0)) s3 st
                      (post G rho (XIf e1 e2 e3) t0 cF (length (c_locals cc)) s st))).
    { intros s2 vx wsx tx Jt Sx Hm2 F2 Eg2 Em2 Ev.
      assert (Ht : t0 = tx) by (apply Jt; intros ->; exact Sx). subst tx.
      apply (bind_ok M run t0 _ c3 cF s2 [] vx wsx _ (length (c_locals cc)) St Sx eq_refl
               ltac:(lia) Hg Hm2).
      intros s3 Hm3 F3 L3 Eg3 Em3. split; [reflexivity |].
      apply (var_gen M run t0 _ s3 st vx _ L3). intros ws Sw.
      split; [congruence |]. split; [congruence |]. split; [exact Hm3 |].
      split; [eapply frame_trans; [exact F2 | eapply frame_mono; [| exact F3]]; lia |].
      exists vx, ws. auto. }
    apply wp_if. destruct bc; cbn.
    + (* then *)
      apply wp_app. eapply wp_mono; [| apply (W2 M run G rho s1 [] cF Hg2 Hm1 HG1 HR1)];
        [| eapply sbound_mono; [| exact BG]; lia | eapply sbound_mono; [| exact BR]; lia].
      intros s2 st2 [Eg2 [Em2 [Hm2 [F2 [va [wsa [Eva [-> Sva]]]]]]]].
      apply (Hk s2 va wsa ta Jta Sva Hm2); [eapply frame_trans; [exact F1 | eapply frame_mono; [| exact F2]]; lia
                                          | congruence | congruence | cbn; rewrite Evc; exact Eva].
    + (* else *)
      apply wp_app. eapply wp_mono; [| apply (W3 M run G rho s1 [] cF Hg3 Hm1 HG1 HR1)];
        [| eapply sbound_mono; [| exact BG]; lia | eapply sbound_mono; [| exact BR]; lia].
      intros s2 st2 [Eg2 [Em2 [Hm2 [F2 [vb [wsb [Evb [-> Svb]]]]]]]].
      apply (Hk s2 vb wsb tb Jtb Svb Hm2); [eapply frame_trans; [exact F1 | eapply frame_mono; [| exact F2]]; lia
                                          | congruence | congruence | cbn; rewrite Evc; exact Evb].
  - (* XPrim *)
    match goal with H : Forall _ _ |- _ => rename H into IHes end.
    destruct p; try discriminate.
    + (* not *)
      destruct o; try discriminate. destruct es as [|a [|]]; try discriminate.
      inversion IHes as [| ? ? IHa _]; subst.
      cbn [cexp] in Hc.
      destruct (cexp nolib db Gs Rs a cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
      cbn -[cprim] in Hc.
      destruct (cprim nolib (PUn ONot) [ta] c1) as [[[rt cp] c2]|] eqn:Ep; [| discriminate].
      injection Hc as <- <- <-.
      destruct (IHa db Gs Rs cc ta ca c1 Hf HsG HsR E1) as [Sta [G1 W1]].
      split; [destruct ta; try discriminate; cbn in Ep; try discriminate; injection Ep as <- _ _; reflexivity |].
      assert (Ec : c2 = c1) by (destruct ta; cbn in Ep; try discriminate; injection Ep as _ _ <-; reflexivity).
      subst c2. split; [exact G1 |].
      intros M run G rho s st cF Hg Hm HG HR BG BR.
      rewrite app_nil_r. apply wp_app. eapply wp_mono; [| apply (W1 M run G rho s st cF Hg Hm HG HR BG BR)].
      intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [va [wsa [Eva [-> Sva]]]]]]]].
      destruct (cprim_not ta c1 rt cp c1 M run s1 st wsa va Ep Sva) as [_ [_ Wp]].
      eapply wp_mono; [| exact Wp]. intros s2 st2 [-> [v [ws [Ev [-> Sv]]]]].
      split; [exact Eg1 |]. split; [exact Em1 |]. split; [exact Hm1 |]. split; [exact F1 |].
      exists v, ws. split; [rewrite geval_prim; cbn; rewrite Eva; exact Ev | auto].
    + (* binary *)
      destruct es as [|a [|b [|]]]; try (destruct o; discriminate).
      assert (Ho : fop o = true) by (destruct o; try discriminate; reflexivity).
      assert (Hf' : frag a = true /\ frag b = true) by (destruct o; try discriminate; apply andb_true_iff; exact Hf).
      destruct Hf' as [Ha Hb].
      inversion IHes as [| ? ? IHa IHr]; subst. inversion IHr as [| ? ? IHb _]; subst.
      rewrite (cexp_prim2 db Gs Rs o a b cc Ho) in Hc. rename Hc into Hc'.
      destruct (cexp nolib db Gs Rs a cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
      destruct (cexp nolib db Gs Rs b c1) as [[[tb cb] c2]|] eqn:E2; [| discriminate].
      destruct (cprim nolib (PBin o) [ta; tb] c2) as [[[rt cp] c3]|] eqn:Ep; [| discriminate].
      injection Hc' as <- <- <-.
      destruct (IHa db Gs Rs cc ta ca c1 Ha HsG HsR E1) as [Sta [G1 W1]].
      destruct (IHb db Gs Rs c1 tb cb c2 Hb HsG HsR E2) as [Stb [G2 W2]].
      (* the result's type and the state, from any arguments' values *)
      assert (Hrt : scal rt = true /\ c3 = c2).
      { destruct ta; try discriminate; destruct tb; try discriminate; destruct o; try discriminate;
          cbn in Ep; try discriminate; injection Ep as <- _ <-; auto. }
      destruct Hrt as [Srt ->].
      split; [exact Srt |]. split; [eapply grows_trans; [exact G1 | exact G2] |].
      intros M run G rho s st cF Hg Hm HG HR BG BR.
      assert (Hg2 : grows c2 (mk_cst cF [] [])) by exact Hg.
      assert (Hg1 : grows c1 (mk_cst cF [] [])) by (eapply grows_trans; [exact G2 | exact Hg2]).
      assert (L01 : (length (c_locals cc) <= length (c_locals c1))%nat) by (apply grows_length, G1).
      apply wp_app.
      eapply wp_mono; [| apply (W1 M run G rho s st cF Hg1 Hm HG HR BG BR)].
      intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [va [wsa [Eva [-> Sva]]]]]]]].
      apply wp_app.
      eapply wp_mono; [| apply (W2 M run G rho s1 (rev wsa ++ st) cF Hg2 Hm1)];
        [| eapply senv_frame; [exact F1 | exact BG | exact HG] | eapply senv_frame; [exact F1 | exact BR | exact HR]
         | eapply sbound_mono; [| exact BG]; lia | eapply sbound_mono; [| exact BR]; lia].
      intros s2 st2 [Eg2 [Em2 [Hm2 [F2 [vb [wsb [Evb [-> Svb]]]]]]]].
      destruct (cprim_frag2 o ta tb c2 rt cp c2 M run s2 st wsa wsb va vb Ho Ep Sva Svb) as [_ [_ Wp]].
      eapply wp_mono; [| exact Wp]. intros s3 st3 [-> [v [ws [Ev [-> Sv]]]]].
      split; [congruence |]. split; [congruence |]. split; [exact Hm2 |].
      split; [eapply frame_trans; [exact F1 | eapply frame_mono; [| exact F2]]; lia |].
      exists v, ws. split; [rewrite geval_prim; cbn; rewrite Eva, Evb; exact Ev | auto].
  - (* XBail *)
    cbn [cexp] in Hc. injection Hc as <- <- <-. split; [reflexivity |]. split; [apply grows_refl |].
    intros. apply wp_trap.
Qed.

(** ** Programs of the fragment *)

Lemma sbound_app : forall n a b, sbound n a -> sbound n b -> sbound n (a ++ b).
Proof. intros. apply Forall_app. auto. Qed.

Lemma cdefs_ok : forall ds db Gs c Gs' code c',
  forallb frag ds = true -> sc Gs -> sbound (length (c_locals c)) Gs -> cdefs nolib db Gs ds c = Some (Gs', code, c') ->
  sc Gs' /\ sbound (length (c_locals c')) Gs' /\ grows c c' /\
  forall M run G s st cF,
    grows c' (mk_cst cF [] []) -> map typeof (s_locals s) = cF ->
    senv (s_locals s) Gs G ->
    wp M run code s st (fun s' st' => st' = st /\ map typeof (s_locals s') = cF /\
                          s_globals s' = s_globals s /\ s_mem s' = s_mem s /\
                          exists G', run_defs G ds = Some G' /\ senv (s_locals s') Gs' G').
Proof.
  induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hf HsG BG Hc.
  - cbn in Hc. injection Hc as <- <- <-. split; [exact HsG |]. split; [exact BG |]. split; [apply grows_refl |].
    intros. unfold wp; cbn. repeat split; auto. exists G. auto.
  - cbn [forallb] in Hf. apply andb_true_iff in Hf as [Hd Hds].
    cbn [cdefs] in Hc.
    destruct (cexp nolib db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs nolib db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    destruct (frag_ok d db Gs [] c t cd c1 Hd HsG (Forall_nil _) E1) as [St [G1 W1]].
    assert (HsG' : sc (Gs ++ [(t, length (c_locals c1))])) by (apply Forall_app; split; [exact HsG | constructor; [exact St | constructor]]).
    assert (Lc : (length (c_locals c) <= length (c_locals c1))%nat) by (apply grows_length, G1).
    assert (BG' : sbound (length (c_locals (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))))
                         (Gs ++ [(t, length (c_locals c1))])).
    { apply sbound_app.
      * eapply sbound_mono; [| exact BG]. cbn. rewrite length_app. lia.
      * constructor; [| constructor]. cbn. rewrite length_app.
        destruct t; try discriminate; cbn; (left; reflexivity) || (right; lia). }
    destruct (IH db _ _ Gs2 codes c3 Hds HsG' BG' E2) as [Sc2 [B2 [G2 W2]]].
    assert (G12 : grows c1 (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) by (exists (flat t); reflexivity).
    split; [exact Sc2 |]. split; [exact B2 |]. split; [eapply grows_trans; [exact G1 | eapply grows_trans; [exact G12 | exact G2]] |].
    intros M run G s st cF Hg Hm HG.
    assert (Hg2 : grows (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1)) (mk_cst cF [] []))
      by (eapply grows_trans; [exact G2 | exact Hg]).
    assert (Hg1 : grows c1 (mk_cst cF [] [])) by (eapply grows_trans; [exact G12 | exact Hg2]).
    apply wp_app. eapply wp_mono; [| apply (W1 M run G [] s st cF Hg1 Hm HG (Forall2_nil _) BG (Forall_nil _))].
    intros s1 st1 [Eg1 [Em1 [Hm1 [F1 [v [ws [Ev [-> Sv]]]]]]]].
    apply wp_app. apply (bind_ok M run t (length (c_locals c1)) c1 cF s1 st v ws _ (length (c_locals c)) St Sv
                           eq_refl Lc Hg2 Hm1).
    intros s2 Hm2 F2 L2 Eg2 Em2.
    assert (F02 : frame (length (c_locals c)) (s_locals s) (s_locals s2))
      by (eapply frame_trans; [exact F1 | eapply frame_mono; [exact Lc | exact F2]]).
    eapply wp_mono; [| apply (W2 M run (G ++ [v]) s2 st cF Hg Hm2)].
    + intros s3 st3 [-> [Hm3 [Eg3 [Em3 [G' [Ed He]]]]]].
      split; [reflexivity |]. split; [exact Hm3 |]. split; [congruence |]. split; [congruence |].
      exists G'. split; [cbn; rewrite Ev; exact Ed | exact He].
    + apply senv_app; [eapply senv_frame; [exact F02 | exact BG | exact HG] | constructor; [exact L2 | constructor]].
Qed.

Lemma typeof_defaults : forall ts, map typeof (map default_val ts) = ts.
Proof. induction ts as [|t ts IH]; [reflexivity |]. cbn. rewrite IH. destruct t; reflexivity. Qed.

Lemma nth_error_last : forall {A} (l : list A) x, nth_error (l ++ [x]) (length l) = Some x.
Proof. intros. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

(** The theorem: a compiled program of the fragment, called with any
    globals and memory and any fuel, returns normally only with
    [run_prog]'s value of it, laid out at its type. *)
Theorem compile_value_frag_sound : forall p M rt F g m s st,
  forallb frag (gp_defs p) = true -> frag (gp_main p) = true ->
  compile_value nolib p = Some (M, rt) ->
  invoke F M (entry_index M) [] g m = ONormal s st ->
  exists v, run_prog p [] = Some v /\ sval rt (rev st) v.
Proof.
  intros p M rt F g m s st Hd Hmn Hc Hi.
  unfold compile_value in Hc.
  destruct (cdefs nolib (heap_base 0) [] (gp_defs p) (mk_cst [] [] [])) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp nolib (heap_base 0) Gs [] (gp_main p) c1) as [[[t cm] c2]|] eqn:E2; [| discriminate].
  injection Hc as <- <-.
  destruct (cdefs_ok _ _ _ _ _ _ _ Hd (Forall_nil _) (Forall_nil _) E1) as [Sc1 [B1 [G1 W1]]].
  destruct (frag_ok _ _ _ _ _ _ _ _ Hmn Sc1 (Forall_nil _) E2) as [St [G2 W2]].
  set (f := mk_func [] (flat t) (c_locals c2) (cd ++ cm)) in *.
  set (M := mk_wmodule _ _ _ _ _ _) in *.
  assert (Ef : nth_error (wm_funcs M) (entry_index M) = Some f).
  { unfold entry_index. subst M. cbn [wm_funcs pl_funcs nolib app].
    change (alloc :: c_insts c2 ++ [f]) with ((alloc :: c_insts c2) ++ [f]).
    replace (pred (length ((alloc :: c_insts c2) ++ [f]))) with (length (alloc :: c_insts c2))
      by (rewrite length_app; cbn; lia).
    apply nth_error_last. }
  unfold invoke in Hi. cbn [step] in Hi. rewrite Ef in Hi. cbn in Hi.
  destruct F as [|F]; [discriminate |]. rewrite exec_S in Hi.
  set (s0 := mk_state (map default_val (c_locals c2)) g m) in *.
  assert (Hm0 : map typeof (s_locals s0) = c_locals c2) by apply typeof_defaults.
  assert (W : wp M (exec F M) (cd ++ cm) s0 []
                 (fun s' st' => exists v ws, run_prog p [] = Some v /\ st' = rev ws /\ sval t ws v)).
  { apply wp_app. eapply wp_mono; [| apply (W1 M (exec F M) [] s0 [] (c_locals c2))];
      [| eapply grows_trans; [exact G2 | exists []; rewrite app_nil_r; reflexivity] | exact Hm0
       | constructor].
    intros s1 st1 [-> [Hm1 [_ [_ [G' [Ed He]]]]]].
    eapply wp_mono; [| apply (W2 M (exec F M) G' [] s1 [] (c_locals c2))];
      [| exists []; rewrite app_nil_r; reflexivity | exact Hm1 | exact He | constructor
       | exact B1 | constructor].
    intros s2 st2 [_ [_ [_ [_ [v [ws [Ev [-> Sv]]]]]]]]. exists v, ws.
    split; [unfold run_prog; rewrite Ed; exact Ev |]. split; [apply app_nil_r | exact Sv]. }
  unfold wp in W.
  destruct (seq (step M (exec F M)) (cd ++ cm) s0 []) as [s1 st1 | [|k] s1 st1 | s1 st1 | |] eqn:Es;
    cbn in Hi; try discriminate; try contradiction.
  destruct W as [v [ws [Er [-> Sv]]]].
  destruct (Nat.eqb_spec (length (rev ws)) (length (flat t))) as [L | L]; [| discriminate].
  injection Hi as _ <-. exists v. split; [exact Er |]. rewrite app_nil_r, rev_involutive. exact Sv.
Qed.
