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
    admit.
  - (* XPrim *)
    admit.
  - (* XBail *)
    cbn [cexp] in Hc. injection Hc as <- <- <-. split; [reflexivity |]. split; [apply grows_refl |].
    intros. apply wp_trap.
Admitted.
