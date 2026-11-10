(** * Every local a compiled expression writes is one of its own

    [cexp]'s code writes ([local.set], [local.tee], nested in blocks,
    loops and ifs) only locals below the compiler's counter at the end
    ([wbelow (length (c_locals c'))]), and the counter only grows. With
    [GirWasmLoop.wp_above], running an operand's code keeps every local from
    that counter on: the locals a loop sets between its operands. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag
  GirWasmSim GirWasmLoop.
Import ListNotations.

(** Induction on values, inside their lists (as [GirFacts.gv_ind']). *)
Section GvInd.
  Variable P : gv -> Prop.
  Hypotheses (HU : P GU) (HB : forall b, P (GB b)) (HI : forall n, P (GI n)) (HS : forall s, P (GS s))
    (HT : forall l, Forall P l -> P (GT l)) (HInl : forall a, P a -> P (GInl a)) (HInr : forall a, P a -> P (GInr a))
    (HL : forall l, Forall P l -> P (GL l)) (HA : forall l, Forall P l -> P (GA l)) (HRaw : forall v, P (GRaw v))
    (HRef : forall n l, Forall P l -> P (GRef n l)).

  Fixpoint gv_ind2 (g : gv) : P g :=
    let fix go (l : list gv) : Forall P l :=
      match l with [] => Forall_nil P | x :: r => Forall_cons x (gv_ind2 x) (go r) end in
    match g with
    | GU => HU | GB b => HB b | GI n => HI n | GS s => HS s
    | GT l => HT l (go l) | GInl a => HInl a (gv_ind2 a) | GInr a => HInr a (gv_ind2 a)
    | GL l => HL l (go l) | GA l => HA l (go l) | GRaw v => HRaw v | GRef n l => HRef n l (go l)
    end.
End GvInd.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

Notation wbres a code b :=
  ((length (c_locals a) <= length (c_locals b))%nat /\ forallb (wbelow (length (c_locals b))) code = true).

(** ** Code fragments *)

Lemma wb_set : forall n k, (k < n)%nat -> wbelow n (ILocalSet k) = true.
Proof. intros n k H. cbn. apply Nat.ltb_lt. exact H. Qed.

Lemma wb_tee : forall n k, (k < n)%nat -> wbelow n (ILocalTee k) = true.
Proof. intros n k H. cbn. apply Nat.ltb_lt. exact H. Qed.

Ltac lit :=
  repeat match goal with
  | |- true = true => reflexivity
  | |- (_ < _)%nat => lia
  | |- forallb (wbelow _) (_ ++ _) = true => rewrite forallb_app; apply andb_true_intro; split
  | |- forallb _ [] = true => reflexivity
  | |- forallb _ (_ :: _) = true => cbn [forallb]
  | |- Nat.ltb _ _ = true => apply Nat.ltb_lt
  | |- _ && _ = true => apply andb_true_intro; split
  | |- wbelow _ (ILocalSet _) = true => apply wb_set
  | |- wbelow _ (ILocalTee _) = true => apply wb_tee
  | |- wbelow _ (IIf _ _ _) = true => cbn [wbelow]
  | |- wbelow _ (IBlock _ _) = true => cbn [wbelow]
  | |- wbelow _ (ILoop _ _) = true => cbn [wbelow]
  | |- wbelow _ _ = true => reflexivity
  end.

Lemma get_vars_wb : forall n k m, forallb (wbelow n) (get_vars k m) = true.
Proof.
  intros n k m. unfold get_vars. generalize (List.seq k m). intros l.
  induction l as [|x l IH]; [reflexivity | exact IH].
Qed.

Lemma set_vars_wb : forall n k m, (k + m <= n)%nat -> forallb (wbelow n) (set_vars k m) = true.
Proof.
  intros n k m H. unfold set_vars. apply forallb_forall. intros x Hx.
  apply in_map_iff in Hx as [j [<- Hj]]. rewrite <- in_rev in Hj. apply in_seq in Hj.
  apply wb_set. lia.
Qed.

Lemma load_at_wb : forall n kp off t, forallb (wbelow n) (load_at kp off t) = true.
Proof. intros. destruct t; reflexivity. Qed.

Lemma store_at_wb : forall n kp off t k, forallb (wbelow n) (store_at kp off t k) = true.
Proof. intros. destruct t; reflexivity. Qed.

Lemma coerce_wb : forall n a t k, (k + length (flat t) <= n)%nat -> forallb (wbelow n) (coerce a t k) = true.
Proof. intros n a t k H. destruct a, t; try reflexivity. cbn in H. unfold coerce. lit. Qed.

Lemma alloc_into_wb : forall n m kp, (kp < n)%nat -> forallb (wbelow n) (alloc_into m kp) = true.
Proof. intros. unfold alloc_into. destruct (m <? 2 ^ 32)%N; [lit | reflexivity]. Qed.

Lemma alloc_dyn_wb : forall n kn kp, (kp < n)%nat -> forallb (wbelow n) (alloc_dyn kn kp) = true.
Proof. intros. unfold alloc_dyn. lit. Qed.

Lemma range_check_wb : forall n kr, (kr < n)%nat -> forallb (wbelow n) (range_check kr) = true.
Proof. intros. unfold range_check. lit. Qed.

Lemma store_fields_wb : forall n kp ts off ks, forallb (wbelow n) (store_fields kp off ts ks) = true.
Proof.
  intros n kp ts. induction ts as [|t ts IH]; intros off ks; [reflexivity |].
  destruct ks as [|k ks]; [reflexivity |]. cbn [store_fields].
  rewrite forallb_app, store_at_wb, IH. reflexivity.
Qed.

Lemma set_all_wb : forall n m ts ks, (m <= n)%nat ->
  Forall2 (fun t k => (k + length (flat t) <= m)%nat) ts ks -> forallb (wbelow n) (set_all ts ks) = true.
Proof.
  intros n m ts ks L F. induction F as [|t k ts ks Hk F IH]; [reflexivity |].
  cbn [set_all]. rewrite forallb_app, IH. apply set_vars_wb. unfold nflat. lia.
Qed.

Lemma forallb_flat_map : forall {A B} (f : B -> bool) (g : A -> list B) l,
  forallb f (flat_map g l) = forallb (fun x => forallb f (g x)) l.
Proof. intros. induction l as [|x l IH]; [reflexivity |]. cbn [flat_map forallb]. rewrite forallb_app, IH. reflexivity. Qed.

Ltac wbstep :=
  match goal with
  | |- _ /\ _ => split
  | |- true = true => reflexivity
  | |- (_ <= _)%nat => lia
  | |- (_ < _)%nat => lia
  | H : forallb (wbelow ?m) ?x = true |- forallb (wbelow ?n) ?x = true =>
      apply (wbelows_mono m n x); [lia | exact H]
  | H : Forall2 _ ?ts ?ks |- forallb (wbelow _) (set_all ?ts ?ks) = true =>
      eapply (set_all_wb _ _ ts ks); [| exact H]
  | |- forallb (wbelow _) (_ ++ _) = true => rewrite forallb_app; apply andb_true_intro; split
  | |- forallb _ [] = true => reflexivity
  | |- forallb _ (_ :: _) = true => cbn [forallb]
  | |- Nat.ltb _ _ = true => apply Nat.ltb_lt
  | |- _ && _ = true => apply andb_true_intro; split
  | |- forallb (wbelow _) (get_vars _ _) = true => apply get_vars_wb
  | |- forallb (wbelow _) (set_vars _ _) = true => apply set_vars_wb
  | |- forallb (wbelow _) (load_at _ _ _) = true => apply load_at_wb
  | |- forallb (wbelow _) (store_at _ _ _ _) = true => apply store_at_wb
  | |- forallb (wbelow _) (store_fields _ _ _ _) = true => apply store_fields_wb
  | |- forallb (wbelow _) (coerce _ _ _) = true => apply coerce_wb
  | |- forallb (wbelow _) (alloc_into _ _) = true => apply alloc_into_wb
  | |- forallb (wbelow _) (alloc_dyn _ _) = true => apply alloc_dyn_wb
  | |- forallb (wbelow _) (range_check _) = true => apply range_check_wb
  | |- wbelow _ (ILocalSet _) = true => apply wb_set
  | |- wbelow _ (ILocalTee _) = true => apply wb_tee
  | |- wbelow _ (IIf _ _ _) = true => cbn [wbelow]
  | |- wbelow _ (IBlock _ _) = true => cbn [wbelow]
  | |- wbelow _ (ILoop _ _) = true => cbn [wbelow]
  | |- wbelow _ _ = true => reflexivity
  end.

Lemma map_code_wb : forall n th kn ki kd kq kv kb pre ch,
  (ki < n)%nat -> (kd < n)%nat -> (kq < n)%nat -> (kb < n)%nat -> (kv + length (flat th) <= n)%nat ->
  forallb (wbelow n) pre = true -> forallb (wbelow n) ch = true ->
  forallb (wbelow n) (map_code th kn ki kd kq kv kb pre ch) = true.
Proof. intros. unfold map_code, nflat. repeat wbstep. Qed.

Lemma concat_code_wb : forall n ks kt kn kp kd,
  (kt < n)%nat -> (kn < n)%nat -> (kp < n)%nat -> (kd < n)%nat ->
  forallb (wbelow n) (concat_code ks kt kn kp kd) = true.
Proof.
  intros. unfold concat_code. rewrite !forallb_app, !forallb_flat_map.
  repeat (apply andb_true_intro; split).
  all: try match goal with |- forallb (fun _ => _) _ = true => apply forallb_forall; intros ? _; cbn beta end.
  all: repeat wbstep.
Qed.

Ltac wbt :=
  repeat first
    [ match goal with
      | |- forallb (wbelow _) (map_code _ _ _ _ _ _ _ _ _) = true => apply map_code_wb
      | |- forallb (wbelow _) (concat_code _ _ _ _ _) = true => apply concat_code_wb
      end
    | wbstep ].

Ltac simp := unfold nflat, add_data, add_inst in *; cbn [c_locals c_data c_insts fst snd] in *;
  rewrite ?length_app in *; cbn [flat length] in *; rewrite ?length_app in *; cbn [length] in *.

(** ** Fresh locals and the values built in them *)

Lemma fresh_many_wb : forall ts c ks c', fresh_many ts c = (ks, c') ->
  (length (c_locals c) <= length (c_locals c'))%nat /\
  Forall2 (fun t k => (k + length (flat t) <= length (c_locals c'))%nat) ts ks.
Proof.
  induction ts as [|t ts IH]; intros c ks c' H; cbn [fresh_many] in H.
  - injection H as <- <-. split; [lia | constructor].
  - unfold fresh in H. cbn beta iota zeta in H.
    destruct (fresh_many ts (mk_cst (c_locals c ++ flat t) (c_data c) (c_insts c))) as [ks0 c2] eqn:E.
    injection H as <- <-. destruct (IH _ _ _ E) as [L F]. cbn [c_locals] in L. rewrite length_app in L.
    split; [lia |]. constructor; [lia | exact F].
Qed.

Lemma mk_record_wb : forall ts c mk c', mk_record ts c = (mk, c') -> wbres c mk c'.
Proof.
  intros ts c mk c' H. unfold mk_record, fresh_vt in H.
  destruct (fresh_many ts c) as [ks c1] eqn:E. injection H as <- <-.
  destruct (fresh_many_wb _ _ _ _ E) as [L F]. simp. wbt.
Qed.

Lemma mk_sum_wb : forall tag t c mk c', mk_sum tag t c = (mk, c') -> wbres c mk c'.
Proof.
  intros tag t c mk c' H. unfold mk_sum, fresh, fresh_vt in H. cbn beta iota zeta in H.
  injection H as <- <-. simp. wbt.
Qed.

Lemma mk_cell_wb : forall te c mk c', mk_cell te c = (mk, c') -> wbres c mk c'.
Proof.
  intros te c mk c' H. unfold mk_cell, fresh, fresh_vt in H. cbn beta iota zeta in H.
  injection H as <- <-. simp. wbt.
Qed.

Lemma view_flat_wb : forall n ats ks ks',
  Forall2 (fun t k => (k + length (flat t) <= n)%nat) (map as_arr ats) ks' ->
  forallb (wbelow n) (flat_map (fun x => let '(t, (k, k')) := x in get_vars k (nflat t) ++ coerce t (as_arr t) k')
                        (combine ats (combine ks ks'))) = true.
Proof.
  induction ats as [|a ats IH]; intros ks ks' F; [reflexivity |].
  destruct ks as [|k ks]; [reflexivity |]. destruct ks' as [|k' ks']; [reflexivity |].
  cbn [map] in F. inversion F as [|? ? ? ? Hk Fr]; subst.
  cbn [combine flat_map]. rewrite !forallb_app. rewrite (IH _ _ Fr), get_vars_wb, coerce_wb by exact Hk.
  reflexivity.
Qed.

Lemma view_args_wb : forall ats c vc c', view_args ats c = (vc, c') -> wbres c vc c'.
Proof.
  intros ats c vc c' H. unfold view_args in H.
  destruct (fresh_many ats c) as [ks c1] eqn:E1. destruct (fresh_many (map as_arr ats) c1) as [ks' c2] eqn:E2.
  injection H as <- <-.
  destruct (fresh_many_wb _ _ _ _ E1) as [L1 F1]. destruct (fresh_many_wb _ _ _ _ E2) as [L2 F2].
  split; [lia |]. rewrite forallb_app. apply andb_true_intro. split.
  - exact (set_all_wb _ _ _ _ L2 F1).
  - exact (view_flat_wb _ _ _ _ F2).
Qed.

Lemma int_op_wb : forall o c code c', int_op o c = Some (code, c') -> wbres c code c'.
Proof.
  intros o c code c' H. unfold int_op, fresh_vt in H. cbn beta iota zeta in H.
  destruct o; try discriminate; injection H as <- <-; simp; wbt.
Qed.

Lemma mul_rounds_wb : forall n kx ky kr kt km k, (kr < n)%nat -> (kt < n)%nat ->
  forallb (wbelow n) (mul_rounds kx ky kr kt km k) = true.
Proof.
  intros n kx ky kr kt km k Hr Ht. induction k as [|k IH]; [reflexivity |].
  cbn [mul_rounds]. rewrite forallb_app, IH. unfold mul_round, add_fix. lit.
Qed.

Lemma mod_code_wb : forall n ks km kt kx ky kr t code, (kt < n)%nat -> (kx < n)%nat -> (ky < n)%nat -> (kr < n)%nat ->
  mod_code ks km kt kx ky kr t = Some code -> forallb (wbelow n) code = true.
Proof.
  intros n ks km kt kx ky kr t. induction t; intros code Ht Hx Hy Hr H; cbn [mod_code] in H; try discriminate.
  - destruct (nth_error ks i); [| discriminate]. injection H as <-. unfold neg_fix. lit.
  - destruct (mod_code ks km kt kx ky kr t1) as [ca|] eqn:E1; [| discriminate].
    destruct (mod_code ks km kt kx ky kr t2) as [cb|] eqn:E2; [| discriminate].
    pose proof (IHt1 _ Ht Hx Hy Hr eq_refl) as W1. pose proof (IHt2 _ Ht Hx Hy Hr eq_refl) as W2.
    destruct o; try discriminate; injection H as <-; rewrite !forallb_app, W1, W2; cbn [andb];
      unfold add_fix, neg_fix, mul_mod; lit; apply mul_rounds_wb; assumption.
Qed.

Lemma mod_tmpl_wb : forall ks a j c code c', mod_tmpl ks a j c = Some (code, c') -> wbres c code c'.
Proof.
  intros ks a j c code c' H. unfold mod_tmpl, fresh_vt in H. destruct (nth_error ks j) as [km|]; [| discriminate].
  cbn beta iota zeta in H.
  destruct (mod_code _ _ _ _ _ _ _) as [code0|] eqn:E; [| discriminate]. injection H as <- <-.
  assert (W := fun n H1 H2 H3 H4 => mod_code_wb n _ _ _ _ _ _ _ _ H1 H2 H3 H4 E).
  simp. split; [lia |]. lit. apply W; lia.
Qed.

Lemma tmpl_code_wb : forall ks t c code c', tmpl_code ks t c = Some (code, c') -> wbres c code c'.
Proof.
  intros ks t. induction t; intros c code c' H; cbn [tmpl_code] in H; try discriminate.
  - destruct (nth_error ks i); [| discriminate]. injection H as <- <-. split; [lia | reflexivity].
  - destruct (mod_form o t1 t2) as [j|]; [exact (mod_tmpl_wb _ _ _ _ _ _ H) |].
    destruct (tmpl_code ks t1 c) as [[ca c1]|] eqn:E1; [| discriminate].
    destruct (tmpl_code ks t2 c1) as [[cb c2]|] eqn:E2; [| discriminate].
    destruct (int_op o c2) as [[co c3]|] eqn:E3; [| discriminate].
    injection H as <- <-.
    destruct (IHt1 _ _ _ E1). destruct (IHt2 _ _ _ E2). destruct (int_op_wb _ _ _ _ E3). wbt.
Qed.

(** One [match] of a compiler result in [H], destructed: [cexp] calls and
    [acc_fix] first (so a [match] on a [match] is never destructed whole),
    then any other scrutinee. *)
Ltac dm H :=
  match type of H with
  | context [match cexp ?L ?db ?Gs ?Rs ?e ?c with _ => _ end] =>
      let E := fresh "E" in destruct (cexp L db Gs Rs e c) as [[[? ?] ?]|] eqn:E
  | context [match acc_fix ?n ?f ?t with _ => _ end] =>
      let E := fresh "E" in destruct (acc_fix n f t) eqn:E
  | context [match ?x with _ => _ end] =>
      tryif is_var x then destruct x else (let E := fresh "E" in destruct x eqn:E)
  end.

Ltac dms H := repeat (dm H; try discriminate H; cbn beta iota zeta in H).

Section Writes.

Variable L : prim_lib.
Variable db : N.

Lemma lib_call_wb : forall p ats c rt cp c', lib_call L p ats c = Some (rt, cp, c') -> wbres c cp c'.
Proof.
  intros p ats c rt cp c' H. unfold lib_call in H.
  destruct (pl_inst L p ats) as [[rt0 f]|]; [| discriminate]. injection H as <- <- <-.
  unfold add_inst. cbn [c_locals]. split; [lia | reflexivity].
Qed.

Lemma cprim0_wb : forall p ats c rt cp c', cprim0 L p ats c = Some (rt, cp, c') -> wbres c cp c'.
Proof.
  intros p ats c rt cp c' H. unfold cprim0 in H.
  destruct (existsb (gty_eqb YBot) ats). { injection H as <- <- <-. split; [lia | reflexivity]. }
  unfold fresh_vt in H. cbn beta iota zeta in H. dms H.
  all: first [ exact (lib_call_wb _ _ _ _ _ _ H) | injection H; intros; subst ].
  all: repeat match goal with
         | E : int_op _ _ = Some _ |- _ => destruct (int_op_wb _ _ _ _ E); clear E
         | E : tmpl_code _ _ _ = Some _ |- _ => destruct (tmpl_code_wb _ _ _ _ _ E); clear E
         | E : fresh_many _ _ = (_, _) |- _ => destruct (fresh_many_wb _ _ _ _ E); clear E
         end.
  all: simp; wbt.
Qed.

Lemma cprim_wb : forall p ats c rt cp c', cprim L p ats c = Some (rt, cp, c') -> wbres c cp c'.
Proof.
  intros p ats c rt cp c' H. unfold cprim in H.
  destruct (reads_tables p && existsb is_ref ats).
  - destruct (view_args ats c) as [vc c1] eqn:E1.
    destruct (cprim0 L p (map as_arr ats) c1) as [[[rt0 cp0] c2]|] eqn:E2; [| discriminate].
    injection H as <- <- <-.
    destruct (view_args_wb _ _ _ _ E1). destruct (cprim0_wb _ _ _ _ _ _ E2). wbt.
  - exact (cprim0_wb _ _ _ _ _ _ H).
Qed.

(** Constants. *)
Lemma cconst_wb : forall g c t code c', cconst db g c = Some (t, code, c') -> wbres c code c'.
Proof.
  intros g. induction g as [| b | n | s | l IH | a IH | a IH | l IH | l IH | w | rn rl IHr] using gv_ind2;
    intros c t code c' H; cbn [cconst] in H; try discriminate.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - injection H as <- <- <-. split; [lia | reflexivity].
  - destruct (in_range n); [| discriminate]. injection H as <- <- <-. split; [lia | reflexivity].
  - match type of H with context [if ?b then _ else _] => destruct b end; [| discriminate].
    injection H as <- <- <-. unfold add_data. cbn [c_locals]. split; [lia | reflexivity].
  - (* a tuple *)
    match type of H with context [match ?x with _ => _ end] => destruct x as [[[ts codes] c1]|] eqn:Eg end;
      [| discriminate].
    destruct (mk_record ts c1) as [mk c2] eqn:Em. injection H as <- <- <-.
    assert (W : wbres c codes c1).
    { clear Em. revert c ts codes c1 Eg. induction IH as [|x r Px Pr IHr]; intros c0 ts codes c1 Eg;
        cbn beta iota zeta in Eg.
      - injection Eg as <- <- <-. split; [lia | reflexivity].
      - destruct (cconst db x c0) as [[[tx cx] c5]|] eqn:E1; [| discriminate].
        match type of Eg with context [match ?y with _ => _ end] => destruct y as [[[ts' cr] c6]|] eqn:E2 end;
          [| discriminate].
        injection Eg as <- <- <-. destruct (Px _ _ _ _ E1). destruct (IHr _ _ _ _ E2). wbt. }
    destruct W. destruct (mk_record_wb _ _ _ _ Em). wbt.
  - destruct (cconst db a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 0 ta c1) as [mk c2] eqn:Em. injection H as <- <- <-.
    destruct (IH _ _ _ _ E1). destruct (mk_sum_wb _ _ _ _ _ Em). wbt.
  - destruct (cconst db a c) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    destruct (mk_sum 1 ta c1) as [mk c2] eqn:Em. injection H as <- <- <-.
    destruct (IH _ _ _ _ E1). destruct (mk_sum_wb _ _ _ _ _ Em). wbt.
  - (* a list *)
    revert c t code c' H. induction IH as [|x r Px Pr IHr]; intros c0 t code c' H; cbn beta iota zeta in H.
    + injection H as <- <- <-. split; [lia | reflexivity].
    + destruct (cconst db x c0) as [[[tx cx] c2]|] eqn:E1; [| discriminate].
      match type of H with context [match ?y with _ => _ end] => destruct y as [[[tr cr] c3]|] eqn:E2 end;
        [| discriminate].
      destruct (elem tr) as [te|]; [| discriminate]. destruct (join tx te) as [te'|]; [| discriminate].
      destruct (mk_cell te' c3) as [mk c4] eqn:Em. injection H as <- <- <-.
      destruct (Px _ _ _ _ E1). destruct (IHr _ _ _ _ E2). destruct (mk_cell_wb _ _ _ _ Em). wbt.
Qed.

(** ** Expressions *)

Definition Pc (e : ge) : Prop :=
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> wbres c code c'.

Lemma cexps_wb : forall Gs Rs es c ts codes c', Forall Pc es ->
  cexps L db Gs Rs es c = Some (ts, codes, c') -> wbres c codes c'.
Proof.
  intros Gs Rs es. induction es as [|e es IH]; intros c ts codes c' F H; cbn [cexps] in H.
  - injection H as <- <- <-. split; [lia | reflexivity].
  - inversion F as [|? ? Pe Fr]; subst.
    destruct (cexp L db Gs Rs e c) as [[[t code] c1]|] eqn:E1; [| discriminate].
    destruct (cexps L db Gs Rs es c1) as [[[ts' codes'] c2]|] eqn:E2; [| discriminate].
    injection H as <- <- <-. destruct (Pe _ _ _ _ _ _ E1). destruct (IH _ _ _ _ Fr E2). wbt.
Qed.

Lemma cexp_with : forall Gs Rs es b c, cexp L db Gs Rs (XWith es b) c =
  (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
   let (ks, c2) := fresh_many ts c1 in
   do '(tb, cb, c3) <- cexp L db Gs (combine ts ks) b c2;
   Some (tb, codes ++ set_all ts ks ++ cb, c3)).
Proof. intros. cbn [cexp]. fold_cexps L db Gs Rs. reflexivity. Qed.

Lemma cexp_tup : forall Gs Rs es c, cexp L db Gs Rs (XTup es) c =
  (do '(ts, codes, c1) <- cexps L db Gs Rs es c;
   let (mk, c2) := mk_record ts c1 in
   Some (YT ts, codes ++ mk, c2)).
Proof. intros. cbn [cexp]. fold_cexps L db Gs Rs. reflexivity. Qed.

Lemma cexps_cons : forall Gs Rs e es c, cexps L db Gs Rs (e :: es) c =
  (do '(t, code, c1) <- cexp L db Gs Rs e c;
   do '(ts, codes, c2) <- cexps L db Gs Rs es c1;
   Some (t :: ts, code ++ codes, c2)).
Proof. reflexivity. Qed.

Lemma cexps_nil : forall Gs Rs c, cexps L db Gs Rs [] c = Some ([], [], c).
Proof. reflexivity. Qed.

Lemma fix_cexps : forall Gs Rs l c,
  (fix cexps (es : list ge) (c : cst) : option (list gty * list instr * cst) :=
     match es with
     | [] => Some ([], [], c)
     | e :: es' =>
         do '(t, code, c1) <- cexp L db Gs Rs e c;
         do '(ts, codes, c2) <- cexps es' c1;
         Some (t :: ts, code ++ codes, c2)
     end) l c = cexps L db Gs Rs l c.
Proof.
  intros Gs Rs l. induction l as [|e l IH]; intros c; [reflexivity |].
  rewrite cexps_cons. cbn beta iota zeta.
  destruct (cexp L db Gs Rs e c) as [[[t code] c1]|]; [rewrite IH |]; reflexivity.
Qed.

Lemma cexp_prim_gen : forall Gs Rs p es c, (forall a b, ~ (p = PBin OConcat /\ es = [a; b])) ->
  cexp L db Gs Rs (XPrim p es) c =
  (do '(ats, codes, c1) <- cexps L db Gs Rs es c;
   do '(rt, cp, c2) <- cprim L p ats c1;
   Some (rt, codes ++ cp, c2)).
Proof.
  intros Gs Rs p es c H. destruct p; try destruct o;
    try (cbn [cexp]; fold_cexps L db Gs Rs; reflexivity).
  destruct es as [|a [|b [|x r]]]; [| | exfalso; apply (H a b); split; reflexivity |];
    cbn [cexp];
    repeat first [ rewrite fix_cexps | rewrite cexps_cons | rewrite cexps_nil
                 | match goal with |- context [match cexp ?L ?db ?Gs ?Rs ?e ?c with _ => _ end] =>
                     destruct (cexp L db Gs Rs e c) as [[[? ?] ?]|] end ];
    reflexivity.
Qed.

End Writes.

(** [cexp]'s chain of concatenation operands, named. *)
Section Chain.
Variable L : prim_lib.
Variable db : N.
Variables Gs Rs : list (gty * nat).

Fixpoint chainf (e : ge) (c : cst) {struct e} : option (list nat * list instr * cst) :=
  match e with
  | XPrim (PBin OConcat) [x; y] =>
      do '(kx, cx, c1) <- chainf x c;
      do '(ky, cy, c2) <- chainf y c1;
      Some (kx ++ ky, cx ++ cy, c2)
  | _ =>
      do '(t, code, c1) <- cexp L db Gs Rs e c;
      if gty_eqb t YS then
        let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
      else if gty_eqb t YBot then
        let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2)
      else None
  end.

End Chain.

Section Writes2.

Variable L : prim_lib.
Variable db : N.

Lemma cexp_concat : forall Gs Rs a b c, cexp L db Gs Rs (XPrim (PBin OConcat) [a; b]) c =
  (do '(ks, codes, c1) <- chainf L db Gs Rs a c;
   do '(ks', codes', c2) <- chainf L db Gs Rs b c1;
   if (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N then
   let (kt, c3) := fresh_vt I64 c2 in
   let (kn, c4) := fresh_vt I32 c3 in
   let (kp, c5) := fresh_vt I32 c4 in
   let (kd, c6) := fresh_vt I32 c5 in
   Some (YS, codes ++ codes' ++ concat_code (ks ++ ks') kt kn kp kd, c6)
   else None).
Proof. intros. reflexivity. Qed.

Lemma chainf_concat : forall Gs Rs x y c, chainf L db Gs Rs (XPrim (PBin OConcat) [x; y]) c =
  (do '(kx, cx, c1) <- chainf L db Gs Rs x c;
   do '(ky, cy, c2) <- chainf L db Gs Rs y c1;
   Some (kx ++ ky, cx ++ cy, c2)).
Proof. intros. reflexivity. Qed.

Lemma chainf_other : forall Gs Rs e c, (forall x y, e <> XPrim (PBin OConcat) [x; y]) ->
  chainf L db Gs Rs e c =
  (do '(t, code, c1) <- cexp L db Gs Rs e c;
   if gty_eqb t YS then let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
   else if gty_eqb t YBot then let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2) else None).
Proof.
  intros Gs Rs e c H. destruct e; try reflexivity. destruct p; try reflexivity. destruct o; try reflexivity.
  destruct es as [|x [|y [|z r]]]; try reflexivity. exfalso. eapply H. reflexivity.
Qed.

Definition Pch (e : ge) : Prop :=
  forall Gs Rs c ks code c', chainf L db Gs Rs e c = Some (ks, code, c') -> wbres c code c'.

Definition Psub (e : ge) : Prop := match e with XCons h _ => Pc L db h | _ => True end.

Definition Pall (e : ge) : Prop := Pc L db e /\ Psub e /\ Pch e.

Lemma Pch_of : forall e, Pc L db e -> (forall x y, e <> XPrim (PBin OConcat) [x; y]) -> Pch e.
Proof.
  intros e HP Hne Gs Rs c ks code c' H. rewrite chainf_other in H by exact Hne.
  destruct (cexp L db Gs Rs e c) as [[[t0 code0] c1]|] eqn:E; [| discriminate].
  destruct (gty_eqb t0 YS); [| destruct (gty_eqb t0 YBot); [| discriminate]];
    unfold fresh in H; cbn beta iota zeta in H;
    injection H as <- <- <-; destruct (HP _ _ _ _ _ _ E); simp; wbt.
Qed.

Ltac use_ih :=
  repeat match goal with
  | E : cexp _ _ _ _ ?e _ = Some _, P : Pc _ _ ?e |- _ =>
      let W := fresh "W" in pose proof (P _ _ _ _ _ _ E) as W; clear E; destruct W
  | E : cexps _ _ _ _ ?es _ = Some _, P : Forall (Pc _ _) ?es |- _ =>
      let W := fresh "W" in pose proof (cexps_wb _ _ _ _ _ _ _ _ _ P E) as W; clear E; destruct W
  | E : chainf _ _ _ _ ?e _ = Some _, P : Pch ?e |- _ =>
      let W := fresh "W" in pose proof (P _ _ _ _ _ _ E) as W; clear E; destruct W
  | E : cprim _ _ _ _ = Some _ |- _ =>
      let W := fresh "W" in pose proof (cprim_wb _ _ _ _ _ _ _ E) as W; clear E; destruct W
  | E : cconst _ _ _ = Some _ |- _ =>
      let W := fresh "W" in pose proof (cconst_wb _ _ _ _ _ _ E) as W; clear E; destruct W
  | E : fresh_many _ _ = (_, _) |- _ =>
      let W := fresh "W" in pose proof (fresh_many_wb _ _ _ _ E) as W; clear E; destruct W
  | E : mk_record _ _ = (_, _) |- _ =>
      let W := fresh "W" in pose proof (mk_record_wb _ _ _ _ E) as W; clear E; destruct W
  | E : mk_sum _ _ _ = (_, _) |- _ =>
      let W := fresh "W" in pose proof (mk_sum_wb _ _ _ _ _ E) as W; clear E; destruct W
  | E : mk_cell _ _ = (_, _) |- _ =>
      let W := fresh "W" in pose proof (mk_cell_wb _ _ _ _ E) as W; clear E; destruct W
  end.

Ltac fin H :=
  first [injection H; intros; subst | idtac];
  repeat match goal with S : Psub (XCons ?h _) |- _ => change (Pc L db h) in S end;
  use_ih; simp; wbt.

(* [memo_body] only caches compilation after extraction. Its Rocq definition
   is the identity; expose the body call so [use_ih] can use its write bound. *)
Ltac go_from H := unfold fresh, fresh_vt, memo_body in H; cbn beta iota zeta in H; dms H; fin H.

Ltac split_ih :=
  repeat match goal with
  | H : Forall (fun e => Pall e) ?es |- _ => change (Forall Pall es) in H
  | H : Pall _ |- _ =>
      let a := fresh "PP" in let b := fresh "SS" in let c := fresh "CC" in destruct H as [a [b c]]
  | H : Forall Pall ?es |- _ =>
      let a := fresh "FP" in let b := fresh "FC" in
      assert (a : Forall (Pc L db) es) by (eapply Forall_impl; [| exact H]; intros ? [? _]; assumption);
      assert (b : Forall Pch es) by (eapply Forall_impl; [| exact H]; intros ? [_ [_ ?]]; assumption);
      clear H
  end.

Ltac fin_other :=
  match goal with |- Pall ?e =>
    let HP := fresh "HP" in assert (HP : Pc L db e);
    [| unfold Pall; split; [exact HP | split;
       [ first [ exact I | match goal with |- Psub (XCons ?h _) => change (Pc L db h); assumption end ]
       | apply (Pch_of e HP); intros ? ? ?; discriminate ]]]
  end.

Lemma pall_ok : forall e, Pall e.
Proof.
  intros e. induction e using ge_ind'; split_ih.
  19: { (* XPrim *)
    assert (D : (exists a b, p = PBin OConcat /\ es = [a; b]) \/ (forall a b, ~ (p = PBin OConcat /\ es = [a; b]))).
    { destruct p; try (right; intros ? ? [E _]; discriminate E). destruct o; try (right; intros ? ? [E _]; discriminate E).
      destruct es as [|a [|b [|x r]]]; try (right; intros ? ? [_ E]; discriminate E). left. exists a, b. split; reflexivity. }
    destruct D as [[a [b [-> ->]]] | D].
    - inversion FC as [|? ? Cha Hr]; subst. inversion Hr as [|? ? Chb _]; subst.
      unfold Pall. split; [| split; [exact I |]].
      + intros Gs Rs cc t code c' Hc. rewrite cexp_concat in Hc. go_from Hc.
      + intros Gs Rs cc ks code c' Hc. rewrite chainf_concat in Hc. go_from Hc.
    - assert (HP : Pc L db (XPrim p es)).
      { intros Gs Rs cc t code c' Hc. rewrite cexp_prim_gen in Hc by exact D. go_from Hc. }
      unfold Pall. split; [exact HP | split; [exact I |]].
      apply (Pch_of _ HP). intros x y E. injection E as E1 E2. exact (D x y (conj E1 E2)). }
  all: fin_other; intros Gs Rs cc t code c' Hc.
  all: try (rewrite cexp_with in Hc; go_from Hc; fail).
  all: try (rewrite cexp_tup in Hc; go_from Hc; fail).
  all: cbn [cexp] in Hc; go_from Hc.
Qed.

End Writes2.

Theorem cexp_wbelow : forall L db e Gs Rs c t code c',
  cexp L db Gs Rs e c = Some (t, code, c') ->
  (length (c_locals c) <= length (c_locals c'))%nat /\ forallb (wbelow (length (c_locals c'))) code = true.
Proof.
  intros L db e Gs Rs c t code c' H. destruct (pall_ok L db e) as [HP _]. exact (HP _ _ _ _ _ _ H).
Qed.

Print Assumptions cexp_wbelow.
