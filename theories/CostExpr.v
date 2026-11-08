(** * CostExpr: what evaluating an expression costs, and a compiled one

    [ecost E e] is the cost of [eval E e] in [Expr.eval_b]'s model (one unit
    per node and per fold step, an operator's operands' words or bytes),
    written as a function: [ecost_costs] shows it is exactly [eval_b]'s
    cost, so [Bound.ebound] bounds it ([ecost_ebound]).

    [ccost sv e] is the cost of the compiled expressions plans run
    ([Plan.ceval]), the same model with a slot read costing its position. A
    compiled expression costs at most a constant times its source
    ([ccost_cexp]): the constant is the longest slot list it reads. *)

From Stdlib Require Import String List Arith Lia ZArith.
From OC Require Import Types Order Expr Rules Cost Bound Plan.
Import ListNotations.
Set Default Timeout 120.

(** ** Operators *)

Fixpoint veq_c (x y : value) {struct x} : nat :=
  1 + match x, y with
      | VInt p, VInt _ => zwords p
      | VStr s, VStr _ => String.length s
      | VPair a1 a2, VPair c1 c2 => veq_c a1 c1 + if value_eqb a1 c1 then veq_c a2 c2 else 0
      | VCons a1 a2, VCons c1 c2 => veq_c a1 c1 + if value_eqb a1 c1 then veq_c a2 c2 else 0
      | VInl a, VInl c => veq_c a c
      | VInr a, VInr c => veq_c a c
      | _, _ => 0
      end.

Fixpoint strs_c (v : value) : nat :=
  1 + match v with
      | VCons (VStr s) t => String.length s + strs_c t
      | _ => 0
      end.

Definition uc (o : unop) (v : value) : nat :=
  match o, v with
  | ONeg, VInt z => zwords z
  | OCharLen, VStr s => String.length s
  | OShow, VInt z => show_cost (zwords z)
  | OEscape, VStr s => 2 * String.length s
  | OParseInt, VStr s => parse_cost (String.length s)
  | OChars, VStr s => 10 * String.length s
  | OLower, VStr s => 2 * String.length s
  | OUpper, VStr s => 2 * String.length s
  | OJoin, v => strs_c v
  | OFromByte, _ | ORev, _ | OSha256, _ => match eval_unop o v with Some r => vbytes v + vbytes r | None => 0 end
  | _, _ => 0
  end.

Definition bc (o : binop) (x y : value) : nat :=
  match o, x, y with
  | OAdd, VInt p, VInt q => zwords p + zwords q
  | OSub, VInt p, VInt q => zwords p + zwords q
  | OMul, VInt p, VInt q => zwords p * zwords q + zwords p + zwords q
  | ODiv, VInt p, VInt q => zwords p * zwords q + zwords p + zwords q
  | OMod, VInt p, VInt q => zwords p * zwords q + zwords p + zwords q
  | OLt, VInt p, VInt q => zwords p + zwords q
  | OLe, VInt p, VInt q => zwords p + zwords q
  | OEq, x, y => veq_c x y
  | OConcat, VStr s, VStr t => String.length s + String.length t
  | OPrefix, VStr s, VStr _ => String.length s
  | OSlice, _, _ | OByte, _, _ | OFind, _, _ | OSplit, _, _ | ORepeat, _, _ | OSliceChars, _, _
  | OHmac, _, _ | OPwHash, _, _ =>
      match eval_binop o x y with Some r => vbytes x + vbytes y + vbytes r | None => 0 end
  | _, _, _ => 0
  end.

Lemma costs_eq : forall A (f : nat -> res A) o c c', costs f o c -> c = c' -> costs f o c'.
Proof. intros A f o c c' H <-. exact H. Qed.

Ltac cstep :=
  first [ eapply spend_costs | apply ok_costs | apply stuck_costs ].

Lemma veq_c_costs : forall x y, costs (veq_b x y) (Some (value_eqb x y)) (veq_c x y).
Proof.
  induction x as [| p | p | s | a1 IH1 a2 IH2 | a IH | a IH | | a1 IH1 a2 IH2];
    intros y; destruct y as [| q | q | t | c1 c2 | c | c | | c1 c2];
    cbn [veq_b veq_c];
    try (eapply costs_eq; [cstep; rewrite value_eqb_false by discriminate; cstep | lia]; fail).
  - rewrite value_eqb_refl. eapply costs_eq; [cstep; cstep | lia].
  - replace (value_eqb (VBool p) (VBool q)) with (Bool.eqb p q).
    + eapply costs_eq; [cstep; cstep | lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Bool.eqb_true_iff. split; congruence.
  - replace (value_eqb (VInt p) (VInt q)) with (Z.eqb p q).
    + eapply costs_eq; [cstep; cstep; cstep | lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, Z.eqb_eq. split; congruence.
  - replace (value_eqb (VStr s) (VStr t)) with (String.eqb s t).
    + eapply costs_eq; [cstep; cstep; cstep | lia].
    + apply Bool.eq_true_iff_eq. rewrite value_eqb_iff, String.eqb_eq. split; congruence.
  - rewrite (value_eqb_two VPair) by (intros ? ? ? ? H; inversion H; auto).
    pose proof (IH1 c1) as H1. destruct (value_eqb a1 c1) eqn:E1.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact H1 | exact (IH2 c2)] | cbn; lia].
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact H1 | cstep] | cbn; lia].
  - rewrite (value_eqb_one VInl) by (intros ? ? H; inversion H; auto).
    eapply costs_eq; [cstep; exact (IH c) | lia].
  - rewrite (value_eqb_one VInr) by (intros ? ? H; inversion H; auto).
    eapply costs_eq; [cstep; exact (IH c) | lia].
  - rewrite value_eqb_refl. eapply costs_eq; [cstep; cstep | lia].
  - rewrite (value_eqb_two VCons) by (intros ? ? ? ? H; inversion H; auto).
    pose proof (IH1 c1) as H1. destruct (value_eqb a1 c1) eqn:E1.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact H1 | exact (IH2 c2)] | cbn; lia].
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact H1 | cstep] | cbn; lia].
Qed.

Lemma strs_c_costs : forall v, costs (strs_of_b v) (strs_of v) (strs_c v).
Proof.
  induction v as [| | | | | | | | h IHh t IHt]; cbn [strs_of_b strs_of strs_c];
    try (eapply costs_eq; [cstep; cstep | lia]; fail).
  destruct h; cbn [strs_of_b strs_of]; try (eapply costs_eq; [cstep; cstep | lia]; fail).
  destruct (strs_of t) as [l|] eqn:Et.
  - eapply costs_eq; [cstep; cstep; eapply rbind_some_costs; [exact IHt | cstep] | lia].
  - eapply costs_eq; [cstep; cstep; apply rbind_none_costs; exact IHt | lia].
Qed.

Lemma uc_costs : forall o v, costs (unop_b o v) (eval_unop o v) (uc o v).
Proof.
  intros o v. destruct o.
  11, 13, 14: unfold unop_b, uc, opu; destruct (eval_unop _ v); [eapply costs_eq; [cstep; cstep | lia] | cstep].
  6: { (* join *)
    pose proof (strs_c_costs v) as Hk. unfold unop_b, eval_unop, uc. cbv beta iota.
    destruct (strs_of v) as [l|] eqn:E.
    - eapply costs_eq; [eapply rbind_some_costs; [exact Hk | cstep] | lia].
    - apply rbind_none_costs. exact Hk. }
  all: destruct v; unfold unop_b, eval_unop, uc; cbv beta iota;
    first [ eapply costs_eq; [cstep; cstep | lia] | eapply costs_eq; [cstep | lia] ].
Qed.

Lemma bc_costs : forall o x y, costs (binop_b o x y) (eval_binop o x y) (bc o x y).
Proof.
  intros o x y. destruct o.
  13, 14, 15, 16, 17, 18, 19, 20: unfold binop_b, bc, opb; destruct (eval_binop _ x y); [eapply costs_eq; [cstep; cstep | lia] | cstep].
  8: { (* equality *)
    unfold binop_b, eval_binop, bc. cbv beta iota.
    eapply costs_eq; [eapply rbind_some_costs; [exact (veq_c_costs x y) | cstep] | lia]. }
  all: destruct x, y; unfold binop_b, eval_binop, bc; cbv beta iota;
    first [ eapply costs_eq; [cstep; cstep | lia] | eapply costs_eq; [cstep | lia] ].
Qed.

(** ** Expressions *)

Fixpoint ecost (E : env) (e : expr) {struct e} : nat :=
  1 + match e with
      | EVar _ | EConst _ _ | ENil _ => 0
      | EUn o a => ecost E a + match eval E a with Some va => uc o va | None => 0 end
      | EBin o a d =>
          ecost E a + match eval E a with
                      | Some va => ecost E d + match eval E d with Some vd => bc o va vd | None => 0 end
                      | None => 0
                      end
      | EPair a d => ecost E a + match eval E a with Some _ => ecost E d | None => 0 end
      | ECons a d => ecost E a + match eval E a with Some _ => ecost E d | None => 0 end
      | EFst a | ESnd a | EInl _ a | EInr _ a => ecost E a
      | ECase a x l y r =>
          ecost E a + match eval E a with
                      | Some (VInl w) => ecost ((x, w) :: E) l
                      | Some (VInr w) => ecost ((y, w) :: E) r
                      | _ => 0
                      end
      | EIf c a d =>
          ecost E c + match eval E c with
                      | Some (VBool true) => ecost E a
                      | Some (VBool false) => ecost E d
                      | _ => 0
                      end
      | ELet x a d => ecost E a + match eval E a with Some va => ecost ((x, va) :: E) d | None => 0 end
      | EFold l i x acc body =>
          ecost E l +
          match eval E l with
          | Some vl =>
              ecost E i +
              match eval E i with
              | Some vi =>
                  (fix fc (v : value) : nat :=
                     1 + match v with
                         | VCons h t =>
                             fc t + match fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi t with
                                    | Some va => ecost ((x, h) :: (acc, va) :: E) body
                                    | None => 0
                                    end
                         | _ => 0
                         end) vl
              | None => 0
              end
          | None => 0
          end
      end.

Lemma fold_c_costs : forall (ev : value -> value -> nat -> res value) evo (ec : value -> value -> nat) vi,
  (forall h va, costs (ev h va) (evo h va) (ec h va)) ->
  forall vl, costs (fold_b ev vi vl) (fold_o evo vi vl)
    ((fix fc (v : value) : nat :=
        1 + match v with
            | VCons h t => fc t + match fold_o evo vi t with Some va => ec h va | None => 0 end
            | _ => 0
            end) vl).
Proof.
  intros ev evo ec vi Hev.
  induction vl as [| | | | | | | | h _ t IHt]; cbn [fold_b fold_o];
    try (eapply costs_eq; [cstep; cstep | lia]; fail).
  destruct (fold_o evo vi t) as [va|] eqn:Et.
  - eapply costs_eq; [cstep; eapply rbind_some_costs; [exact IHt | exact (Hev h va)] | lia].
  - eapply costs_eq; [cstep; apply rbind_none_costs; exact IHt | lia].
Qed.

Theorem ecost_costs : forall e E, costs (eval_b E e) (eval E e) (ecost E e).
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros E.
  - cbn [eval_b eval ecost]. destruct (lookup E x); (eapply costs_eq; [cstep; cstep | lia]).
  - cbn [eval_b eval ecost]. eapply costs_eq; [cstep; cstep | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | exact (uc_costs o va)] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha. pose proof (IHd E) as Hd.
    destruct (eval E a) as [va|] eqn:Ea.
    + destruct (eval E d) as [vd|] eqn:Ed.
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |];
                          eapply rbind_some_costs; [exact Hd | exact (bc_costs o va vd)] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |]; apply rbind_none_costs; exact Hd | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha. pose proof (IHd E) as Hd.
    destruct (eval E a) as [va|] eqn:Ea.
    + destruct (eval E d) as [vd|] eqn:Ed.
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |];
                          eapply rbind_some_costs; [exact Hd | cstep] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |]; apply rbind_none_costs; exact Hd | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |]; destruct va; cstep | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha |]; destruct va; cstep | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | cstep] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | cstep] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + destruct va as [| | | | | w | w | |];
        try (eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | cstep] | lia]; fail).
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | exact (IHl ((x, w) :: E))] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | exact (IHr ((y, w) :: E))] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. pose proof (IHc E) as Hc.
    destruct (eval E c) as [vc|] eqn:Ec.
    + destruct vc as [| [|] | | | | | | |];
        try (eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hc | cstep] | lia]; fail).
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hc | exact (IHa E)] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hc | exact (IHd E)] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Hc | lia].
  - cbn [eval_b eval ecost]. pose proof (IHa E) as Ha.
    destruct (eval E a) as [va|] eqn:Ea.
    + eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Ha | exact (IHd ((x, va) :: E))] | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Ha | lia].
  - cbn [eval_b eval ecost]. eapply costs_eq; [cstep; cstep | lia].
  - cbn [eval_b eval ecost]. pose proof (IHh E) as Hh. pose proof (IHtl E) as Ht.
    destruct (eval E h) as [vh|] eqn:Eh.
    + destruct (eval E tl) as [vt|] eqn:Et.
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hh |];
                          eapply rbind_some_costs; [exact Ht | cstep] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hh |]; apply rbind_none_costs; exact Ht | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Hh | lia].
  - rewrite eval_fold_eq. cbn [eval_b ecost]. pose proof (IHl E) as Hl. pose proof (IHi E) as Hi.
    destruct (eval E l) as [vl|] eqn:El.
    + destruct (eval E i) as [vi|] eqn:Ei.
      * pose proof (fold_c_costs (fun h va => eval_b ((x, h) :: (acc, va) :: E) body)
                      (fun h va => eval ((x, h) :: (acc, va) :: E) body)
                      (fun h va => ecost ((x, h) :: (acc, va) :: E) body) vi
                      (fun h va => IHbody ((x, h) :: (acc, va) :: E)) vl) as Hf.
        eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hl |];
                          eapply rbind_some_costs; [exact Hi | exact Hf] | lia].
      * eapply costs_eq; [cstep; eapply rbind_some_costs; [exact Hl |]; apply rbind_none_costs; exact Hi | lia].
    + eapply costs_eq; [cstep; apply rbind_none_costs; exact Hl | lia].
Qed.

(** Costs are unique. *)
Lemma costs_unique : forall A (f : nat -> res A) o o' c c', costs f o c -> costs f o' c' -> c = c'.
Proof.
  intros A f o o' c c' H H'. destruct (Nat.lt_trichotomy c c') as [Hl | [He | Hg]]; [| exact He |].
  - specialize (H' c). rewrite H in H'. unfold run in H'.
    rewrite Nat.leb_refl in H'. replace (Nat.leb c' c) with false in H' by (symmetry; apply Nat.leb_gt; lia).
    destruct o; discriminate.
  - specialize (H c'). rewrite H' in H. unfold run in H.
    rewrite Nat.leb_refl in H. replace (Nat.leb c c') with false in H by (symmetry; apply Nat.leb_gt; lia).
    destruct o'; discriminate.
Qed.

(** [ebound] bounds [ecost]. *)
Theorem ecost_ebound : forall e n G s c E sg, ebound n G e = Some (s, c) -> gfresh n G -> envb G E sg ->
  ecost E e <= beval sg c /\ (forall v, eval E e = Some v -> fits sg v s).
Proof.
  intros e n G s c E sg Hb Hg HE. destruct (ebound_sound e n G s c Hb Hg E sg HE) as [[k [Hk Hle]] Hs].
  split; [| exact Hs]. rewrite (costs_unique _ _ _ _ _ _ (ecost_costs e E) Hk). exact Hle.
Qed.

(** ** Compiled expressions *)

Fixpoint tcost (sv : list value) (e : ctree) {struct e} : nat :=
  1 + match e with
      | CVar i => i
      | CNone | CConst _ | CNil => 0
      | CUn o a => tcost sv a + match teval sv a with Some va => uc o va | None => 0 end
      | CBin o a d =>
          tcost sv a + match teval sv a with
                       | Some va => tcost sv d + match teval sv d with Some vd => bc o va vd | None => 0 end
                       | None => 0
                       end
      | CPair a d => tcost sv a + match teval sv a with Some _ => tcost sv d | None => 0 end
      | CCons a d => tcost sv a + match teval sv a with Some _ => tcost sv d | None => 0 end
      | CFst a | CSnd a | CInl a | CInr a => tcost sv a
      | CCase a l r =>
          tcost sv a + match teval sv a with
                       | Some (VInl w) => tcost (w :: sv) l
                       | Some (VInr w) => tcost (w :: sv) r
                       | _ => 0
                       end
      | CIf c a d =>
          tcost sv c + match teval sv c with
                       | Some (VBool true) => tcost sv a
                       | Some (VBool false) => tcost sv d
                       | _ => 0
                       end
      | CLet a d => tcost sv a + match teval sv a with Some va => tcost (va :: sv) d | None => 0 end
      | CFold l i body =>
          tcost sv l +
          match teval sv l with
          | Some vl =>
              tcost sv i +
              match teval sv i with
              | Some vi =>
                  (fix fc (v : value) : nat :=
                     1 + match v with
                         | VCons h t =>
                             fc t + match fold_o (fun h va => teval (h :: va :: sv) body) vi t with
                                    | Some va => tcost (h :: va :: sv) body
                                    | None => 0
                                    end
                         | _ => 0
                         end) vl
              | None => 0
              end
          | None => 0
          end
      end.

(** How deeply an expression binds: the slots its compiled form may add. *)
Fixpoint bdepth (e : expr) : nat :=
  match e with
  | EVar _ | EConst _ _ | ENil _ => 0
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => bdepth a
  | EBin _ a d | EPair a d | ECons a d => Nat.max (bdepth a) (bdepth d)
  | ECase a _ l _ r => Nat.max (bdepth a) (S (Nat.max (bdepth l) (bdepth r)))
  | EIf c a d => Nat.max (bdepth c) (Nat.max (bdepth a) (bdepth d))
  | ELet _ a d => Nat.max (bdepth a) (S (bdepth d))
  | EFold l i _ _ b => Nat.max (bdepth l) (Nat.max (bdepth i) (S (S (bdepth b))))
  end.

Lemma ceval_fold_eq : forall sv vl vi body,
  (fix go (v : value) : option value :=
     match v with
     | VNil => Some vi
     | VCons h t => match go t with Some va => teval (h :: va :: sv) body | None => None end
     | _ => None
     end) vl = fold_o (fun h va => teval (h :: va :: sv) body) vi vl.
Proof. intros sv vl vi body. induction vl; try reflexivity. cbn [fold_o]. rewrite IHvl2. reflexivity. Qed.

Lemma fold_o_ext : forall f g vi vl, (forall h va, f h va = g h va) -> fold_o f vi vl = fold_o g vi vl.
Proof. intros f g vi vl H. induction vl; cbn [fold_o]; try reflexivity. rewrite IHvl2. destruct (fold_o g vi vl2); auto. Qed.

(** A compiled expression costs at most [K] times its source, for [K] at
    least the longest slot list it reads. *)
Theorem tcost_texp : forall e cx sv K, length sv = length cx -> 1 + length cx + bdepth e <= K ->
  tcost sv (texp cx e) <= K * ecost (combine cx sv) e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros cx sv K Hl HK; cbn [texp tcost ecost bdepth] in *.
  - destruct (slot_of cx x) as [j|] eqn:Hs; cbn [tcost]; [pose proof (slot_of_lt cx x j Hs) |]; nia.
  - nia.
  - rewrite texp_correct by exact Hl. pose proof (IHa cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) a); nia.
  - rewrite !texp_correct by exact Hl.
    pose proof (IHa cx sv K Hl ltac:(lia)). pose proof (IHd cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) a); [destruct (eval (combine cx sv) d) |]; nia.
  - rewrite !texp_correct by exact Hl.
    pose proof (IHa cx sv K Hl ltac:(lia)). pose proof (IHd cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) a); nia.
  - pose proof (IHa cx sv K Hl ltac:(lia)). nia.
  - pose proof (IHa cx sv K Hl ltac:(lia)). nia.
  - pose proof (IHa cx sv K Hl ltac:(lia)). nia.
  - pose proof (IHa cx sv K Hl ltac:(lia)). nia.
  - rewrite texp_correct by exact Hl. pose proof (IHa cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) a) as [[| | | | | w | w | |]|]; try nia.
    + pose proof (IHl (x :: cx) (w :: sv) K ltac:(cbn; lia) ltac:(cbn; lia)). cbn [combine] in *. nia.
    + pose proof (IHr (y :: cx) (w :: sv) K ltac:(cbn; lia) ltac:(cbn; lia)). cbn [combine] in *. nia.
  - rewrite texp_correct by exact Hl. pose proof (IHc cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) c) as [[| [|] | | | | | | |]|]; try nia.
    + pose proof (IHa cx sv K Hl ltac:(lia)). nia.
    + pose proof (IHd cx sv K Hl ltac:(lia)). nia.
  - rewrite texp_correct by exact Hl. pose proof (IHa cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) a) as [va|]; [| nia].
    pose proof (IHd (x :: cx) (va :: sv) K ltac:(cbn; lia) ltac:(cbn; lia)). cbn [combine] in *. nia.
  - nia.
  - rewrite !texp_correct by exact Hl.
    pose proof (IHh cx sv K Hl ltac:(lia)). pose proof (IHtl cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) h); nia.
  - rewrite !texp_correct by exact Hl.
    pose proof (IHl cx sv K Hl ltac:(lia)). pose proof (IHi cx sv K Hl ltac:(lia)).
    destruct (eval (combine cx sv) l) as [vl|]; [| nia].
    destruct (eval (combine cx sv) i) as [vi|]; [| nia].
    assert (Hb : forall h va, tcost (h :: va :: sv) (texp (x :: acc :: cx) body) <=
                              K * ecost ((x, h) :: (acc, va) :: combine cx sv) body)
      by (intros h va; exact (IHbody (x :: acc :: cx) (h :: va :: sv) K ltac:(cbn; lia) ltac:(cbn; lia))).
    assert (Ho : forall t, fold_o (fun h va => teval (h :: va :: sv) (texp (x :: acc :: cx) body)) vi t =
                           fold_o (fun h va => eval ((x, h) :: (acc, va) :: combine cx sv) body) vi t).
    { intros t. apply fold_o_ext. intros h va. rewrite texp_correct by (cbn; lia). reflexivity. }
    assert (Hf : forall v,
      (fix fc (v : value) : nat :=
         1 + match v with
             | VCons h t => fc t + match fold_o (fun h va => teval (h :: va :: sv) (texp (x :: acc :: cx) body)) vi t with
                                   | Some va => tcost (h :: va :: sv) (texp (x :: acc :: cx) body)
                                   | None => 0
                                   end
             | _ => 0
             end) v <=
      K * (fix fc (v : value) : nat :=
         1 + match v with
             | VCons h t => fc t + match fold_o (fun h va => eval ((x, h) :: (acc, va) :: combine cx sv) body) vi t with
                                   | Some va => ecost ((x, h) :: (acc, va) :: combine cx sv) body
                                   | None => 0
                                   end
             | _ => 0
             end) v).
    { induction v as [| | | | | | | | h _ t IHt]; try nia.
      rewrite Ho. destruct (fold_o (fun h va => eval ((x, h) :: (acc, va) :: combine cx sv) body) vi t) as [va|];
        [pose proof (Hb h va) |]; nia. }
    pose proof (Hf vl). nia.
Qed.

(** A compiled expression costs its tree's. *)
Definition ccost (sv : list value) (e : cexpr) : nat := tcost sv (ce_t e).

Theorem ccost_cexp : forall e cx sv K, length sv = length cx -> 1 + length cx + bdepth e <= K ->
  ccost sv (cexp cx e) <= K * ecost (combine cx sv) e.
Proof. intros e cx sv K Hl HK. unfold ccost. rewrite ce_t_cexp. apply tcost_texp; assumption. Qed.
