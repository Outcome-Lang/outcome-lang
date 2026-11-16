(** * Compiling an expression does not inspect unused globals

    Replacement-state definitions use the context preceding all next
    tables. This frame permits their footprint proof to hide the globals
    of already allocated tables without changing the executable code. *)
From Stdlib Require Import List Bool Lia NArith PeanoNat.
From OC Require Import Types Expr Gir GirGen GirFrame GirWasm GirWasmSim
  GirWasmCons GirWasmConcat GirWasmWrites GirFuseView
  WasmSub GirWasmProof GirWasmFrag GirWasmFoot GirWasmFootSim GirWasmFootAll.
Import ListNotations.
Set Default Timeout 60.

Definition globals_below n := GirFuseView.gok (fun i => Nat.ltb i n).

Definition globals_agree {A} n (G1 G2 : list A) :=
  forall i, (i < n)%nat -> nth_error G1 i = nth_error G2 i.

Lemma acc_fix_pointwise : forall fuel f g t,
  (forall x, f x = g x) -> acc_fix fuel f t = acc_fix fuel g t.
Proof.
  induction fuel as [|fuel IH]; intros f g t E; [reflexivity |].
  cbn [acc_fix]. rewrite E.
  destruct (g t) as [u|]; [| reflexivity].
  destruct (sub u t); [reflexivity |].
  destruct (join t u) as [v|]; [apply IH; exact E | reflexivity].
Qed.

Section CompilerFrame.
Variables (L : prim_lib) (db : N) (n : nat) (G1 G2 : list (gty * nat)).
Hypothesis Agree : globals_agree n G1 G2.

Definition cexp_agree (e : ge) := forall Rs c,
  cexp L db G1 Rs e c = cexp L db G2 Rs e c.
Definition cchain_agree (e : ge) := forall Rs c,
  cchain L db G1 Rs e c = cchain L db G2 Rs e c.
Definition chead_agree (e : ge) := match e with XCons h _ => cexp_agree h | _ => True end.

Ltac frame_destruct x :=
  lazymatch x with
  | match ?y with _ => _ end => frame_destruct y
  | _ => let T := type of x in lazymatch T with ge => fail 1 | _ => destruct x eqn:? end
  end.
Ltac frame_reduce :=
  unfold cexp_agree, cchain_agree, memo_body in *;
  repeat first [reflexivity | progress cbv beta iota zeta |
    progress cbn [fresh fresh_vt fst snd c_locals c_data c_insts] |
    match goal with
    | E : forall Rs c, cexp ?LL ?dd ?GG Rs ?e c = _ |-
        context [cexp ?LL ?dd ?GG ?RR ?ee ?cc] =>
        constr_eq e ee; progress rewrite (E RR cc)
    | E : forall Rs c, cchain ?LL ?dd ?GG Rs ?e c = _ |-
        context [cchain ?LL ?dd ?GG ?RR ?ee ?cc] =>
        constr_eq e ee; progress rewrite (E RR cc)
    | E : forall Rs c, cexps ?LL ?dd ?GG Rs ?es c = _ |-
        context [cexps ?LL ?dd ?GG ?RR ?ees ?cc] =>
        constr_eq es ees; progress rewrite (E RR cc)
    | |- (match acc_fix ?fuel ?f ?t with _ => _ end) =
         (match acc_fix ?fuel ?g ?t with _ => _ end) =>
        first [constr_eq f g; fail 1 |
          let Eq := fresh "Eqacc" in
          assert (Eq : acc_fix fuel f t = acc_fix fuel g t)
            by (apply acc_fix_pointwise; intro; frame_reduce);
          rewrite Eq; clear Eq]
    | |- option_map ?f ?x = option_map ?f ?y => f_equal
    | |- (match ?x with _ => _ end) = _ => frame_destruct x
    end].

Lemma cexps_agree : forall es, Forall cexp_agree es -> forall Rs c,
  cexps L db G1 Rs es c = cexps L db G2 Rs es c.
Proof.
  intros es H. induction H as [|e es He Hs IH]; intros Rs c; [reflexivity |].
  cbn [cexps]. rewrite He. destruct (cexp L db G2 Rs e c) as [[[t cd] c1]|];
    [rewrite IH; reflexivity | reflexivity].
Qed.

Lemma frame_leaf : forall e, is_cat e = false ->
  cexp_agree e /\ chead_agree e -> (cexp_agree e /\ chead_agree e) /\ cchain_agree e.
Proof.
  intros e Cat [E H]. split; [auto |]. intros Rs c.
  rewrite !cchain_leaf by exact Cat. rewrite E. reflexivity.
Qed.

Lemma all_cexp_agree : forall es,
  Forall (fun e => globals_below n e = true ->
    (cexp_agree e /\ chead_agree e) /\ cchain_agree e) es ->
  forallb (globals_below n) es = true -> Forall cexp_agree es.
Proof.
  intros es H. induction H as [|e es He Hs IH]; intros B; [constructor |].
  cbn [forallb] in B. apply andb_true_iff in B as [Be Bs].
  constructor; [exact (proj1 (proj1 (He Be))) | exact (IH Bs)].
Qed.

Theorem cexp_globals_below3 : forall e, globals_below n e = true ->
  (cexp_agree e /\ chead_agree e) /\ cchain_agree e.
Proof.
  apply (ge_ind' (fun e => globals_below n e = true ->
    (cexp_agree e /\ chead_agree e) /\ cchain_agree e)).
  - intros i _. apply frame_leaf; [reflexivity |]. split; [intros Rs c; reflexivity | exact I].
  - intros i B. apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. rewrite Agree by (apply Nat.ltb_lt; exact B). reflexivity.
  - intros g _. apply frame_leaf; [reflexivity |]. split; [intros Rs c; reflexivity | exact I].
  - intros a b IHa IHb B. cbn [globals_below gok] in B. apply andb_true_iff in B as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros es b IHes IHb B. cbn [globals_below gok] in B. apply andb_true_iff in B as [Bes Bb].
    pose proof (cexps_agree es (all_cexp_agree es IHes Bes)) as Es.
    destruct (IHb Bb) as [[Eb _] _]. apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. fold_cexps L db G1 Rs. fold_cexps L db G2 Rs.
    frame_reduce.
  - intros a b d IHa IHb IHd B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros es IHes B. apply frame_leaf; [reflexivity |]. split; [| exact I].
    pose proof (cexps_agree es (all_cexp_agree es IHes B)) as Es.
    intros Rs c. cbn [cexp]. fold_cexps L db G1 Rs. fold_cexps L db G2 Rs. rewrite Es. reflexivity.
  - intros ar i a IHa B. destruct (IHa B) as [[Ea _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I]. intros Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a IHa B. destruct (IHa B) as [[Ea _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I]. intros Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a IHa B. destruct (IHa B) as [[Ea _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I]. intros Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a b d IHa IHb IHd B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros _. apply frame_leaf; [reflexivity |]. split; [intros Rs c; reflexivity | exact I].
  - intros h t IHh IHt B. cbn [globals_below gok] in B. apply andb_true_iff in B as [Bh Bt].
    destruct (IHh Bh) as [[Eh _] _]. destruct (IHt Bt) as [[Et _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact Eh].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros l i b IHl IHi IHb B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [Bli Bb]. apply andb_true_iff in Bli as [Bl Bi].
    destruct (IHl Bl) as [[El _] _]. destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb Hb] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
    all: destruct i; try solve [frame_reduce].
    all: destruct b; cbn [chead_agree] in Hb; frame_reduce.
    all: destruct b2; frame_reduce.
  - intros lo hi i b IHlo IHhi IHi IHb B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [B0 Bb]. apply andb_true_iff in B0 as [B1 Bi].
    apply andb_true_iff in B1 as [Blo Bhi].
    destruct (IHlo Blo) as [[Elo _] _]. destruct (IHhi Bhi) as [[Ehi _] _].
    destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb Hb] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
    all: destruct i; try solve [frame_reduce].
    all: destruct b; cbn [chead_agree] in Hb; frame_reduce.
    all: destruct b2; frame_reduce.
  - intros lo hi i b IHlo IHhi IHi IHb B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [B0 Bb]. apply andb_true_iff in B0 as [B1 Bi].
    apply andb_true_iff in B1 as [Blo Bhi].
    destruct (IHlo Blo) as [[Elo _] _]. destruct (IHhi Bhi) as [[Ehi _] _].
    destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros a b IHa IHb B. discriminate B.
  - intros a b d IHa IHb IHd B. cbn [globals_below gok] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply frame_leaf; [reflexivity |]. split; [| exact I].
    intros Rs c. cbn [cexp]. frame_reduce.
  - intros p es IHes B.
    destruct (is_cat (XPrim p es)) eqn:Cat.
    + destruct p; try discriminate; destruct o; try discriminate.
      destruct es as [|a [|b [|d es]]]; try discriminate.
      inversion IHes as [|? ? IHa Hrest]; subst. inversion Hrest as [|? ? IHb _]; subst.
      cbn [globals_below gok forallb] in B. apply andb_true_iff in B as [Ba B].
      apply andb_true_iff in B as [Bb _].
      destruct (IHa Ba) as [_ Ca]. destruct (IHb Bb) as [_ Cb].
      split.
      * split; [| exact I]. intros Rs c. rewrite !GirWasmConcat.cexp_concat.
        frame_reduce.
      * intros Rs c. cbn [cchain]. frame_reduce.
    + apply frame_leaf; [exact Cat |]. split; [| exact I].
      pose proof (cexps_agree es (all_cexp_agree es IHes B)) as Es.
      intros Rs c. rewrite !cexp_prim_gen by (intros a b [-> ->]; discriminate Cat).
      rewrite Es. reflexivity.
  - intros _. apply frame_leaf; [reflexivity |]. split; [intros Rs c; reflexivity | exact I].
Qed.
End CompilerFrame.

Corollary cexp_globals_below : forall L db n G1 G2 e Rs c,
  globals_agree n G1 G2 -> globals_below n e = true ->
  cexp L db G1 Rs e c = cexp L db G2 Rs e c.
Proof. intros. exact (proj1 (proj1 (cexp_globals_below3 L db n G1 G2 H e H0)) Rs c). Qed.

Timeout 300 Print Assumptions cexp_globals_below.

Lemma geval_globals_below : forall n G1 G2 e rho,
  globals_agree n G1 G2 -> globals_below n e = true ->
  geval G1 rho e = geval G2 rho e.
Proof.
  intros n G1 G2 e rho Agree Below.
  pose proof (geval_gren e (fun i => Nat.ltb i n) (fun i => i) G2 G1 rho Below) as E.
  rewrite (gren_id e _ Below) in E. apply E.
  intros i Hi. apply Agree. apply Nat.ltb_lt; exact Hi.
Qed.

Lemma globals_agree_prefix : forall A (pre extra : list A),
  globals_agree (List.length pre) (pre ++ extra) pre.
Proof. intros A pre extra i Hi. apply nth_error_app1; exact Hi. Qed.

Lemma Forall2_prefix_frame : forall A B (R : A -> B -> Prop) xs ys,
  List.length xs = List.length ys -> forall extra more,
  Forall2 R (xs ++ extra) (ys ++ more) -> Forall2 R xs ys.
Proof.
  intros A B R xs. induction xs as [|x xs IH]; intros [|y ys] Len extra more H;
    cbn [List.length] in Len; try discriminate; [constructor |].
  inversion H; subst. constructor; [assumption |]. eapply IH; [lia | eassumption].
Qed.

Lemma minv_global_prefix : forall L db M cE Gs hidden Rs G extra rho n hp s,
  List.length Gs = List.length G ->
  minv L db M cE (Gs ++ hidden) Rs (G ++ extra) rho n hp s ->
  minv L db M cE Gs Rs G rho n hp s.
Proof.
  intros L db M cE Gs hidden Rs G extra rho n hp s Len
    (Mod & Ty & Ar & Data & Globals & Locals & GB & RB).
  do 4 (split; [assumption |]). split.
  - eapply Forall2_prefix_frame; [exact Len | exact Globals].
  - split; [exact Locals |]. split; [| exact RB].
    unfold mbound in *. rewrite Forall_app in GB. exact (proj1 GB).
Qed.

(** The hidden suffix of the globals need not avoid the protected region.
    It remains part of the ordinary value invariant and of evaluation;
    the source scope proves that this fragment cannot inspect it. *)
Theorem cexp_prefix_footprint : forall L db e Gs hidden Rs c t code c'
    M F G extra rho s st hp cE a b,
  sime_f L db e -> globals_below (List.length Gs) e = true ->
  List.length Gs = List.length G ->
  cexp L db (Gs ++ hidden) Rs e c = Some (t, code, c') ->
  ext c' cE ->
  minv L db M cE (Gs ++ hidden) Rs (G ++ extra) rho (List.length (c_locals c)) hp s ->
  (b <= hp)%N -> outs a b db (N.of_nat (List.length (c_data cE))) ->
  fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G ->
  fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Rs rho ->
  wp M (exec F M) code s st
    (mpostF a b (G ++ extra) rho e t (c_locals cE) (List.length (c_locals c)) hp s st).
Proof.
  intros L db e Gs hidden Rs c t code c' M F G extra rho s st hp cE a b
    Sim Scope Len Comp Ext Inv Bound Data Globals Locals.
  rewrite (cexp_globals_below L db (List.length Gs) (Gs ++ hidden) Gs e Rs c
    (globals_agree_prefix _ Gs hidden) Scope) in Comp.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ Sim Comp M F G rho s st hp cE a b Ext) as W.
  assert (Pre : fpre a b L db M cE Gs Rs G rho (List.length (c_locals c)) hp s).
  { split; [eapply minv_global_prefix; [exact Len | exact Inv] |]. auto. }
  eapply wp_mono; [| exact (W Pre)].
  intros sf stf (Ty & hp' & Grow & v & ws & Eval & Stack & Foot).
  split; [exact Ty |]. exists hp'. split; [exact Grow |]. exists v, ws.
  split; [| auto]. rewrite (geval_globals_below (List.length G) (G ++ extra) G e rho
    (globals_agree_prefix _ G extra) ltac:(rewrite <- Len; exact Scope)). exact Eval.
Qed.

Timeout 300 Print Assumptions cexp_prefix_footprint.
