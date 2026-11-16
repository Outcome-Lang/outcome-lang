(** * The compiler reads the library only at the primitives it calls

    [cexp L] reads its library [L] in exactly two places: [lib_call]
    ([pl_inst L p ats]) and [inst_base] ([pl_funcs L]). So two libraries with
    the same functions whose instances agree on every primitive an
    expression applies compile it to the same code ([cexp_lib_congr]).

    The use: a library with an in-place insertion instance ([PInsRows]: its
    contract is [GirWasmCarriedIns.pinsrows_frame], not [inst_ok]) compiles
    every expression without an insertion exactly as the same library
    without that instance ([no_ins_lib L]) does. The step's definitions and
    its row results never apply [PInsRows] (generated programs put it only
    in the main tuple's table part, [GirWasmNoIns]), so the existing
    simulations, stated for libraries all of whose instances meet [inst_ok],
    carry over to such a library through [no_ins_lib]. *)
From Stdlib Require Import List Bool Lia NArith PeanoNat.
From OC Require Import Types Expr Gir GirGen GirFrame GirWasm GirWasmSim
  GirWasmCons GirWasmConcat GirWasmWrites WasmSub GirWasmProof GirWasmLibFoot.
Import ListNotations.
Set Default Timeout 60.

(** ** In-place insertion, syntactically *)

Definition ins_prim (p : prim) : bool := match p with PInsRows _ => true | _ => false end.

(** [e] applies no [PInsRows]. *)
Fixpoint no_ins (e : ge) : bool :=
  match e with
  | XVar _ | XGlob _ | XConst _ | XNil | XBail => true
  | XLet a b | XGLet a b | XCons a b => no_ins a && no_ins b
  | XWith es b => forallb no_ins es && no_ins b
  | XIf a b c | XCase a b c | XMatchL a b c => no_ins a && no_ins b && no_ins c
  | XTup es => forallb no_ins es
  | XProj _ _ a | XInl a | XInr a => no_ins a
  | XFoldR l i b => no_ins l && no_ins i && no_ins b
  | XRange lo hi i b => no_ins lo && no_ins hi && no_ins i && no_ins b
  | XWhile n s c b => no_ins n && no_ins s && no_ins c && no_ins b
  | XPrim p es => negb (ins_prim p) && forallb no_ins es
  end.

(** ** Two libraries that agree off insertion *)

Definition lib_agree (L1 L2 : prim_lib) : Prop :=
  pl_funcs L1 = pl_funcs L2 /\
  forall p ats, ins_prim p = false -> pl_inst L1 p ats = pl_inst L2 p ats.

Lemma cprim_lib_congr : forall L1 L2 p ats c, pl_funcs L1 = pl_funcs L2 ->
  (forall ats, pl_inst L1 p ats = pl_inst L2 p ats) ->
  cprim L1 p ats c = cprim L2 p ats c.
Proof.
  intros L1 L2 p ats c Funcs Inst.
  unfold cprim, cprim0, lib_call, inst_base. rewrite Funcs, !Inst. reflexivity.
Qed.

Section Congr.
Variables (L1 L2 : prim_lib) (db : N).
Hypothesis Agree : lib_agree L1 L2.

Definition cexp_same (e : ge) := forall Gs Rs c,
  cexp L1 db Gs Rs e c = cexp L2 db Gs Rs e c.
Definition cchain_same (e : ge) := forall Gs Rs c,
  cchain L1 db Gs Rs e c = cchain L2 db Gs Rs e c.
Definition chead_same (e : ge) := match e with XCons h _ => cexp_same h | _ => True end.

Ltac congr_destruct x :=
  lazymatch x with
  | match ?y with _ => _ end => congr_destruct y
  | _ => let T := type of x in lazymatch T with ge => fail 1 | _ => destruct x eqn:? end
  end.
Lemma acc_fix_same : forall fuel f g t,
  (forall x, f x = g x) -> acc_fix fuel f t = acc_fix fuel g t.
Proof.
  induction fuel as [|fuel IH]; intros f g t E; [reflexivity |].
  cbn [acc_fix]. rewrite E.
  destruct (g t) as [u|]; [| reflexivity].
  destruct (sub u t); [reflexivity |].
  destruct (join t u) as [v|]; [apply IH; exact E | reflexivity].
Qed.

Ltac congr_reduce' :=
  unfold cexp_same, cchain_same, memo_body in *;
  repeat first [reflexivity | progress cbv beta iota zeta |
    progress cbn [fresh fresh_vt fst snd c_locals c_data c_insts] |
    match goal with
    | E : forall Gs Rs c, cexp ?LL ?dd Gs Rs ?e c = _ |-
        context [cexp ?LL ?dd ?GG ?RR ?ee ?cc] =>
        constr_eq e ee; progress rewrite (E GG RR cc)
    | E : forall Gs Rs c, cchain ?LL ?dd Gs Rs ?e c = _ |-
        context [cchain ?LL ?dd ?GG ?RR ?ee ?cc] =>
        constr_eq e ee; progress rewrite (E GG RR cc)
    | E : forall Gs Rs c, cexps ?LL ?dd Gs Rs ?es c = _ |-
        context [cexps ?LL ?dd ?GG ?RR ?ees ?cc] =>
        constr_eq es ees; progress rewrite (E GG RR cc)
    | |- (match acc_fix ?fuel ?f ?t with _ => _ end) =
         (match acc_fix ?fuel ?g ?t with _ => _ end) =>
        first [constr_eq f g; fail 1 |
          let Eq := fresh "Eqacc" in
          assert (Eq : acc_fix fuel f t = acc_fix fuel g t)
            by (apply acc_fix_same; intro; congr_reduce');
          rewrite Eq; clear Eq]
    | |- option_map ?f ?x = option_map ?f ?y => f_equal
    | |- (match ?x with _ => _ end) = _ => congr_destruct x
    end].

Lemma cexps_same : forall es, Forall cexp_same es -> forall Gs Rs c,
  cexps L1 db Gs Rs es c = cexps L2 db Gs Rs es c.
Proof.
  intros es H. induction H as [|e es He Hs IH]; intros Gs Rs c; [reflexivity |].
  cbn [cexps]. rewrite He. destruct (cexp L2 db Gs Rs e c) as [[[t cd] c1]|];
    [rewrite IH; reflexivity | reflexivity].
Qed.

Lemma same_leaf : forall e, is_cat e = false ->
  cexp_same e /\ chead_same e -> (cexp_same e /\ chead_same e) /\ cchain_same e.
Proof.
  intros e Cat [E H]. split; [auto |]. intros Gs Rs c.
  rewrite !cchain_leaf by exact Cat. rewrite E. reflexivity.
Qed.

Lemma all_cexp_same : forall es,
  Forall (fun e => no_ins e = true -> (cexp_same e /\ chead_same e) /\ cchain_same e) es ->
  forallb no_ins es = true -> Forall cexp_same es.
Proof.
  intros es H. induction H as [|e es He Hs IH]; intros B; [constructor |].
  cbn [forallb] in B. apply andb_true_iff in B as [Be Bs].
  constructor; [exact (proj1 (proj1 (He Be))) | exact (IH Bs)].
Qed.

Ltac split_no_ins B :=
  cbn [no_ins] in B; repeat (apply andb_true_iff in B as [? B]).

Theorem cexp_lib_congr3 : forall e, no_ins e = true ->
  (cexp_same e /\ chead_same e) /\ cchain_same e.
Proof.
  destruct Agree as [Funcs Inst].
  apply (ge_ind' (fun e => no_ins e = true -> (cexp_same e /\ chead_same e) /\ cchain_same e)).
  - intros i _. apply same_leaf; [reflexivity |]. split; [intros Gs Rs c; reflexivity | exact I].
  - intros i _. apply same_leaf; [reflexivity |]. split; [intros Gs Rs c; reflexivity | exact I].
  - intros g _. apply same_leaf; [reflexivity |]. split; [intros Gs Rs c; reflexivity | exact I].
  - intros a b IHa IHb B. cbn [no_ins] in B. apply andb_true_iff in B as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros es b IHes IHb B. cbn [no_ins] in B. apply andb_true_iff in B as [Bes Bb].
    pose proof (cexps_same es (all_cexp_same es IHes Bes)) as Es.
    destruct (IHb Bb) as [[Eb _] _]. apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. fold_cexps L1 db Gs Rs. fold_cexps L2 db Gs Rs.
    congr_reduce'.
  - intros a b d IHa IHb IHd B. cbn [no_ins] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros es IHes B. apply same_leaf; [reflexivity |]. split; [| exact I].
    pose proof (cexps_same es (all_cexp_same es IHes B)) as Es.
    intros Gs Rs c. cbn [cexp]. fold_cexps L1 db Gs Rs. fold_cexps L2 db Gs Rs. rewrite Es. reflexivity.
  - intros ar i a IHa B. destruct (IHa B) as [[Ea _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I]. intros Gs Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a IHa B. destruct (IHa B) as [[Ea _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I]. intros Gs Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a IHa B. destruct (IHa B) as [[Ea _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I]. intros Gs Rs c. cbn [cexp]. rewrite Ea. reflexivity.
  - intros a b d IHa IHb IHd B. cbn [no_ins] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros _. apply same_leaf; [reflexivity |]. split; [intros Gs Rs c; reflexivity | exact I].
  - intros h t IHh IHt B. cbn [no_ins] in B. apply andb_true_iff in B as [Bh Bt].
    destruct (IHh Bh) as [[Eh _] _]. destruct (IHt Bt) as [[Et _] _].
    apply same_leaf; [reflexivity |]. split; [| exact Eh].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros l i b IHl IHi IHb B. cbn [no_ins] in B.
    apply andb_true_iff in B as [Bli Bb]. apply andb_true_iff in Bli as [Bl Bi].
    destruct (IHl Bl) as [[El _] _]. destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb Hb] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
    all: destruct i; try solve [congr_reduce'].
    all: destruct b; cbn [chead_same] in Hb; congr_reduce'.
    all: destruct b2; congr_reduce'.
  - intros lo hi i b IHlo IHhi IHi IHb B. cbn [no_ins] in B.
    apply andb_true_iff in B as [B0 Bb]. apply andb_true_iff in B0 as [B1 Bi].
    apply andb_true_iff in B1 as [Blo Bhi].
    destruct (IHlo Blo) as [[Elo _] _]. destruct (IHhi Bhi) as [[Ehi _] _].
    destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb Hb] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
    all: destruct i; try solve [congr_reduce'].
    all: destruct b; cbn [chead_same] in Hb; congr_reduce'.
    all: destruct b2; congr_reduce'.
  - intros lo hi i b IHlo IHhi IHi IHb B. cbn [no_ins] in B.
    apply andb_true_iff in B as [B0 Bb]. apply andb_true_iff in B0 as [B1 Bi].
    apply andb_true_iff in B1 as [Blo Bhi].
    destruct (IHlo Blo) as [[Elo _] _]. destruct (IHhi Bhi) as [[Ehi _] _].
    destruct (IHi Bi) as [[Ei _] _]. destruct (IHb Bb) as [[Eb _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros a b IHa IHb B. cbn [no_ins] in B. apply andb_true_iff in B as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros a b d IHa IHb IHd B. cbn [no_ins] in B.
    apply andb_true_iff in B as [Bab Bd]. apply andb_true_iff in Bab as [Ba Bb].
    destruct (IHa Ba) as [[Ea _] _]. destruct (IHb Bb) as [[Eb _] _]. destruct (IHd Bd) as [[Ed _] _].
    apply same_leaf; [reflexivity |]. split; [| exact I].
    intros Gs Rs c. cbn [cexp]. congr_reduce'.
  - intros p es IHes B. cbn [no_ins] in B. apply andb_true_iff in B as [Bp B].
    apply negb_true_iff in Bp.
    destruct (is_cat (XPrim p es)) eqn:Cat.
    + destruct p; try discriminate; destruct o; try discriminate.
      destruct es as [|a [|b [|d es]]]; try discriminate.
      inversion IHes as [|? ? IHa Hrest]; subst. inversion Hrest as [|? ? IHb _]; subst.
      cbn [forallb] in B. apply andb_true_iff in B as [Ba B].
      apply andb_true_iff in B as [Bb _].
      destruct (IHa Ba) as [_ Ca]. destruct (IHb Bb) as [_ Cb].
      split.
      * split; [| exact I]. intros Gs Rs c. rewrite !GirWasmConcat.cexp_concat.
        congr_reduce'.
      * intros Gs Rs c. cbn [cchain]. congr_reduce'.
    + apply same_leaf; [exact Cat |]. split; [| exact I].
      pose proof (cexps_same es (all_cexp_same es IHes B)) as Es.
      intros Gs Rs c. rewrite !cexp_prim_gen by (intros a b [-> ->]; discriminate Cat).
      rewrite Es. destruct (cexps L2 db Gs Rs es c) as [[[ats codes] c1]|]; [| reflexivity].
      rewrite (cprim_lib_congr L1 L2 p ats c1 Funcs (fun ats => Inst p ats Bp)). reflexivity.
  - intros _. apply same_leaf; [reflexivity |]. split; [intros Gs Rs c; reflexivity | exact I].
Qed.
End Congr.

(** The congruence. *)
Theorem cexp_lib_congr : forall L1 L2 db Gs Rs e c, lib_agree L1 L2 -> no_ins e = true ->
  cexp L1 db Gs Rs e c = cexp L2 db Gs Rs e c.
Proof. intros L1 L2 db Gs Rs e c Agree N. exact (proj1 (proj1 (cexp_lib_congr3 L1 L2 db Agree e N)) Gs Rs c). Qed.

Lemma cexps_lib_congr : forall L1 L2 db Gs Rs es c, lib_agree L1 L2 -> forallb no_ins es = true ->
  cexps L1 db Gs Rs es c = cexps L2 db Gs Rs es c.
Proof.
  intros L1 L2 db Gs Rs es c Agree N. revert c.
  induction es as [|e es IH]; intros c; [reflexivity |].
  cbn [forallb] in N. apply andb_true_iff in N as [Ne Nes].
  cbn [cexps]. rewrite (cexp_lib_congr L1 L2 db Gs Rs e c Agree Ne).
  destruct (cexp L2 db Gs Rs e c) as [[[t cd] c1]|]; [rewrite (IH Nes c1); reflexivity | reflexivity].
Qed.

Lemma cdefs_lib_congr : forall L1 L2 db ds Gs c, lib_agree L1 L2 -> forallb no_ins ds = true ->
  cdefs L1 db Gs ds c = cdefs L2 db Gs ds c.
Proof.
  intros L1 L2 db ds. induction ds as [|d ds IH]; intros Gs c Agree N; [reflexivity |].
  cbn [forallb] in N. apply andb_true_iff in N as [Nd Nds].
  cbn [cdefs]. rewrite (cexp_lib_congr L1 L2 db Gs [] d c Agree Nd).
  destruct (cexp L2 db Gs [] d c) as [[[t code] c1]|]; [| reflexivity].
  destruct (fresh t c1) as [k c2]. rewrite (IH _ c2 Agree Nds). reflexivity.
Qed.

Definition prog_no_ins (p : gprog) : bool := forallb no_ins (gp_defs p) && no_ins (gp_main p).

Lemma cload_lib_congr : forall L1 L2 db p sts c, lib_agree L1 L2 -> prog_no_ins p = true ->
  cload L1 db p sts c = cload L2 db p sts c.
Proof.
  intros L1 L2 db p sts c Agree N. apply andb_true_iff in N as [Nd Nm].
  unfold cload. destruct (in_globals 0 sts _) as [[Gi pro] c0].
  rewrite (cdefs_lib_congr L1 L2 db (gp_defs p) Gi c0 Agree Nd).
  destruct (cdefs L2 db Gi (gp_defs p) c0) as [[[Gs cd] c1]|]; [| reflexivity].
  rewrite (cexp_lib_congr L1 L2 db Gs [] (gp_main p) c1 Agree Nm). reflexivity.
Qed.

Lemma cdump_lib_congr : forall L1 L2 db p sts c, lib_agree L1 L2 -> prog_no_ins p = true ->
  cdump L1 db p sts c = cdump L2 db p sts c.
Proof.
  intros L1 L2 db p sts c Agree N. apply andb_true_iff in N as [Nd Nm].
  unfold cdump. destruct (forallb (forallb flat_col) sts); [| reflexivity].
  destruct (tab_globals 0 sts _) as [[Gt pro] c0].
  rewrite (cdefs_lib_congr L1 L2 db (gp_defs p) Gt c0 Agree Nd).
  destruct (cdefs L2 db Gt (gp_defs p) c0) as [[[Gs cd] c1]|]; [| reflexivity].
  rewrite (cexp_lib_congr L1 L2 db Gs [] (gp_main p) c1 Agree Nm). reflexivity.
Qed.

(** ** A library with the insertion instances removed *)

Definition no_ins_lib (L : prim_lib) : prim_lib :=
  mk_prim_lib (pl_funcs L) (fun p ats => if ins_prim p then None else pl_inst L p ats).

Lemma no_ins_lib_agree : forall L, lib_agree L (no_ins_lib L).
Proof.
  intros L. split; [reflexivity |]. intros p ats E. cbn [pl_inst no_ins_lib]. rewrite E. reflexivity.
Qed.

(** The library contracts, for every instance but an insertion's. *)
Definition lib_ok_ni (alloc : func) (L : prim_lib) : Prop :=
  forall p ats rt f, ins_prim p = false -> pl_inst L p ats = Some (rt, f) -> inst_ok alloc L p ats rt f.

Definition lib_okF_ni (alloc : func) (L : prim_lib) : Prop :=
  forall p ats rt f, ins_prim p = false -> pl_inst L p ats = Some (rt, f) -> inst_okF alloc L p ats rt f.

Lemma lib_ok_ni_of : forall alloc L, lib_ok alloc L -> lib_ok_ni alloc L.
Proof. intros alloc L H p ats rt f _ E. exact (H p ats rt f E). Qed.

Lemma lib_okF_ni_of : forall alloc L, lib_okF alloc L -> lib_okF_ni alloc L.
Proof. intros alloc L H p ats rt f _ E. exact (H p ats rt f E). Qed.

Lemma lib_ok_ni_lib : forall alloc L, lib_ok_ni alloc L -> lib_ok alloc (no_ins_lib L).
Proof.
  intros alloc L H p ats rt f E. cbn [pl_inst no_ins_lib] in E.
  destruct (ins_prim p) eqn:Ep; [discriminate |].
  apply (inst_ok_funcs alloc L (no_ins_lib L)); [reflexivity | exact (H p ats rt f Ep E)].
Qed.

Lemma lib_okF_ni_lib : forall alloc L, lib_okF_ni alloc L -> lib_okF alloc (no_ins_lib L).
Proof.
  intros alloc L H p ats rt f E. cbn [pl_inst no_ins_lib] in E.
  destruct (ins_prim p) eqn:Ep; [discriminate |].
  apply (inst_okF_funcs alloc L (no_ins_lib L)); [reflexivity | exact (H p ats rt f Ep E)].
Qed.

Timeout 300 Print Assumptions cexp_lib_congr.
Timeout 300 Print Assumptions cexps_lib_congr.
Timeout 300 Print Assumptions cdefs_lib_congr.
Timeout 300 Print Assumptions cload_lib_congr.
Timeout 300 Print Assumptions cdump_lib_congr.
Timeout 300 Print Assumptions lib_ok_ni_lib.
Timeout 300 Print Assumptions lib_okF_ni_lib.
