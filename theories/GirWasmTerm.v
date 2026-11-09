(** * The compiled scalar fragment terminates

    [GirWasmFrag] proves that a normal return of a compiled program of the
    scalar fragment gives [run_prog]'s value. Here: its code has no loop and
    no call ([straight]), so the entry, invoked with any nonzero fuel, never
    runs out of fuel; it returns normally or traps. With the soundness
    theorem: when [run_prog p [] = Some v], the entry invoked with fuel 1
    traps (a bail) or returns exactly [v] laid out at its type. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag.
Import ListNotations.

Local Open Scope Z_scope.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).

(** ** Straight code fragments *)

Lemma get_vars_straight : forall k n, forallb straight (get_vars k n) = true.
Proof.
  intros k n. unfold get_vars. generalize (List.seq k n). intros l.
  induction l as [|x l IH]; [reflexivity | exact IH].
Qed.

Lemma set_vars_straight : forall k n, forallb straight (set_vars k n) = true.
Proof.
  intros k n. unfold set_vars. generalize (rev (List.seq k n)). intros l.
  induction l as [|x l IH]; [reflexivity | exact IH].
Qed.

Lemma coerce_straight : forall a t k, forallb straight (coerce a t k) = true.
Proof. intros a t k. destruct a, t; reflexivity. Qed.

Ltac strt :=
  repeat match goal with
  | |- forallb straight (_ ++ _) = true => rewrite forallb_app; apply andb_true_iff; split
  | |- forallb straight (_ :: _) = true => cbn [forallb]; apply andb_true_iff; split
  | |- forallb straight [] = true => reflexivity
  | |- straight (IIf _ _ _) = true => cbn [straight]; apply andb_true_iff; split
  | |- forallb straight (get_vars _ _) = true => apply get_vars_straight
  | |- forallb straight (set_vars _ _) = true => apply set_vars_straight
  | |- forallb straight (coerce _ _ _) = true => apply coerce_straight
  | |- straight _ = true => reflexivity
  end; try assumption.

(** The fragment's primitives, at any argument types, compile to straight
    code (the library [nolib] has no instance, so nothing is called). *)
Lemma cprim_bin_straight : forall o ats c rt cp c',
  fop o = true -> cprim nolib (PBin o) ats c = Some (rt, cp, c') -> forallb straight cp = true.
Proof.
  intros o ats c rt cp c' Ho H. unfold cprim in H. cbn [reads_tables andb] in H. unfold cprim0 in H.
  destruct (existsb (gty_eqb YBot) ats); [injection H as _ <- _; reflexivity |].
  destruct o; try discriminate;
    (destruct ats as [|a [|b [|x r]]]; [cbn in H; discriminate | destruct a; cbn in H; discriminate | | destruct a, b; cbn in H; discriminate]);
    destruct a, b; cbn in H; try discriminate; injection H as _ <- _; reflexivity.
Qed.

Lemma cprim_not_straight : forall ats c rt cp c',
  cprim nolib (PUn ONot) ats c = Some (rt, cp, c') -> forallb straight cp = true.
Proof.
  intros ats c rt cp c' H. unfold cprim in H. cbn [reads_tables andb] in H. unfold cprim0 in H.
  destruct (existsb (gty_eqb YBot) ats); [injection H as _ <- _; reflexivity |].
  destruct ats as [|a [|b r]]; [cbn in H; discriminate | | destruct a; cbn in H; discriminate].
  destruct a; cbn in H; try discriminate; injection H as _ <- _; reflexivity.
Qed.

(** ** The fragment's code is straight *)

Lemma frag_straight : forall e db Gs Rs c t code c',
  frag e = true -> cexp nolib db Gs Rs e c = Some (t, code, c') -> forallb straight code = true.
Proof.
  intros e. induction e using ge_ind'; intros db Gs Rs cc t code c' Hf Hc; cbn [frag] in Hf; try discriminate.
  - (* XVar *)
    cbn [cexp] in Hc. destruct (nth_error Rs i) as [[t0 k]|]; [| discriminate]. injection Hc as <- <- <-.
    apply get_vars_straight.
  - (* XGlob *)
    cbn [cexp] in Hc. destruct (nth_error Gs i) as [[t0 k]|]; [| discriminate]. injection Hc as <- <- <-.
    apply get_vars_straight.
  - (* XConst *)
    destruct c; try discriminate; cbn [cexp cconst] in Hc.
    + injection Hc as <- <- <-. reflexivity.
    + injection Hc as <- <- <-. reflexivity.
    + destruct (in_range n); [| discriminate]. injection Hc as <- <- <-. reflexivity.
  - (* XLet *)
    apply andb_true_iff in Hf as [Ha Hb]. cbn [cexp] in Hc.
    destruct (cexp nolib db Gs Rs e1 cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cexp nolib db Gs ((ta, length (c_locals c1)) :: Rs) e2
               (mk_cst (c_locals c1 ++ flat ta) (c_data c1) (c_insts c1))) as [[[tb cb] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    pose proof (IHe1 _ _ _ _ _ _ _ Ha E1). pose proof (IHe2 _ _ _ _ _ _ _ Hb E2). strt.
  - (* XIf *)
    apply andb_true_iff in Hf as [Hf Hb]. apply andb_true_iff in Hf as [Hc0 Ha].
    cbn [cexp] in Hc.
    destruct (cexp nolib db Gs Rs e1 cc) as [[[tc cc0] c1]|] eqn:E1; [| discriminate].
    destruct (gty_eqb tc YBot).
    { injection Hc as <- <- <-. rewrite forallb_app.
      rewrite (IHe1 _ _ _ _ _ _ _ Hc0 E1). reflexivity. }
    destruct (cexp nolib db Gs Rs e2 c1) as [[[ta ca] c2]|] eqn:E2; [| discriminate].
    destruct (cexp nolib db Gs Rs e3 c2) as [[[tb cb] c3]|] eqn:E3; [| discriminate].
    destruct (jc ta tb) as [t0|]; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (sub tc YB); [| discriminate]. injection Hc as <- <- <-.
    pose proof (IHe1 _ _ _ _ _ _ _ Hc0 E1). pose proof (IHe2 _ _ _ _ _ _ _ Ha E2).
    pose proof (IHe3 _ _ _ _ _ _ _ Hb E3). strt.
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
      pose proof (IHa _ _ _ _ _ _ _ Hf E1). pose proof (cprim_not_straight _ _ _ _ _ Ep). strt.
    + (* binary *)
      destruct es as [|a [|b [|]]]; try (destruct o; discriminate).
      assert (Ho : fop o = true) by (destruct o; try discriminate; reflexivity).
      assert (Hf' : frag a = true /\ frag b = true) by (destruct o; try discriminate; apply andb_true_iff; exact Hf).
      destruct Hf' as [Ha Hb].
      inversion IHes as [| ? ? IHa IHr]; subst. inversion IHr as [| ? ? IHb _]; subst.
      rewrite (cexp_prim2 db Gs Rs o a b cc Ho) in Hc.
      destruct (cexp nolib db Gs Rs a cc) as [[[ta ca] c1]|] eqn:E1; [| discriminate].
      destruct (cexp nolib db Gs Rs b c1) as [[[tb cb] c2]|] eqn:E2; [| discriminate].
      destruct (cprim nolib (PBin o) [ta; tb] c2) as [[[rt cp] c3]|] eqn:Ep; [| discriminate].
      injection Hc as <- <- <-.
      pose proof (IHa _ _ _ _ _ _ _ Ha E1). pose proof (IHb _ _ _ _ _ _ _ Hb E2).
      pose proof (cprim_bin_straight _ _ _ _ _ _ Ho Ep). strt.
  - (* XBail *)
    cbn [cexp] in Hc. injection Hc as <- <- <-. reflexivity.
Qed.

Lemma cdefs_straight : forall ds db Gs c Gs' code c',
  forallb frag ds = true -> cdefs nolib db Gs ds c = Some (Gs', code, c') -> forallb straight code = true.
Proof.
  induction ds as [|d ds IH]; intros db Gs c Gs' code c' Hf Hc.
  - cbn in Hc. injection Hc as <- <- <-. reflexivity.
  - cbn [forallb] in Hf. apply andb_true_iff in Hf as [Hd Hds].
    cbn [cdefs] in Hc.
    destruct (cexp nolib db Gs [] d c) as [[[t cd] c1]|] eqn:E1; [| discriminate].
    unfold fresh in Hc. cbn [fst snd] in Hc.
    destruct (cdefs nolib db (Gs ++ [(t, length (c_locals c1))]) ds
                (mk_cst (c_locals c1 ++ flat t) (c_data c1) (c_insts c1))) as [[[Gs2 codes] c3]|] eqn:E2;
      [| discriminate].
    injection Hc as <- <- <-.
    pose proof (frag_straight _ _ _ _ _ _ _ _ Hd E1). pose proof (IH _ _ _ _ _ _ Hds E2). strt.
Qed.

(** ** The entry does not run out of fuel *)

(** What a call can end in: never a branch or a return. *)
Definition ends (o : outcome) : Prop :=
  match o with ONormal _ _ | OTrap => True | _ => False end.

Lemma call_out_ends : forall c n r o, o <> OOutOfFuel -> ends (call_out c n r o).
Proof.
  intros c n r o H. destruct o as [s1 st1 | [|k] s1 st1 | s1 st1 | |]; cbn;
    try exact I; try (exfalso; apply H; reflexivity);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

(** The entry of [compile_value] on a program with no definition-local
    data: its function, and how [invoke] runs it. *)
Lemma compile_value_entry : forall p M rt,
  compile_value nolib p = Some (M, rt) ->
  exists Gs cd c1 cm c2,
    cdefs nolib (heap_base 0) [] (gp_defs p) (mk_cst [] [] []) = Some (Gs, cd, c1) /\
    cexp nolib (heap_base 0) Gs [] (gp_main p) c1 = Some (rt, cm, c2) /\
    forall F g m,
      invoke (S F) M (entry_index M) [] g m =
      call_out (mk_state [] g m) (length (flat rt)) []
        (seq (step M (exec F M)) (cd ++ cm) (mk_state (map default_val (c_locals c2)) g m) []).
Proof.
  intros p M rt Hc. unfold compile_value in Hc.
  destruct (cdefs nolib (heap_base 0) [] (gp_defs p) (mk_cst [] [] [])) as [[[Gs cd] c1]|] eqn:E1; [| discriminate].
  destruct (cexp nolib (heap_base 0) Gs [] (gp_main p) c1) as [[[t cm] c2]|] eqn:E2; [| discriminate].
  injection Hc as <- <-.
  exists Gs, cd, c1, cm, c2. split; [first [reflexivity | exact E1] |]. split; [first [reflexivity | exact E2] |].
  set (f := mk_func [] (flat t) (c_locals c2) (cd ++ cm)).
  set (M := mk_wmodule _ _ _ _ _ _).
  assert (Ef : nth_error (wm_funcs M) (entry_index M) = Some f).
  { unfold entry_index. subst M. cbn [wm_funcs pl_funcs nolib app].
    change (alloc :: c_insts c2 ++ [f]) with ((alloc :: c_insts c2) ++ [f]).
    replace (pred (length ((alloc :: c_insts c2) ++ [f]))) with (length (alloc :: c_insts c2))
      by (rewrite length_app; cbn; lia).
    apply nth_error_last. }
  intros F g m. unfold invoke. cbn [step]. rewrite Ef. reflexivity.
Qed.

(** With any nonzero fuel, the compiled entry of a fragment program
    returns normally or traps. *)
Theorem compile_value_frag_fuel : forall p M rt F g m,
  forallb frag (gp_defs p) = true -> frag (gp_main p) = true ->
  compile_value nolib p = Some (M, rt) -> F <> O ->
  ends (invoke F M (entry_index M) [] g m).
Proof.
  intros p M rt F g m Hd Hmn Hc HF.
  destruct (compile_value_entry p M rt Hc) as [Gs [cd [c1 [cm [c2 [E1 [E2 Hinv]]]]]]].
  destruct F as [|F]; [congruence |]. rewrite Hinv.
  apply call_out_ends. apply seq_straight_fuel.
  rewrite forallb_app. apply andb_true_iff. split.
  - exact (cdefs_straight _ _ _ _ _ _ _ Hd E1).
  - exact (frag_straight _ _ _ _ _ _ _ _ Hmn E2).
Qed.

(** Soundness and termination together: when [run_prog] has a value, the
    entry (fuel 1, or any nonzero fuel) traps or returns exactly it. *)
Theorem compile_value_frag_correct : forall p M rt v F g m,
  forallb frag (gp_defs p) = true -> frag (gp_main p) = true ->
  compile_value nolib p = Some (M, rt) -> run_prog p [] = Some v -> F <> O ->
  invoke F M (entry_index M) [] g m = OTrap \/
  exists s st, invoke F M (entry_index M) [] g m = ONormal s st /\ sval rt (rev st) v.
Proof.
  intros p M rt v F g m Hd Hmn Hc Hr HF.
  pose proof (compile_value_frag_fuel p M rt F g m Hd Hmn Hc HF) as He.
  destruct (invoke F M (entry_index M) [] g m) as [s st | | | |] eqn:Ei; try contradiction.
  - right. exists s, st. split; [reflexivity |].
    destruct (compile_value_frag_sound p M rt F g m s st Hd Hmn Hc Ei) as [v' [Hr' Sv]].
    rewrite Hr in Hr'. injection Hr' as <-. exact Sv.
  - left. reflexivity.
Qed.

Print Assumptions frag_straight.
Print Assumptions cdefs_straight.
Print Assumptions compile_value_frag_fuel.
Print Assumptions compile_value_frag_correct.
