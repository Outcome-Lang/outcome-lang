(** * The loop cases of [sim_ok], from [cexp]'s result

    Each lemma takes the induction hypotheses of [GirWasmSim.sim_ok] for
    the sub-expressions (as [sim] of any compilation of them) and the
    compiler's result for the construct, and gives [sim] of the construct,
    through the loop lemmas of [GirWasmLoopSim]. [GirWasmWrites.cexp_wbelow]
    gives that an operand compiled before a loop's own locals were made
    leaves them alone. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmSim
  GirWasmLoop GirWasmLoopSim GirWasmWrites.
Import ListNotations.

Local Open Scope Z_scope.

(** The induction hypothesis of [sim_ok] for a sub-expression. *)
Definition sim_all (L : prim_lib) (db : N) (e : ge) : Prop :=
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> sim L db Gs Rs e c t code c'.

Theorem while_sim : forall L db en e0 ec eb,
  sim_all L db en -> sim_all L db e0 -> sim_all L db ec -> sim_all L db eb ->
  sim_all L db (XWhile en e0 ec eb).
Proof.
  intros L db en e0 ec eb IHn IH0 IHc IHb Gs Rs c t code c' Hc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs en c) as [[[tn cn] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs e0 c1) as [[[ts cs] c2]|] eqn:E2; [| discriminate].
  unfold fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R ec ?cc] =>
    destruct (cexp L db Gs R ec cc) as [[[tc cc0] c5]|] eqn:Ec; [| discriminate] end.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c6]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub tn YI && sub ts ta && sub tb ta && sub tc YB) eqn:Hs; [| discriminate].
  apply andb_true_iff in Hs as [Hs S4]. apply andb_true_iff in Hs as [Hs S3]. apply andb_true_iff in Hs as [S1 S2].
  injection Hc as <- <- <-.
  apply (while_gen_sim L db Gs Rs en e0 ec eb c c1 c2
           (mk_cst ((c_locals c2 ++ [I64]) ++ flat ta) (c_data c2) (c_insts c2)) c5 c6 tn ts ta tc tb cn cs cc0 cb
           (length (c_locals c2)) (length (c_locals c2 ++ [I64]))).
  - reflexivity.
  - rewrite length_app. cbn. lia.
  - exact (IHn _ _ _ _ _ _ E1).
  - exact (IH0 _ _ _ _ _ _ E2).
  - exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2)).
  - split; [exists ([I64] ++ flat ta); cbn; rewrite <- app_assoc; reflexivity |].
    split; exists []; cbn; rewrite app_nil_r; reflexivity.
  - cbn. rewrite <- app_assoc. reflexivity.
  - exact (IHc _ _ _ _ _ _ Ec).
  - exact (IHb _ _ _ _ _ _ Eb).
  - exact S1.
  - exact S2.
  - exact S3.
  - exact S4.
Qed.

Print Assumptions while_sim.

(** [XRange] and [XFoldR] over an input array compile a body of the shape
    [XCons h (XVar 1)] from [XNil] (a map) to [map_code], every other one
    to the general loop. *)
Definition map_shape (i b : ge) : Prop := exists h, i = XNil /\ b = XCons h (XVar 1).

Ltac range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc :=
  cbv beta iota zeta in Hc;
  let ti := fresh "ti" in let ci := fresh "ci" in let c3 := fresh "c3" in let E3 := fresh "E3" in
  match type of Hc with context [cexp L db Gs Rs ?ei c2] =>
    destruct (cexp L db Gs Rs ei c2) as [[[ti ci] c3]|] eqn:E3; [| discriminate] end;
  unfold fresh, fresh_vt in Hc; cbn [fst snd] in Hc;
  let ta := fresh "ta" in let Ea := fresh "Ea" in
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta|] eqn:Ea; [| discriminate] end;
  cbv beta iota zeta in Hc;
  let tb := fresh "tb" in let cb := fresh "cb" in let c7 := fresh "c7" in let Eb := fresh "Eb" in
  match type of Hc with context [cexp L db Gs ?R ?eb ?cc] =>
    match R with (YI, _) :: _ =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c7]|] eqn:Eb; [| discriminate] end end;
  cbv beta iota zeta in Hc;
  let Hs := fresh "Hs" in
  match type of Hc with (if ?cond then _ else _) = _ => destruct cond eqn:Hs; [| discriminate] end;
  let S1 := fresh "S1" in let S2 := fresh "S2" in let S3 := fresh "S3" in let S4 := fresh "S4" in
  apply andb_true_iff in Hs as [Hs S4]; apply andb_true_iff in Hs as [Hs S3]; apply andb_true_iff in Hs as [S1 S2];
  injection Hc as <- <- <-;
  eapply (range_gen_sim L db Gs Rs _ _ _ _ _ _ c2 c3
            (mk_cst (((c_locals c3 ++ [I64]) ++ [I64]) ++ flat ta) (c_data c3) (c_insts c3)) c7 _ _ ti ta tb _ _ ci cb
            (length (c_locals c3)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | exact Slo | exact Shi | exact (IHi _ _ _ _ _ _ E3)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E3))
  | split; [exists ([I64; I64] ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (IHb _ _ _ _ _ _ Eb)
  | exact S1 | exact S2 | exact S3 | exact S4 ].

Theorem range_sim_nomap : forall L db lo hi i b,
  sim_all L db lo -> sim_all L db hi -> sim_all L db i -> sim_all L db b -> ~ map_shape i b ->
  sim_all L db (XRange lo hi i b).
Proof.
  intros L db lo hi i b IHlo IHhi IHi IHb Hnm Gs Rs c t code c' Hc.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs lo c) as [[[tlo clo] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs hi c1) as [[[thi chi] c2]|] eqn:E2; [| discriminate].
  pose proof (IHlo _ _ _ _ _ _ E1) as Slo. pose proof (IHhi _ _ _ _ _ _ E2) as Shi.
  destruct i; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail).
  destruct b; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail).
  match type of Hc with context [XCons _ ?tl] => destruct tl; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (range_general L db Gs Rs c2 IHi IHb Slo Shi E2 Hc; fail) end.
  exfalso. apply Hnm. eexists. split; reflexivity.
Qed.

Print Assumptions range_sim_nomap.

Ltac foldv_general L db Gs Rs te c1 IHi IHb Sl Hcnt Hc :=
  cbv beta iota zeta in Hc;
  let ti := fresh "ti" in let ci := fresh "ci" in let c2 := fresh "c2" in let E2 := fresh "E2" in
  match type of Hc with context [cexp L db Gs Rs ?ei c1] =>
    destruct (cexp L db Gs Rs ei c1) as [[[ti ci] c2]|] eqn:E2; [| discriminate] end;
  unfold fresh, fresh_vt in Hc; cbn [fst snd] in Hc;
  let ta := fresh "ta" in let Ea := fresh "Ea" in
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta|] eqn:Ea; [| discriminate] end;
  cbv beta iota zeta in Hc;
  let tb := fresh "tb" in let cb := fresh "cb" in let c8 := fresh "c8" in let Eb := fresh "Eb" in
  match type of Hc with context [cexp L db Gs ?R ?eb ?cc] =>
    match R with (te, _) :: _ :: _ =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c8]|] eqn:Eb; [| discriminate] end end;
  cbv beta iota zeta in Hc;
  let Hs := fresh "Hs" in
  match type of Hc with (if ?cond then _ else _) = _ => destruct cond eqn:Hs; [| discriminate] end;
  let S1 := fresh "S1" in let S2 := fresh "S2" in
  apply andb_true_iff in Hs as [S1 S2];
  injection Hc as <- <- <-;
  eapply (foldv_gen_sim L db Gs Rs _ _ _ _ c1 c2
            (mk_cst (((((c_locals c2 ++ [I32]) ++ [I32]) ++ [I32]) ++ flat te) ++ flat ta) (c_data c2) (c_insts c2))
            c8 te ti ta tb _ ci cb (length (c_locals c2)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; unfold nflat; cbn; lia
  | exact Sl | exact (IHi _ _ _ _ _ _ E2)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | split; [exists ([I32; I32; I32] ++ flat te ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (IHb _ _ _ _ _ _ Eb)
  | exact S1 | exact S2 | exact Hcnt ].

(** [XFoldR] over an input array, not a map. [count_ok te] holds for
    elements of nonzero size ([count_ok_pos]). *)
Theorem foldv_sim_nomap : forall L db el ei eb,
  sim_all L db el -> sim_all L db ei -> sim_all L db eb -> ~ map_shape ei eb ->
  forall Gs Rs c t code c' te cl c1, cexp L db Gs Rs el c = Some (YV te, cl, c1) -> count_ok te ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> sim L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl IHi IHb Hnm Gs Rs c t code c' te cl c1 El Hcnt Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc.
  pose proof (IHl _ _ _ _ _ _ El) as Sl.
  destruct ei; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hcnt Hc; fail).
  destruct eb; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hcnt Hc; fail).
  match type of Hc with context [XCons _ ?tl] => destruct tl; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hcnt Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (foldv_general L db Gs Rs te c1 IHi IHb Sl Hcnt Hc; fail) end.
  exfalso. apply Hnm. eexists. split; reflexivity.
Qed.

Print Assumptions foldv_sim_nomap.

(** [XFoldR] over a list of type [YBot]: it cannot run. *)
Theorem foldr_bot_sim : forall L db el ei eb,
  sim_all L db el -> forall Gs Rs c t code c' cl c1, cexp L db Gs Rs el c = Some (YBot, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> sim L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl Gs Rs c t code c' cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc. injection Hc as <- <- <-.
  destruct (IHl _ _ _ _ _ _ El) as [X W]. split; [exact X |].
  intros M F G rho s st hp cE He Hi. apply wp_app.
  eapply wp_mono; [| apply (W M F G rho s st hp cE He Hi)].
  intros s1 st1 [_ [hp1 [_ [v [ws [_ [_ R]]]]]]]. exfalso. exact (rflat_bot _ _ _ _ R).
Qed.

Print Assumptions foldr_bot_sim.
