(** * Compiler loop cases with footprint preservation. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmLoop GirWasmLoopSim GirWasmWrites GirWasmLoopCases GirWasmFoldL GirWasmMap
  GirWasmFoot GirWasmRFoot GirWasmRFootSim GirWasmRFootLoop GirWasmRFootFoldL GirWasmRFootMap.
Import ListNotations.
Local Open Scope Z_scope.
Set Default Timeout 20.

Definition hd_simR (L : prim_lib) (db : N) (b : ge) : Prop :=
  forall h tl, b = XCons h tl -> sime_r L db h.

Lemma hd_simF_sim : forall L db b, hd_simR L db b -> hd_sim L db b.
Proof. intros L db b H h tl E. exact (proj1 (H h tl E)). Qed.

Theorem while_simR : forall L db en e0 ec eb,
  sime_r L db en -> sime_r L db e0 -> sime_r L db ec -> sime_r L db eb ->
  sime_r L db (XWhile en e0 ec eb).
Proof.
  intros L db en e0 ec eb IHn IH0 IHc IHb.
  split; [apply while_sim; [exact (proj1 IHn) | exact (proj1 IH0) | exact (proj1 IHc) | exact (proj1 IHb)] |].
  intros Gs Rs c t code c' Hc. apply full_simR.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs en c) as [[[tn cn] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs e0 c1) as [[[ts cs] c2]|] eqn:E2; [| discriminate].
  unfold memo_body, fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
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
  apply (while_gen_simR L db Gs Rs en e0 ec eb c c1 c2
           (mk_cst ((c_locals c2 ++ [I64]) ++ flat ta) (c_data c2) (c_insts c2)) c5 c6 tn ts ta tc tb cn cs cc0 cb
           (length (c_locals c2)) (length (c_locals c2 ++ [I64]))).
  - reflexivity.
  - rewrite length_app. cbn. lia.
  - exact (proj1 IHn _ _ _ _ _ _ E1).
  - exact (proj1 IH0 _ _ _ _ _ _ E2).
  - exact (sime_f_full _ _ _ _ _ _ _ _ _ IHn E1).
  - exact (sime_f_full _ _ _ _ _ _ _ _ _ IH0 E2).
  - exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2)).
  - split; [exists ([I64] ++ flat ta); cbn; rewrite <- app_assoc; reflexivity |].
    split; exists []; cbn; rewrite app_nil_r; reflexivity.
  - cbn. rewrite <- app_assoc. reflexivity.
  - exact (proj1 IHc _ _ _ _ _ _ Ec).
  - exact (proj1 IHb _ _ _ _ _ _ Eb).
  - exact (sime_f_full _ _ _ _ _ _ _ _ _ IHc Ec).
  - exact (sime_f_full _ _ _ _ _ _ _ _ _ IHb Eb).
  - exact S1.
  - exact S2.
  - exact S3.
  - exact S4.
Qed.

Timeout 300 Print Assumptions while_simR.

Ltac range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc :=
  cbv beta iota zeta in Hc;
  let ti := fresh "ti" in let ci := fresh "ci" in let c3 := fresh "c3" in let E3 := fresh "E3" in
  match type of Hc with context [cexp L db Gs Rs ?ei c2] =>
    destruct (cexp L db Gs Rs ei c2) as [[[ti ci] c3]|] eqn:E3; [| discriminate] end;
  unfold memo_body, fresh, fresh_vt in Hc; cbn [fst snd] in Hc;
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
  eapply (range_gen_simR L db Gs Rs _ _ _ _ _ _ c2 c3
            (mk_cst (((c_locals c3 ++ [I64]) ++ [I64]) ++ flat ta) (c_data c3) (c_insts c3)) c7 _ _ ti ta tb _ _ ci cb
            (length (c_locals c3)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | exact Slo | exact Shi | exact (proj1 IHi _ _ _ _ _ _ E3)
  | exact Flo | exact Fhi | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHi E3)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E3))
  | split; [exists ([I64; I64] ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (proj1 IHb _ _ _ _ _ _ Eb)
  | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHb Eb)
  | exact S1 | exact S2 | exact S3 | exact S4 ].

Ltac foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc :=
  cbv beta iota zeta in Hc;
  let ti := fresh "ti" in let ci := fresh "ci" in let c2 := fresh "c2" in let E2 := fresh "E2" in
  match type of Hc with context [cexp L db Gs Rs ?ei c1] =>
    destruct (cexp L db Gs Rs ei c1) as [[[ti ci] c2]|] eqn:E2; [| discriminate] end;
  unfold memo_body, fresh, fresh_vt in Hc; cbn [fst snd] in Hc;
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
  eapply (foldv_gen_simR L db Gs Rs _ _ _ _ c1 c2
            (mk_cst (((((c_locals c2 ++ [I32]) ++ [I32]) ++ [I32]) ++ flat te) ++ flat ta) (c_data c2) (c_insts c2))
            c8 te ti ta tb _ ci cb (length (c_locals c2)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; unfold nflat; cbn; lia
  | exact Sl | exact (proj1 IHi _ _ _ _ _ _ E2)
  | exact Fl | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHi E2)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | split; [exists ([I32; I32; I32] ++ flat te ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (proj1 IHb _ _ _ _ _ _ Eb)
  | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHb Eb)
  | exact S1 | exact S2 ].

Theorem range_simR : forall L db lo hi i b,
  sime_r L db lo -> sime_r L db hi -> sime_r L db i -> sime_r L db b -> hd_simR L db b ->
  sime_r L db (XRange lo hi i b).
Proof.
  intros L db lo hi i b IHlo IHhi IHi IHb Hd.
  split; [apply range_sim; [exact (proj1 IHlo) | exact (proj1 IHhi) | exact (proj1 IHi) | exact (proj1 IHb) | exact (hd_simF_sim _ _ _ Hd)] |].
  intros Gs Rs c t code c' Hc. apply full_simR.
  cbn [cexp] in Hc.
  destruct (cexp L db Gs Rs lo c) as [[[tlo clo] c1]|] eqn:E1; [| discriminate].
  destruct (cexp L db Gs Rs hi c1) as [[[thi chi] c2]|] eqn:E2; [| discriminate].
  pose proof (proj1 IHlo _ _ _ _ _ _ E1) as Slo. pose proof (proj1 IHhi _ _ _ _ _ _ E2) as Shi.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHlo E1) as Flo.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHhi E2) as Fhi.
  Timeout 180 destruct i; try (range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc; fail).
  Timeout 180 destruct b; try (range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc; fail).
  Timeout 180 match type of Hc with context [XCons _ ?tl] => destruct tl; try (range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc; fail) end.
  match type of Hc with context [uses 1 ?hh] => rename hh into h end.
  pose proof (Hd h (XVar 1) eq_refl) as IHh.
  destruct (uses 1 h || negb (sub tlo YI && sub thi YI)) eqn:Uc;
    [range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc |].
  apply orb_false_iff in Uc as [U Sb]. apply negb_false_iff in Sb. apply andb_true_iff in Sb as [Su1 Su2].
  unfold fresh, fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  match type of Hc with context [cexp L db Gs ?R h ?cc] =>
    destruct (cexp L db Gs R h cc) as [[[th ch] c11]|] eqn:Eh; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (is_scalar th) eqn:Sc; cbn [negb] in Hc; [| range_generalR L db Gs Rs c2 IHi IHb Slo Shi Flo Fhi E2 Hc].
  injection Hc as <- <- <-.
  pose proof (proj1 IHh _ _ _ _ _ _ Eh) as Sh.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHh Eh) as Fh.
  refine (range_map_genR L db Gs Rs lo hi h c c1 c2 _ c11 _ tlo thi th clo chi ch _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ Slo Shi Flo Fhi (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2)) _ _ Sh Fh _ _ Su1 Su2 U Sc).
  all: try first [ reflexivity | (rewrite ?length_app; cbn; lia) | (rewrite ?length_app; unfold nflat; cbn; lia)
             | apply ext_fresh
             | (rewrite <- !app_assoc; apply ext_fresh)
             | (split; [eexists; cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity |
                        split; exists []; cbn; rewrite app_nil_r; reflexivity])
             | (cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity)
             | (cbn; rewrite ?app_nil_r; reflexivity) ].
Timeout 180 Qed.

Timeout 300 Print Assumptions range_simR.

(** [XFoldR] over an input array, every shape. *)
Theorem foldv_simR : forall L db el ei eb,
  sime_r L db el -> sime_r L db ei -> sime_r L db eb -> hd_simR L db eb ->
  forall Gs Rs c t code c' te cl c1, cexp L db Gs Rs el c = Some (YV te, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> simFullR L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl IHi IHb Hd Gs Rs c t code c' te cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc.
  pose proof (proj1 IHl _ _ _ _ _ _ El) as Sl.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHl El) as Fl.
  Timeout 180 destruct ei; try (foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc; fail).
  Timeout 180 destruct eb; try (foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc; fail).
  Timeout 180 match type of Hc with context [XCons _ ?tl] => destruct tl; try (foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc; fail) end.
  match type of Hc with context [XVar ?n] => destruct n as [|[|n]]; try (foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc; fail) end.
  match type of Hc with context [uses 1 ?hh] => rename hh into h end.
  pose proof (Hd h (XVar 1) eq_refl) as IHh.
  destruct (uses 1 h) eqn:U; [foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc |].
  unfold fresh, fresh_vt in Hc. cbn [fst snd c_locals c_data c_insts] in Hc.
  match type of Hc with context [cexp L db Gs ?R h ?cc] =>
    destruct (cexp L db Gs R h cc) as [[[th ch] c10]|] eqn:Eh; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (is_scalar th) eqn:Sc; cbn [negb] in Hc; [| foldv_generalR L db Gs Rs te c1 IHi IHb Sl Fl Hc].
  injection Hc as <- <- <-.
  pose proof (proj1 IHh _ _ _ _ _ _ Eh) as Sh.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHh Eh) as Fh.
  refine (foldv_map_genR L db Gs Rs el h c c1 _ c10 _ te th cl ch _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ _ Sl Fl _ _ Sh Fh _ _ U Sc).
  all: try first [ reflexivity | (rewrite ?length_app; cbn; lia) | (rewrite ?length_app; unfold nflat; cbn; lia)
             | apply ext_fresh
             | (rewrite <- !app_assoc; apply ext_fresh)
             | (split; [eexists; cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity |
                        split; exists []; cbn; rewrite app_nil_r; reflexivity])
             | (cbn; rewrite <- !app_assoc, ?app_nil_r; reflexivity)
             | (cbn; rewrite ?app_nil_r; reflexivity) ].
Timeout 180 Qed.

Timeout 300 Print Assumptions foldv_simR.


Theorem foldl_simR : forall L db el ei eb,
  sime_r L db el -> sime_r L db ei -> sime_r L db eb ->
  forall Gs Rs c t code c' te cl c1, cexp L db Gs Rs el c = Some (YL te, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> simFullR L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl IHi IHb Gs Rs c t code c' te cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc.
  destruct (cexp L db Gs Rs ei c1) as [[[ti ci] c2]|] eqn:E2; [| discriminate].
  unfold memo_body, fresh, fresh_vt in Hc. cbn [fst snd] in Hc.
  match type of Hc with context [acc_fix ?n ?f ?x] => destruct (acc_fix n f x) as [ta|] eqn:Ea; [| discriminate] end.
  cbv beta iota zeta in Hc.
  match type of Hc with context [cexp L db Gs ?R eb ?cc] =>
    destruct (cexp L db Gs R eb cc) as [[[tb cb] c8]|] eqn:Eb; [| discriminate] end.
  cbv beta iota zeta in Hc.
  destruct (sub ti ta && sub tb ta) eqn:Hs; [| discriminate]. apply andb_true_iff in Hs as [S1 S2].
  injection Hc as <- <- <-.
  eapply (foldl_gen_simR L db Gs Rs el ei eb c c1 c2
            (mk_cst ((((((c_locals c2 ++ [I32]) ++ [I32]) ++ [I32]) ++ [I32]) ++ flat te) ++ flat ta) (c_data c2) (c_insts c2))
            c8 te ti ta tb cl ci cb (length (c_locals c2)));
  [ reflexivity | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; cbn; lia | cbn; rewrite ?length_app; cbn; lia
  | cbn; rewrite ?length_app; unfold nflat; cbn; lia
  | exact (proj1 IHl _ _ _ _ _ _ El) | exact (proj1 IHi _ _ _ _ _ _ E2)
  | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHl El) | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHi E2)
  | exact (proj2 (cexp_wbelow _ _ _ _ _ _ _ _ _ E2))
  | split; [exists ([I32; I32; I32; I32] ++ flat te ++ flat ta); cbn; rewrite <- !app_assoc; reflexivity |];
    split; exists []; cbn; rewrite app_nil_r; reflexivity
  | cbn; rewrite <- !app_assoc; reflexivity
  | exact (proj1 IHb _ _ _ _ _ _ Eb)
  | exact (sime_f_full _ _ _ _ _ _ _ _ _ IHb Eb)
  | exact S1 | exact S2 ].
Qed.

Timeout 300 Print Assumptions foldl_simR.


Theorem foldr_bot_simR : forall L db el ei eb,
  sime_r L db el -> forall Gs Rs c t code c' cl c1, cexp L db Gs Rs el c = Some (YBot, cl, c1) ->
  cexp L db Gs Rs (XFoldR el ei eb) c = Some (t, code, c') -> simFullR L db Gs Rs (XFoldR el ei eb) c t code c'.
Proof.
  intros L db el ei eb IHl Gs Rs c t code c' cl c1 El Hc.
  cbn [cexp] in Hc. rewrite El in Hc. cbv beta iota zeta in Hc. injection Hc as <- <- <-.
  pose proof (sime_f_full _ _ _ _ _ _ _ _ _ IHl El) as W.
  intros M F G rho s st hp cE a0 b0 He Hi. apply wp_app.
  eapply wp_mono; [| apply (W M F G rho s st hp cE a0 b0 He Hi)].
  intros s1 st1 [_ [hp1 [_ [v [ws [_ [_ R]]]]]]]. exfalso. exact (fsR_bot _ _ _ _ _ _ R).
Qed.

Timeout 300 Print Assumptions foldr_bot_simR.
Timeout 300 Print Assumptions hd_simF_sim.
