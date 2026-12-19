(** Local equation correctness composed through the two whole-program roots. *)
From Stdlib Require Import List Bool Lia.
From OC Require Import Types Expr Rules Plan Gir GirGen WasmSub GirWasm
  CompilerEquations CompilerEquationsProof.
Import ListNotations.

Lemma all_some_map_mono {A B} (f g : A -> option B) :
  (forall x, refines (f x) (g x)) -> forall xs,
  refines (all_some (map f xs)) (all_some (map g xs)).
Proof. intros H xs; induction xs; cbn [map all_some]; mono H. Qed.
Local Hint Resolve all_some_map_mono : core.

Lemma cert_cg_ce_sound f : expr_refines f cg_expr ->
  forall ns pos e, refines (cert_cg_ce f ns pos e) (cg_ce ns pos e).
Proof. intros H ns pos e. apply H. Qed.
Local Hint Resolve cert_cg_ce_sound : core.

Lemma cert_cg_plan_sound f : expr_refines f cg_expr -> forall p C ns hd hd',
  (forall n, refines (hd n) (hd' n)) ->
  refines (cert_cg_plan f C ns p hd) (cg_plan C ns p hd').
Proof.
  intros H p; induction p as [|s p IH]; intros C ns hd hd' Hhd;
    [apply Hhd|]. destruct s; cbn [cert_cg_plan cg_plan]; mono H.
Qed.
Local Hint Resolve cert_cg_plan_sound : core.

Ltac mono H ::=
  first [apply refines_refl | apply refines_none | apply H | solve [eauto] |
    apply cert_cg_plan_sound; [exact H | intro; mono H] |
    apply all_some_map_mono; intro; mono H |
    apply refines_map; mono H |
    apply acc_fix_mono; intro; mono H |
    apply refines_bind; [mono H | intro; rm_pairs; cbn zeta beta iota; mono H] |
    match goal with
    | |- refines (match ?x with _ => _ end) (match ?x with _ => _ end) =>
        destruct x; cbn zeta beta iota; mono H
    end ].

Lemma cert_cg_rule_sound f : expr_refines f cg_expr ->
  rule_refines (cert_cg_rule f) cg_rule.
Proof.
  intros H C r. unfold cert_cg_rule, cg_rule.
  destruct (gbody sel0 [] (body r)) as [p cx]. mono H.
Qed.

Lemma cert_cg_merge_sound f : rule_refines f cg_rule -> forall rs ctx ts base,
  refines (cert_cg_merge f ctx ts rs base) (cg_merge ctx ts rs base).
Proof. intros H rs; induction rs; intros; cbn [cert_cg_merge cg_merge]; mono H. Qed.
Local Hint Resolve cert_cg_merge_sound : core.

Lemma cert_cg_head_sound f : rule_refines f cg_rule -> forall C rs h base,
  refines (cert_cg_head f C rs h base) (cg_head C rs h base).
Proof. intros H C rs h base; unfold cert_cg_head, cg_head; mono H. Qed.
Local Hint Resolve cert_cg_head_sound : core.

Lemma cert_cg_heads_sound f : rule_refines f cg_rule -> forall hs C rs s,
  refines (cert_cg_heads f C rs hs s) (cg_heads C rs hs s).
Proof. intros H hs; induction hs; intros; cbn [cert_cg_heads cg_heads]; mono H. Qed.
Local Hint Resolve cert_cg_heads_sound : core.

Lemma cert_sn_news_sound f : rule_refines f cg_rule -> forall hs C C' rs tots first,
  refines (cert_sn_news f C C' rs hs tots first) (sn_news C C' rs hs tots first).
Proof. intros H hs; induction hs; intros; destruct tots; cbn [cert_sn_news sn_news]; mono H. Qed.
Local Hint Resolve cert_sn_news_sound : core.

Lemma cert_cg_rec_sound f : rule_refines f cg_rule -> forall fuel rs hs s,
  refines (cert_cg_rec f fuel rs hs s) (cg_rec fuel rs hs s).
Proof. intros H fuel rs hs s; unfold cert_cg_rec, cg_rec; cbn zeta; mono H. Qed.
Local Hint Resolve cert_cg_rec_sound : core.

Lemma cert_cg_stratum_sound f : rule_refines f cg_rule -> forall fuel s rs,
  refines (cert_cg_stratum f fuel s rs) (cg_stratum fuel s rs).
Proof. intros H fuel s rs; unfold cert_cg_stratum, cg_stratum; mono H. Qed.
Local Hint Resolve cert_cg_stratum_sound : core.

Lemma cert_cg_strata_sound f : rule_refines f cg_rule -> forall ss fuel s,
  refines (cert_cg_strata f fuel s ss) (cg_strata fuel s ss).
Proof. intros H ss; induction ss; intros; cbn [cert_cg_strata cg_strata]; mono H. Qed.
Local Hint Resolve cert_cg_strata_sound : core.

Lemma cert_cg_next_sound f : rule_refines f cg_rule -> forall hs C rs s acc,
  refines (cert_cg_next f C rs hs s acc) (cg_next C rs hs s acc).
Proof. intros H hs; induction hs; intros; cbn [cert_cg_next cg_next]; mono H. Qed.
Local Hint Resolve cert_cg_next_sound : core.

Theorem cert_gen_sound f : rule_refines f cg_rule -> forall fuel p,
  refines (cert_gen f fuel p) (gen fuel p).
Proof. intros H fuel p. unfold cert_gen, gen; cbn zeta. mono H. Qed.

Lemma cert_cgh_next_sound f : rule_refines f cg_rule -> forall C rs hs s acc,
  refines (cert_cgh_next f C rs hs s acc) (cgh_next C rs hs s acc).
Proof. intros H C rs hs; induction hs as [|[h [c i]] hs IH]; intros s acc; cbn [cert_cgh_next cgh_next]; mono H. Qed.
Local Hint Resolve cert_cgh_next_sound : core.

Lemma cert_genh_sound f : rule_refines f cg_rule -> forall fuel p,
  refines (cert_genh f fuel p) (genh fuel p).
Proof. intros H fuel p. unfold cert_genh, genh; cbn zeta. mono H. Qed.
Local Hint Resolve cert_genh_sound : core.

Theorem cert_genh_checked_sound f : rule_refines f cg_rule -> forall fuel p,
  refines (cert_genh_checked f fuel p) (genh_checked fuel p).
Proof. intros H fuel p. unfold cert_genh_checked, genh_checked. mono H. Qed.

Lemma cert_cdefs_sound L db f : wasm_refines f (GirWasm.cexp L db) -> forall ds G c,
  refines (cert_cdefs L db f G ds c) (cdefs L db G ds c).
Proof. intros H ds; induction ds; intros; cbn [cert_cdefs cdefs]; mono H. Qed.
Local Hint Resolve cert_cdefs_sound : core.

Lemma cert_ctick_sound L db f : wasm_refines f (GirWasm.cexp L db) -> forall p ins outs,
  refines (cert_ctick L db f p ins outs) (ctick L db p ins outs).
Proof. intros H p ins outs. unfold cert_ctick, ctick; mono H. Qed.
Local Hint Resolve cert_ctick_sound : core.

Theorem cert_compile_tick_sound L nt f : wasm_refines f (GirWasm.cexp L (heap_base nt)) ->
  forall p ins outs, refines (cert_compile_tick f L nt p ins outs) (compile_tick L nt p ins outs).
Proof. intros H p ins outs. unfold cert_compile_tick, compile_tick; cbn zeta; mono H. Qed.

Lemma cert_cstep_sound L db f : wasm_refines f (GirWasm.cexp L db) -> forall p ins sts outs c00,
  refines (cert_cstep L db f p ins sts outs c00) (cstep L db p ins sts outs c00).
Proof. intros H p ins sts outs c00. unfold cert_cstep, cstep; mono H. Qed.
Local Hint Resolve cert_cstep_sound : core.

Lemma cert_cload_sound L db f : wasm_refines f (GirWasm.cexp L db) -> forall p sts c00,
  refines (cert_cload L db f p sts c00) (cload L db p sts c00).
Proof. intros H p sts c00. unfold cert_cload, cload; mono H. Qed.
Local Hint Resolve cert_cload_sound : core.

Lemma cert_cdump_sound L db f : wasm_refines f (GirWasm.cexp L db) -> forall p sts c00,
  refines (cert_cdump L db f p sts c00) (cdump L db p sts c00).
Proof. intros H p sts c00. unfold cert_cdump, cdump; mono H. Qed.
Local Hint Resolve cert_cdump_sound : core.

Theorem cert_compile_carried_sound L f : forall step load dump ins sts outs,
  wasm_refines f (GirWasm.cexp L (heap_base (List.length sts))) ->
  refines (cert_compile_carried f L step load dump ins sts outs) (compile_carried L step load dump ins sts outs).
Proof. intros step load dump ins sts outs H. unfold cert_compile_carried, compile_carried; cbn zeta; mono H. Qed.
