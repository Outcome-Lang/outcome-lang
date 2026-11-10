(** * WasmPrimNil: the generator's untyped empty list under [PArr] and the
    row merges, proved ([inst_ok] and [inst_okF])

    The compiler types [XNil] as [YL YBot] ([GirWasm.cexp]): a list of no
    element type, whose only value is the empty list (its cells would hold
    [YBot] values, which [rmem] relates to nothing). The generator builds a
    head's table from [XNil] ([GirGen.cg_head]: [PArr [m]] where [m] is
    [XNil] for a head without rules, else merges starting from [XNil]), so
    the carried step asks for these instances:

    - [PArr] on [YL YBot]: the empty array, at [YA YBot] (the bench
      library's result type), as (0, 0) ([f_nil_arr]);
    - [PMergeRows]/[PMinusRows] on [YL YBot; YV t]: [gmerge [] b = b] (the
      second argument's own words) and [gminus [] b = []] (the empty
      vector (0, 0)) ([f_nil_l]);
    - [PMergeRows]/[PMinusRows] on [YV t; YL YBot]: [gmerge a [] = a] and
      [gminus a [] = a], the first argument's own words ([f_nil_r]).

    Those instances retain [GirWasmBench.bench_inst]'s result types.
    [PSortRows ts] on [YL YBot] additionally returns a typed empty vector
    ([f_nil_vec]): its declared row schema, current arena top and zero
    capacity let an empty replacement satisfy the carried table checks
    and allocation-provenance invariant.

    This file depends on Stdlib, [WasmSub], [GirWasm], [WasmBridge],
    [GirWasmFoot], [GirWasmLibFoot], [WasmMergeV] (for [mv_prim]) and
    [WasmPrimToList] (its call tactics). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmBridge GirWasmFoot GirWasmLibFoot WasmMergeV WasmPrimToList.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The empty list at [YL YBot] *)

Lemma rflat_nil : forall m lim ws v, rflat m lim (YL YBot) ws v -> ws = [V32 0] /\ v = GL [].
Proof.
  intros m lim ws v H.
  destruct ws as [|[p|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  destruct H as [P C]. destruct l as [|x l].
  - cbn [cells] in C. split; [| reflexivity]. f_equal. f_equal. lia.
  - cbn [cells rmem] in C. tauto.
Qed.

Lemma fsY_nil : forall a b m lim ws v, fsY a b m lim (YL YBot) ws v -> ws = [V32 0] /\ v = GL [].
Proof. intros a b m lim ws v H. exact (rflat_nil _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ H)). Qed.

(** The empty array or vector, (0, 0), at any element type. *)
Lemma rflat_empty_A : forall m lim t, rflat m lim (YA t) [V32 0; V32 0] (GA []).
Proof.
  intros m lim t. cbn [rflat]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

Lemma fsY_empty_A : forall a b m lim t, fsY a b m lim (YA t) [V32 0; V32 0] (GA []).
Proof.
  intros a b m lim t. cbn [fsY]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

Lemma rflat_empty_V : forall m lim t, rflat m lim (YV t) [V32 0; V32 0] (GL []).
Proof.
  intros m lim t. cbn [rflat]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

Lemma fsY_empty_V : forall a b m lim t, fsY a b m lim (YV t) [V32 0; V32 0] (GL []).
Proof.
  intros a b m lim t. cbn [fsY]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |]. split; [unfold inb; cbn [List.length N.of_nat]; lia | exact I].
Qed.

(** A vector's two words. *)
Lemma rflat_YV_ws : forall m lim t ws v, rflat m lim (YV t) ws v ->
  exists p c l, ws = [V32 p; V32 c] /\ v = GL l.
Proof.
  intros m lim t ws v H.
  destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction.
  exists p, c, l. auto.
Qed.

(** ** [PSortRows] on [YL YBot] *)

(** A typed empty vector starts at the current allocation top, with zero
    capacity. This also supplies the freshness needed by carried tables. *)
Definition f_nil_vec : func := mk_func [I32] [I32; I32] [] [IGlobalGet 0; IConst I32 0].

Lemma fsY_empty_top : forall a b s hp t,
  arena (s_globals s) (s_mem s) hp ->
  fsY a b (mem_bytes (s_mem s)) hp (YV t) [V32 (Z.of_N hp); V32 0] (GL []).
Proof.
  intros a b s hp t (tail & Globals & Hmem & H8 & H32 & Hpages).
  cbn [fsY]. split; [lia |]. split; [lia |].
  split; [split; [reflexivity | lia] |].
  split; [unfold inb; cbn [List.length N.of_nat]; rewrite N2Z.id; lia | exact I].
Qed.

Lemma nil_vec_step : forall M k s st hp F,
  (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_nil_vec ->
  arena (s_globals s) (s_mem s) hp ->
  step M (exec F M) (ICall k) s (rev [V32 0] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
      (rev [V32 (Z.of_N hp); V32 0] ++ st).
Proof.
  intros M k s st hp F HF Hk (tail & Globals & Bounds).
  destruct F as [|F]; [lia |]. destruct s as [locs gs m]. cbn in Globals. subst gs.
  unfold f_nil_vec in Hk. tl_enter Hk.
  cbn [seq step exec_basic nth_error s_globals mkval]. tl_done.
Qed.

Theorem nil_sort_inst : forall L ts,
  inst_ok GirWasm.alloc L (PSortRows ts) [YL YBot] (YV (YT (map ty_gty ts))) f_nil_vec.
Proof.
  intros L ts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  change (prim_sem (PSortRows ts) [GL []]) with (Some (GL [])). split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF.
    rewrite (nil_vec_step M k s st hp F HF Hk Har).
    apply tl_spec_same; [exact Har |].
    eapply fsY_rflat. exact (fsY_empty_top 0 0 s hp _ Har).
  - intros v _. exists 1%nat. rewrite (nil_vec_step M k s st hp 1 (le_n _) Hk Har). discriminate.
Qed.

Theorem nil_sort_instF : forall L ts,
  inst_okF GirWasm.alloc L (PSortRows ts) [YL YBot] (YV (YT (map ty_gty ts))) f_nil_vec.
Proof.
  intros L ts M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_nil _ _ _ _ _ _ A1) as [-> ->].
  change (prim_sem (PSortRows ts) [GL []]) with (Some (GL [])).
  apply call_specF_fuel with (N := 1%nat). intros F HF.
  rewrite (nil_vec_step M k s st hp F HF Hk Har).
  apply (call_specF_same s st hp); [exact Har | apply fsY_empty_top; exact Har].
Qed.

Print Assumptions nil_sort_inst.
Print Assumptions nil_sort_instF.

(** ** [PArr] on [YL YBot] *)

Definition f_nil_arr : func := mk_func [I32] [I32; I32] [] [IConst I32 0; IConst I32 0].

Lemma nil_arr_step : forall M k s st F, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_nil_arr ->
  step M (exec F M) (ICall k) s (rev [V32 0] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 0; V32 0] ++ st).
Proof.
  intros M k s st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_nil_arr in Hk. tl_enter Hk. cbn [seq step exec_basic mkval]. tl_done.
Qed.

Theorem nil_arr_inst : forall L, inst_ok GirWasm.alloc L PArr [YL YBot] (YA YBot) f_nil_arr.
Proof.
  intros L. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  change (prim_sem PArr [GL []]) with (Some (GA [])). split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_arr_step M k s st F HF Hk).
    exact (tl_spec_same s st hp (YA YBot) _ [V32 0; V32 0] Har (rflat_empty_A _ _ _)).
  - intros v _. exists 1%nat. rewrite (nil_arr_step M k s st 1 (le_n _) Hk). discriminate.
Qed.

Theorem nil_arr_instF : forall L, inst_okF GirWasm.alloc L PArr [YL YBot] (YA YBot) f_nil_arr.
Proof.
  intros L M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (fsY_nil _ _ _ _ _ _ A1) as [-> ->].
  change (prim_sem PArr [GL []]) with (Some (GA [])).
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_arr_step M k s st F HF Hk).
  apply (call_specF_same s st hp); [exact Har | apply fsY_empty_A].
Qed.

(** ** Merges with an empty first argument *)

Definition f_nil_l (minus : bool) : func :=
  mk_func [I32; I32; I32] [I32; I32] []
    (if minus then [IConst I32 0; IConst I32 0] else [ILocalGet 1; ILocalGet 2]).

Lemma nil_l_step : forall M k s p c st F minus, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some (f_nil_l minus) ->
  step M (exec F M) (ICall k) s (rev ([V32 0] ++ [V32 p; V32 c]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s))
      (rev (if minus then [V32 0; V32 0] else [V32 p; V32 c]) ++ st).
Proof.
  intros M k s p c st F minus HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_nil_l in Hk. destruct minus; tl_enter Hk; cbn [seq step exec_basic mkval nth_error s_locals]; tl_done.
Qed.

Lemma nil_l_sem : forall minus n l,
  prim_sem (mv_prim minus n) [GL []; GL l] = Some (GL (if minus then [] else l)).
Proof. intros [] n l; reflexivity. Qed.

Theorem nil_l_inst : forall L minus n t,
  inst_ok GirWasm.alloc L (mv_prim minus n) [YL YBot; YV t] (YV t) (f_nil_l minus).
Proof.
  intros L minus n t. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ A2) as [p [c [l [-> ->]]]].
  rewrite nil_l_sem. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_l_step M k s p c st F minus HF Hk).
    destruct minus.
    + exact (tl_spec_same s st hp (YV t) _ [V32 0; V32 0] Har (rflat_empty_V _ _ _)).
    + exact (tl_spec_same s st hp (YV t) _ [V32 p; V32 c] Har A2).
  - intros v _. exists 1%nat. rewrite (nil_l_step M k s p c st 1 minus (le_n _) Hk). discriminate.
Qed.

Theorem nil_l_instF : forall L minus n t,
  inst_okF GirWasm.alloc L (mv_prim minus n) [YL YBot; YV t] (YV t) (f_nil_l minus).
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsY_nil _ _ _ _ _ _ A1) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [p [c [l [-> ->]]]].
  rewrite nil_l_sem.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_l_step M k s p c st F minus HF Hk).
  apply (call_specF_same s st hp); [exact Har |].
  destruct minus; [apply fsY_empty_V | exact A2].
Qed.

(** ** Merges with an empty second argument *)

Definition f_nil_r : func := mk_func [I32; I32; I32] [I32; I32] [] [ILocalGet 0; ILocalGet 1].

Lemma nil_r_step : forall M k s p c st F, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_nil_r ->
  step M (exec F M) (ICall k) s (rev ([V32 p; V32 c] ++ [V32 0]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st).
Proof.
  intros M k s p c st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_nil_r in Hk. tl_enter Hk. cbn [seq step exec_basic nth_error s_locals]. tl_done.
Qed.

Lemma nil_r_sem : forall minus n l, prim_sem (mv_prim minus n) [GL l; GL []] = Some (GL l).
Proof. intros [] n [|x l]; reflexivity. Qed.

Theorem nil_r_inst : forall L minus n t,
  inst_ok GirWasm.alloc L (mv_prim minus n) [YV t; YL YBot] (YV t) f_nil_r.
Proof.
  intros L minus n t. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A2) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ A1) as [p [c [l [-> ->]]]].
  rewrite nil_r_sem. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_r_step M k s p c st F HF Hk).
    exact (tl_spec_same s st hp (YV t) _ [V32 p; V32 c] Har A1).
  - intros v _. exists 1%nat. rewrite (nil_r_step M k s p c st 1 (le_n _) Hk). discriminate.
Qed.

Theorem nil_r_instF : forall L minus n t,
  inst_okF GirWasm.alloc L (mv_prim minus n) [YV t; YL YBot] (YV t) f_nil_r.
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsY_nil _ _ _ _ _ _ A2) as [-> ->].
  destruct (rflat_YV_ws _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> ->]]]].
  rewrite nil_r_sem.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_r_step M k s p c st F HF Hk).
  apply (call_specF_same s st hp); [exact Har | exact A1].
Qed.

(** ** Merges of a list with the empty list, as lists

    [GirGen.cgh_next] merges a copy-rule state's input rows (a list) with
    the rows of its other next rules, [XNil] when it has none:
    [PMergeRows] on [YL t; YL YBot]. The result stays a list: the first
    argument's own word ([f_nil_rl]); with the empty list first, the
    second's (or nil for [PMinusRows]) ([f_nil_ll]). *)

Lemma rflat_YL_ws : forall m lim t ws v, rflat m lim (YL t) ws v -> exists p l, ws = [V32 p] /\ v = GL l.
Proof.
  intros m lim t ws v H.
  destruct ws as [|[p|z] [|]]; destruct v; cbn [rflat] in H; try contradiction.
  exists p, l. auto.
Qed.

Lemma rflat_nil_L : forall m lim t, rflat m lim (YL t) [V32 0] (GL []).
Proof. intros m lim t. cbn [rflat cells]. split; [lia | reflexivity]. Qed.

Lemma fsY_nil_L : forall a b m lim t, fsY a b m lim (YL t) [V32 0] (GL []).
Proof. intros a b m lim t. cbn [fsY cells cellsO]. split; [split; [lia | reflexivity] | exact I]. Qed.

Definition f_nil_rl : func := mk_func [I32; I32] [I32] [] [ILocalGet 0].

Lemma nil_rl_step : forall M k s p st F, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some f_nil_rl ->
  step M (exec F M) (ICall k) s (rev ([V32 p] ++ [V32 0]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p] ++ st).
Proof.
  intros M k s p st F HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_nil_rl in Hk. tl_enter Hk. cbn [seq step exec_basic nth_error s_locals]. tl_done.
Qed.

Theorem nil_rl_inst : forall L minus n t,
  inst_ok GirWasm.alloc L (mv_prim minus n) [YL t; YL YBot] (YL t) f_nil_rl.
Proof.
  intros L minus n t. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A2) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ A1) as [p [l [-> ->]]].
  rewrite nil_r_sem. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_rl_step M k s p st F HF Hk).
    exact (tl_spec_same s st hp (YL t) _ [V32 p] Har A1).
  - intros v _. exists 1%nat. rewrite (nil_rl_step M k s p st 1 (le_n _) Hk). discriminate.
Qed.

Theorem nil_rl_instF : forall L minus n t,
  inst_okF GirWasm.alloc L (mv_prim minus n) [YL t; YL YBot] (YL t) f_nil_rl.
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsY_nil _ _ _ _ _ _ A2) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [p [l [-> ->]]].
  rewrite nil_r_sem.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_rl_step M k s p st F HF Hk).
  apply (call_specF_same s st hp); [exact Har | exact A1].
Qed.

Definition f_nil_ll (minus : bool) : func :=
  mk_func [I32; I32] [I32] [] (if minus then [IConst I32 0] else [ILocalGet 1]).

Lemma nil_ll_step : forall M k s p st F minus, (1 <= F)%nat -> nth_error (wm_funcs M) k = Some (f_nil_ll minus) ->
  step M (exec F M) (ICall k) s (rev ([V32 0] ++ [V32 p]) ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [if minus then V32 0 else V32 p] ++ st).
Proof.
  intros M k s p st F minus HF Hk. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
  unfold f_nil_ll in Hk. destruct minus; tl_enter Hk; cbn [seq step exec_basic mkval nth_error s_locals]; tl_done.
Qed.

Theorem nil_ll_inst : forall L minus n t,
  inst_ok GirWasm.alloc L (mv_prim minus n) [YL YBot; YL t] (YL t) (f_nil_ll minus).
Proof.
  intros L minus n t. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_nil _ _ _ _ A1) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ A2) as [p [l [-> ->]]].
  rewrite nil_l_sem. split.
  - apply call_spec_fuel with (N := 1%nat). intros F HF. rewrite (nil_ll_step M k s p st F minus HF Hk).
    destruct minus.
    + exact (tl_spec_same s st hp (YL t) _ [V32 0] Har (rflat_nil_L _ _ _)).
    + exact (tl_spec_same s st hp (YL t) _ [V32 p] Har A2).
  - intros v _. exists 1%nat. rewrite (nil_ll_step M k s p st 1 minus (le_n _) Hk). discriminate.
Qed.

Theorem nil_ll_instF : forall L minus n t,
  inst_okF GirWasm.alloc L (mv_prim minus n) [YL YBot; YL t] (YL t) (f_nil_ll minus).
Proof.
  intros L minus n t M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs2 _ _ _ _ _ _ _ _ Hf) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (fsY_nil _ _ _ _ _ _ A1) as [-> ->].
  destruct (rflat_YL_ws _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A2)) as [p [l [-> ->]]].
  rewrite nil_l_sem.
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite (nil_ll_step M k s p st F minus HF Hk).
  apply (call_specF_same s st hp); [exact Har |].
  destruct minus; [apply fsY_nil_L | exact A2].
Qed.

Print Assumptions nil_arr_inst.
Print Assumptions nil_arr_instF.
Print Assumptions nil_rl_inst.
Print Assumptions nil_rl_instF.
Print Assumptions nil_ll_inst.
Print Assumptions nil_ll_instF.
Print Assumptions nil_l_inst.
Print Assumptions nil_l_instF.
Print Assumptions nil_r_inst.
Print Assumptions nil_r_instF.
