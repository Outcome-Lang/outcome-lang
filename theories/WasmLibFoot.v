(** * WasmLibFoot: the library's footprint obligation (item 8a, library part)

    [inst_okF alloc L p ats rt f]: a call of the instance [f] whose
    arguments are [fsY a b] ([GirWasmFoot]: laid out with every read
    outside [[a, b)], table headers exempt), with [b <= hp] (the arena top
    at the call), returns a result that is [fsY a b] at the new top. It is
    a separate predicate beside [GirWasm.inst_ok] (whose proofs stay as
    they are); [lib_okF] is it for every instance of a library. The
    library-call case of [simF] takes it.

    Generic lemmas, by the result's shape:
    - scalars ([YU], [YB], [YI]: [is_scalar]): [fsY] is [rflat], so every
      instance with such a result meets [inst_okF] ([inst_okF_scalar]),
      whatever its arguments;
    - a string freshly laid out at or above [b] ([fsY_str_fresh]);
    - the arguments' own words, the state untouched ([call_specF_same]).

    Proved instances: [concat_instF], [show_instF] (fresh strings at or above
    the old top), [arr_id_instF] (a view of the argument), and every
    scalar-result instance of [WasmLib.proved_inst]. [foot_lib] is
    [proved_lib] without the four row primitives whose results hold copies
    of argument rows ([PMergeRows], [PMinusRows], [PSortRows],
    [PSortPairs]): their call theorems ([WasmMergeV.mergev_inst],
    [WasmSortCall.sortv_run], [WasmPairs]) say only that the result is
    [rflat] at the new top, not where its rows' strings lie (a row with a
    string field points at the argument row's string), so [fsY] of their
    result needs a stronger call theorem: the result array at or above the
    old top and each row a byte copy of an argument row. [foot_lib_ok] and
    [foot_lib_okF]: both obligations for [foot_lib]. *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Gir WasmSub WasmPrims WasmArena WasmShow WasmArenaAlloc GirWasm WasmBridge.
From OC Require Import GirWasmFoot WasmLib.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The obligation *)

(** A list of values, each [fsY a b], by their types (as [rflats]). *)
Fixpoint fsYs (a b : N) (m : N -> byte) (lim : N) (ts : list gty) (ws : list val) (vs : list gv) : Prop :=
  match ts, vs with
  | [], [] => ws = []
  | t :: ts', v :: vs' =>
      fsY a b m lim t (firstn (List.length (flat t)) ws) v /\
      fsYs a b m lim ts' (skipn (List.length (flat t)) ws) vs'
  | _, _ => False
  end.

(** A normal return whose result (at the top the arena then has) is laid
    out is [fsY a b] there. *)
Definition call_specF (o : outcome) (st : list val) (a b : N) (rt : gty) (r : option gv) : Prop :=
  match o with
  | ONormal s' st' =>
      forall hp' res v, arena (s_globals s') (s_mem s') hp' -> st' = rev res ++ st -> r = Some v ->
        rflat (mem_bytes (s_mem s')) hp' rt res v -> fsY a b (mem_bytes (s_mem s')) hp' rt res v
  | _ => True
  end.

Definition inst_okF (alloc : func) (L : prim_lib) (p : prim) (ats : list gty) (rt : gty) (f : func) : Prop :=
  forall M k s st hp ws vs a b,
    lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
    arena (s_globals s) (s_mem s) hp -> (b <= hp)%N ->
    fsYs a b (mem_bytes (s_mem s)) hp ats ws vs ->
    forall F, call_specF (step M (exec F M) (ICall k) s (rev ws ++ st)) st a b rt (prim_sem p vs).

Definition lib_okF (alloc : func) (L : prim_lib) : Prop :=
  forall p ats rt f, pl_inst L p ats = Some (rt, f) -> inst_okF alloc L p ats rt f.

(** ** Generic facts *)

Lemma fsYs_rflats : forall a b m lim ts ws vs, fsYs a b m lim ts ws vs -> rflats m lim ts ws vs.
Proof.
  intros a b m lim ts. induction ts as [|t ts IH]; intros ws vs H; destruct vs as [|v vs];
    cbn [fsYs rflats] in *; try contradiction.
  - exact H.
  - destruct H as [H1 H2]. split; [exact (fsY_rflat _ _ _ _ _ _ _ H1) | exact (IH _ _ H2)].
Qed.

Lemma fsYs1 : forall a b m lim t ws vs, fsYs a b m lim [t] ws vs ->
  exists v, vs = [v] /\ fsY a b m lim t ws v.
Proof.
  intros a b m lim t ws [|v [|v' vs]]; cbn [fsYs]; try tauto.
  intros [A B]. exists v. split; [reflexivity |].
  rewrite <- (firstn_skipn (List.length (flat t)) ws), B, app_nil_r. exact A.
Qed.

Lemma fsYs2 : forall a b m lim t1 t2 ws vs, fsYs a b m lim [t1; t2] ws vs ->
  exists w1 w2 v1 v2, ws = w1 ++ w2 /\ vs = [v1; v2] /\ fsY a b m lim t1 w1 v1 /\ fsY a b m lim t2 w2 v2.
Proof.
  intros a b m lim t1 t2 ws [|v1 [|v2 [|v3 vs]]]; cbn [fsYs]; try tauto.
  intros [A [B C]]. do 4 eexists. split; [| split; [reflexivity | split; [exact A | exact B]]].
  rewrite <- (firstn_skipn (List.length (flat t1)) ws) at 1. f_equal.
  rewrite <- (firstn_skipn (List.length (flat t2)) (skipn _ ws)) at 1. rewrite C, app_nil_r. reflexivity.
Qed.

Lemma arena_uniq : forall g m h1 h2, arena g m h1 -> arena g m h2 -> h1 = h2.
Proof.
  intros g m h1 h2 [g1 [E1 _]] [g2 [E2 _]]. rewrite E1 in E2. injection E2 as E2 _. lia.
Qed.

Lemma rev_app_inj : forall (r r' st : list val), rev r ++ st = rev r' ++ st -> r = r'.
Proof.
  intros r r' st E. apply app_inv_tail in E.
  rewrite <- (rev_involutive r), <- (rev_involutive r'), E. reflexivity.
Qed.

(** As [WasmBridge.call_spec_fuel]: below some fuel the call runs out of
    fuel or has the same outcome. *)
Lemma call_specF_fuel : forall M k s st0 st a b rt r N,
  (forall F, (N <= F)%nat -> call_specF (step M (exec F M) (ICall k) s st0) st a b rt r) ->
  forall F, call_specF (step M (exec F M) (ICall k) s st0) st a b rt r.
Proof.
  intros M k s st0 st a b rt r N H F.
  destruct (Nat.le_gt_cases N F) as [L|L]; [apply H; exact L |].
  destruct (step M (exec F M) (ICall k) s st0) eqn:E; try exact I;
    rewrite <- E, <- (step_mono F N) by (lia || (rewrite E; discriminate)); apply H; lia.
Qed.

(** Scalars: [fsY] is [rflat] (their representation reads no memory). *)
Lemma fsY_scalar : forall a b m lim t ws v, is_scalar t = true -> rflat m lim t ws v -> fsY a b m lim t ws v.
Proof. intros a b m lim t ws v Ht H. destruct t; try discriminate; exact H. Qed.

Lemma call_specF_scalar : forall o st a b rt r, is_scalar rt = true -> call_specF o st a b rt r.
Proof.
  intros o st a b rt r Ht. destruct o; cbn [call_specF]; try exact I.
  intros hp' res v _ _ _ H. exact (fsY_scalar _ _ _ _ _ _ _ Ht H).
Qed.

(** Every instance with a scalar result meets the obligation. *)
Theorem inst_okF_scalar : forall alloc L p ats rt f, is_scalar rt = true -> inst_okF alloc L p ats rt f.
Proof. intros alloc L p ats rt f Ht M k s st hp ws vs a b _ _ _ _ _ F. apply call_specF_scalar. exact Ht. Qed.

(** A string laid out at or above [b]. *)
Lemma fsY_str_fresh : forall a b m lim q n v, (b <= Z.to_N q)%N ->
  rflat m lim YS [V32 q; V32 n] v -> fsY a b m lim YS [V32 q; V32 n] v.
Proof.
  intros a b m lim q n v Hq H. destruct v; cbn [rflat fsY] in *; try contradiction.
  split; [exact H |]. intros x H1 H2. right. lia.
Qed.

(** The arguments' own words, the state untouched. *)
Lemma call_specF_same : forall s st hp a b rt v res,
  arena (s_globals s) (s_mem s) hp -> fsY a b (mem_bytes (s_mem s)) hp rt res v ->
  call_specF (ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev res ++ st)) st a b rt (Some v).
Proof.
  intros s st hp a b rt v res Har H. cbn [call_specF s_globals s_mem]. intros hp2 res2 v2 Har2 Est Ev _.
  rewrite (arena_uniq _ _ _ _ Har2 Har). apply rev_app_inj in Est. subst res2. injection Ev as <-. exact H.
Qed.

(** [inst_ok] and [inst_okF] see a library only through its functions. *)
Lemma inst_ok_funcs : forall alloc L L' p ats rt f, pl_funcs L = pl_funcs L' ->
  inst_ok alloc L p ats rt f -> inst_ok alloc L' p ats rt f.
Proof.
  intros alloc L L' p ats rt f E [H1 [H2 H3]]. split; [exact H1 | split; [exact H2 |]].
  intros M k s st hp ws vs Hp. apply H3. unfold lib_prefix in *. rewrite E. exact Hp.
Qed.

Lemma inst_okF_funcs : forall alloc L L' p ats rt f, pl_funcs L = pl_funcs L' ->
  inst_okF alloc L p ats rt f -> inst_okF alloc L' p ats rt f.
Proof.
  intros alloc L L' p ats rt f E H M k s st hp ws vs a b Hp. apply H. unfold lib_prefix in *. rewrite E. exact Hp.
Qed.

(** ** The proved instances *)

Theorem concat_instF : forall L, inst_okF GirWasm.alloc L (PBin OConcat) [YS; YS] YS (f_concat 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats2 _ _ _ _ _ _ Hargs) as [w1 [w2 [v1 [v2 [-> [-> [A1 A2]]]]]]].
  destruct (rflat_YS _ _ _ _ A1) as [pa [a [-> [-> [Pa Sa]]]]].
  destruct (rflat_YS _ _ _ _ A2) as [pb [b [-> [-> [Pb Sb]]]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Ha : bytes_at (s_mem s) pa (list_byte_of_string a)).
  { rewrite <- (Z2N.id pa) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hb' : bytes_at (s_mem s) pb (list_byte_of_string b)).
  { rewrite <- (Z2N.id pb) by lia. apply (str_at_bytes _ hp); assumption. }
  assert (Hla : pa + Z.of_nat (List.length (list_byte_of_string a)) <= Z.of_N hp).
  { destruct Sa as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Hlb : pb + Z.of_nat (List.length (list_byte_of_string b)) <= Z.of_N hp).
  { destruct Sb as [I _]. unfold inb in I. rewrite list_byte_of_string_length. lia. }
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (fun F => concat_call_alloc M k H0 Hk F s st pa pb _ _ (Z.of_N hp) g' Eg Har' ltac:(lia) Ha Hla Hb' Hlb)
    as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 2%nat). intros F HF. destruct F as [|[|F]]; try lia.
  destruct (C F) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length a) + Z.of_nat (String.length b))]).
  { apply (rev_app_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem show_instF : forall L, inst_okF GirWasm.alloc L (PUn OShow) [YI] YS (f_show 0).
Proof.
  intros L M k s st hp ws vs a0 b0 Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  destruct (rflats1 _ _ _ _ _ Hargs) as [v1 [-> A1]].
  destruct (rflat_YI _ _ _ _ A1) as [z0 [-> [-> Rz]]].
  pose proof Har as Har0. destruct Har0 as [g' [Eg [Hle [H8 [H32 Hpg]]]]].
  assert (Har' : arena (s_globals s) (s_mem s) (Z.to_N (Z.of_N hp))) by (rewrite N2Z.id; exact Har).
  pose proof (in_range_62 z0 Rz) as Hz.
  pose proof (fun F HF => show_call_alloc M k H0 Hk F s st z0 (Z.of_N hp) g' Eg Har' ltac:(lia) Hz HF) as C.
  cbv zeta in C. rewrite !list_byte_of_string_length in C.
  cbn [rev List.app].
  apply call_specF_fuel with (N := 21%nat). intros F HF. destruct F as [|F]; try lia.
  destruct (C F ltac:(lia)) as [Et | [q [hp' [m' [Eo [Hbs [Q1 [Q2 [Q3 [Q4 [Pg Ag]]]]]]]]]]];
    [rewrite Et; exact I |].
  rewrite Eo. cbn [call_specF s_globals s_mem]. intros hp2 res v _ Est _ Hr.
  assert (Er : res = [V32 q; V32 (Z.of_nat (String.length (show_int z0)))]).
  { apply (rev_app_inj _ _ st). rewrite <- Est. reflexivity. }
  subst res. apply fsY_str_fresh; [lia | exact Hr].
Qed.

Theorem arr_id_instF : forall L te, inst_okF GirWasm.alloc L PArr [YV te] (YA te) f_arr_id.
Proof.
  intros L te M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  destruct (fsYs1 _ _ _ _ _ _ _ Hf) as [v1 [-> A1]].
  destruct (rflat_YV _ _ _ _ _ (fsY_rflat _ _ _ _ _ _ _ A1)) as [p [c [l [-> [-> _]]]]].
  change (prim_sem PArr [GL l]) with (Some (GA l)).
  assert (E : forall F, (1 <= F)%nat -> step M (exec F M) (ICall k) s (rev [V32 p; V32 c] ++ st) =
    ONormal (mk_state (s_locals s) (s_globals s) (s_mem s)) (rev [V32 p; V32 c] ++ st)).
  { intros F HF. destruct F as [|F]; [lia |]. destruct s as [locs gs m].
    unfold f_arr_id in Hk. enter_call Hk. cbn [seq step exec_basic nth_error s_locals]. call_done. }
  apply call_specF_fuel with (N := 1%nat). intros F HF. rewrite E by exact HF.
  apply (call_specF_same s st hp); [exact Har |]. exact A1.
Qed.

(** ** The library without the row primitives *)

Definition foot_ready (p : prim) : bool :=
  match p with PMergeRows _ | PMinusRows _ | PSortRows _ | PSortPairs _ _ => false | _ => true end.

Definition foot_inst (p : prim) (ats : list gty) : option (gty * func) :=
  if foot_ready p then proved_inst p ats else None.

Definition foot_lib : prim_lib := mk_prim_lib proved_funcs foot_inst.

Theorem foot_lib_ok : lib_ok GirWasm.alloc foot_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst foot_lib] in H. unfold foot_inst in H.
  destruct (foot_ready p); [| discriminate].
  exact (inst_ok_funcs _ proved_lib foot_lib _ _ _ _ eq_refl (proved_lib_ok p ats rt f H)).
Qed.

Theorem foot_lib_okF : lib_okF GirWasm.alloc foot_lib.
Proof.
  intros p ats rt f H. cbn [pl_inst foot_lib] in H. unfold foot_inst in H.
  destruct (foot_ready p) eqn:Ep; [| discriminate].
  unfold proved_inst in H.
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end;
  injection H as <- <-;
  try (cbn [foot_ready] in Ep; discriminate Ep);
  first [ apply inst_okF_scalar; reflexivity | apply concat_instF | apply show_instF | apply arr_id_instF ].
Qed.

Print Assumptions foot_lib_ok.
Print Assumptions foot_lib_okF.
