(** * The skip path's host glue (#149): loads, inputs, reclaims, reloads

    [GirWasmOrdHost] proves the skip path's module, [skip_host W], as a
    load followed by ticks and in-module reclaims ([host_run]). The host
    (runtime/wasmrt/girwasm.ml, [instantiate_one]) does more around those
    calls; this file proves that part, for any composition whose module is
    [compile_carried_v]'s (the Section's hypotheses, as in
    [GirWasmOrdHost]), and then at [wasm_compile_w] and [wasm_compile_wf]
    of [ord_prog p] for [tick fuel p].

    - [host_put]: the host's write of an image, as [write_in] does it: the
      memory grown ([Wasmrt.mem_reserve]), the bytes written at an address
      ([Wasmio.write_view] / [write_image]), global 0 ("hp") set past them.
      [host_put_writes]: written at or above global 1, it is one of the
      theorems' host writes ([host_writes]) and the bytes read back are the
      image ([wc_agrees]); [host_put_loadable]: written at or above an
      instance's limit, the instance stays loadable. The empty image is the
      reclaim's room (global 0 raised, the memory grown).
    - [glue_clear], [glue_reset]: the module's "clear" on an instance that
      may be loaded ([loadable_at]: a fresh one, [host_fresh], or one that
      holds a state, [holds_w_loadable]) leaves one that may be loaded at
      the static data's end; "reset" on an instance that holds a state
      keeps it.
    - [glue_load]: what [load_facts] does (clear, the image at clear's
      result, load, reset); [glue_run]: what the step and the reclaim check
      do between loads, in any order and at any threshold: a tick (the
      inputs' image at or above global 1, read from "ctop"; the step; the
      rows decoded), a reclaim (global 0 raised past the room; any normal
      return, positive or 0), a reset.
    - [glue_run_sound], [glue_load_run_sound]: such a run agrees with
      [tick] from the state loaded.
    - [glue_life]: an instance's whole life, from its instantiation: loads
      each followed by a run, a load from whatever state the previous run
      left. [glue_life_sound]: every run agrees with [tick] from its load.
      The host ends an instance's life at anything outside this model (a
      trap, a failed load, rows it could not decode, a dump): the next load
      instantiates the module again.
    - [kw_step_arg]: the value the server's carried-state tick ([GirServer],
      [KW]) hands to the step is [split_rels (gk_rels g) (norm (ix_strip
      inputs))], the one [glue_run] encodes; a load gets [split_rels
      (gk_states g) s] of a state [GirServer.loadable] accepted
      ([loadable_spec]: sorted, state relations only), [glue_life]'s
      premises.

    Headline statements, at the skip path's compositions:
    [glue_life_sound_wo], [glue_load_run_sound_wo] (fused: [_wfo]). As the
    run theorems they rest on, each takes #257's open prefix obligation as
    an explicit hypothesis. *)
From Stdlib Require Import ZArith NArith List Bool Lia String Ascii Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import IncrProof.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace GirFrame
  GirSkip GirSkipW GirIndex GirOrder GirSkipWTagged
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick
  GirWasmCarried GirWasmCarriedOwn GirWasmCarriedStep GirWasmCarriedStepObl
  GirWasmCarriedLoadReady GirWasmCarriedHost
  WasmLib WasmLibStFoot Carried GirServer CompilerCertificate GirWasmEntry GirWasmEndToEnd
  GirWasmKeepView GirWasmCarriedStepV GirWasmLibCongr GirWasmNoIns
  GirWasmSkipWShape GirWasmSkipWStep GirWasmCarriedSuffixView GirWasmEndToEndW
  GirWasmCarriedLoadX GirWasmSkipWLoad GirWasmEndToEndWLoad GirWasmSkipWFused
  GirWasmReclaim GirWasmReclaimFuncs GirWasmReclaimSound GirWasmEndToEndReclaim GirWasmExport
  GirWasmOrdRun GirWasmOrdHost GirWasmAlloc.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 60.

(** ** The host's write of an image *)

(** [img] written at [a], the memory grown to at least [pages] pages, and
    global 0 set to the image's end. *)
Definition host_put (g : list val) (m : mem) (pages : N) (a : nat) (img : list ascii) : list val * mem :=
  (match g with [] => [] | _ :: r => V32 (Z.of_N (N.of_nat (a + List.length img))) :: r end,
   mk_mem (write_bytes (mem_bytes m) (N.of_nat a) (map byte_of_ascii img)) (N.max pages (mem_pages m))).

(** What the host checks before it writes: the memory may grow that far,
    holds the image, and its end is an i32. *)
Definition put_ok (m : mem) (pages : N) (a : nat) (img : list ascii) : Prop :=
  pages <= max_pages /\ N.of_nat (a + List.length img) <= N.max pages (mem_pages m) * page_size /\
  N.of_nat (a + List.length img) < 2 ^ 32.

Lemma host_put_below : forall g m pages a img x, x < N.of_nat a ->
  mem_bytes (snd (host_put g m pages a img)) x = mem_bytes m x.
Proof.
  intros g m pages a img x Lt. cbn [snd host_put mem_bytes]. unfold write_bytes.
  replace (N.of_nat a <=? x) with false by (symmetry; apply N.leb_gt; lia). reflexivity.
Qed.

Lemma host_put_agrees : forall g m pages a img, put_ok m pages a img ->
  wc_agrees (getm (snd (host_put g m pages a img))) a img.
Proof.
  intros g m pages a img (_ & Fit & _) i Hi. unfold getm. cbn [snd host_put mem_bytes mem_pages].
  unfold mem_size. cbn [mem_pages].
  replace (N.of_nat (a + i) <? N.max pages (mem_pages m) * page_size) with true
    by (symmetry; apply N.ltb_lt; lia).
  unfold write_bytes. rewrite length_map.
  replace ((N.of_nat a <=? N.of_nat (a + i)) && (N.of_nat (a + i) <? N.of_nat a + N.of_nat (List.length img)))
    with true by (symmetry; apply andb_true_iff; split; [apply N.leb_le | apply N.ltb_lt]; lia).
  replace (N.to_nat (N.of_nat (a + i) - N.of_nat a)) with i by lia.
  rewrite (nth_indep _ x00 (byte_of_ascii Ascii.zero)) by (rewrite length_map; exact Hi).
  rewrite map_nth, ascii_of_byte_of_ascii.
  symmetry. apply nth_error_nth'. exact Hi.
Qed.

Lemma host_put_arena : forall g m pages a img hp tail, g = V32 (Z.of_N hp) :: tail ->
  (mem_pages m <= max_pages) -> put_ok m pages a img -> 8 <= N.of_nat (a + List.length img) ->
  arena (fst (host_put g m pages a img)) (snd (host_put g m pages a img)) (N.of_nat (a + List.length img)).
Proof.
  intros g m pages a img hp tail -> Pg (Pm & Fit & Small) Eight. cbn [fst snd host_put].
  exists tail. split; [reflexivity |]. unfold mem_size. cbn [mem_pages].
  split; [exact Fit |]. split; [exact Eight |]. split; [exact Small | lia].
Qed.

(** Written at or above global 1: one of the theorems' host writes, and
    the bytes read back are the image. *)
Lemma host_put_writes : forall g m pages a img hp top tail,
  g = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail -> arena g m hp -> 8 <= top -> top <= N.of_nat a ->
  put_ok m pages a img ->
  host_writes g m (fst (host_put g m pages a img)) (snd (host_put g m pages a img)) /\
  nth_error (fst (host_put g m pages a img)) 0 = Some (V32 (Z.of_N (N.of_nat (a + List.length img)))) /\
  nth_error (fst (host_put g m pages a img)) 1 = Some (V32 (Z.of_N top)) /\
  wc_agrees (getm (snd (host_put g m pages a img))) a img.
Proof.
  intros g m pages a img hp top tail Eg A Eight Le Ok.
  pose proof A as (g0 & _ & _ & _ & _ & Pg).
  split; [| split; [subst g; reflexivity | split; [subst g; reflexivity | exact (host_put_agrees g m pages a img Ok)]]].
  exists hp, top, tail, (N.of_nat (a + List.length img)).
  split; [exact Eg |]. split; [subst g; reflexivity |].
  split; [lia |]. split.
  - intros x Hx. apply host_put_below. lia.
  - apply (host_put_arena g m pages a img hp (V32 (Z.of_N top) :: tail) Eg Pg Ok). lia.
Qed.

(** Written at or above an instance's limit: the instance stays loadable. *)
Lemma host_put_loadable : forall W g m lim pages a img,
  loadable_at W g m lim -> lim <= N.of_nat a -> put_ok m pages a img ->
  loadable_at W (fst (host_put g m pages a img)) (snd (host_put g m pages a img)) lim /\
  nth_error (fst (host_put g m pages a img)) 0 = Some (V32 (Z.of_N (N.of_nat (a + List.length img)))) /\
  wc_agrees (getm (snd (host_put g m pages a img))) a img.
Proof.
  intros W g m lim pages a img L Le Ok.
  pose proof L as (hp & z1 & tail & Eg & A & Lh & Base & _).
  pose proof A as (g0 & _ & _ & _ & _ & Pg).
  assert (Eight : 8 <= N.of_nat (a + List.length img)) by (unfold heap_base, tab_hdr, tab_base in Base; lia).
  split; [| split; [subst g; reflexivity | exact (host_put_agrees g m pages a img Ok)]].
  assert (Eg' : fst (host_put g m pages a img) = V32 (Z.of_N (N.of_nat (a + List.length img))) :: V32 z1 :: tail)
    by (subst g; reflexivity).
  rewrite Eg'. apply (loadable_host W g m lim tail _ z1 _ L).
  - intros x Hx. apply host_put_below. lia.
  - rewrite <- Eg'. apply (host_put_arena g m pages a img hp (V32 z1 :: tail) Eg Pg Ok Eight).
  - lia.
Qed.

(** ** "clear" and "reset" of [compile_carried_v]'s modules *)

Lemma round8_le : forall e n, e <= n * page_size -> round8 e <= n * page_size.
Proof.
  intros e n H. unfold round8, page_size in *.
  pose proof (N.div_mod (e + 7) 8 ltac:(discriminate)).
  pose proof (N.mod_lt (e + 7) 8 ltac:(discriminate)).
  set (q := (e + 7) / 8) in *. set (r := (e + 7) mod 8) in *.
  assert (8 * q <= n * 65536 + 7) by lia.
  assert (q <= n * 8192) by lia. lia.
Qed.

Lemma round8_ge : forall e, e <= round8 e.
Proof.
  intros e. unfold round8.
  pose proof (N.div_mod (e + 7) 8 ltac:(discriminate)).
  pose proof (N.mod_lt (e + 7) 8 ltac:(discriminate)). lia.
Qed.

(** The parts of the module the host's clear and reset use: [top], the
    static data's end rounded up (both globals' initial value), the data
    below it, and the two functions. *)
Lemma carried_v_shape : forall L st ld dm ins sts dsts outs M,
  compile_carried_v L st ld dm ins sts dsts outs = Some M ->
  exists d b,
    wm_data M = [mk_data (heap_base (List.length sts)) d] /\
    wm_mem_min M = round8 (heap_base (List.length sts) + N.of_nat (List.length d)) / page_size + 1 /\
    wm_mem_max M = None /\
    nth_error (wm_funcs M) b = Some reset_carried /\
    nth_error (wm_funcs M) (S b) = Some (clear_func (round8 (heap_base (List.length sts) + N.of_nat (List.length d)))) /\
    find_export reset_name (wm_exports M) = Some (EFunc b) /\
    find_export clear_name (wm_exports M) = Some (EFunc (S b)).
Proof.
  intros L st ld dm ins sts dsts outs M Module. unfold compile_carried_v in Module.
  destruct (cstep_v _ _ _ _ _ _ _) as [[fs c1]|]; [| discriminate].
  destruct (GirWasm.cload _ _ _ _ _) as [[fl c2]|]; [| discriminate].
  destruct (GirWasm.cdump _ _ _ _ _) as [[fd c3]|]; [| discriminate].
  injection Module as <-.
  exists (c_data c3), (inst_base L + List.length (c_insts c3))%nat.
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [cbn [wm_funcs]; rewrite <- (Nat.add_0_r (inst_base L + _)); apply (funcs_at L c3 _ 0); reflexivity |].
  split; [cbn [wm_funcs]; replace (S (inst_base L + List.length (c_insts c3))) with (inst_base L + List.length (c_insts c3) + 1)%nat by lia;
    apply (funcs_at L c3 _ 1); reflexivity |].
  split; reflexivity.
Qed.

(** An instance of the module exists only when [top] is an i32. *)
Lemma carried_v_top_small : forall L st ld dm ins sts dsts outs M g0 m0,
  compile_carried_v L st ld dm ins sts dsts outs = Some M -> instantiate M = Some (g0, m0) ->
  exists d, wm_data M = [mk_data (heap_base (List.length sts)) d] /\
    round8 (heap_base (List.length sts) + N.of_nat (List.length d)) < 2 ^ 32.
Proof.
  intros L st ld dm ins sts dsts outs M g0 m0 Module Inst.
  destruct (carried_v_shape _ _ _ _ _ _ _ _ _ Module) as (d & b & Dat & Min & Max & _).
  exists d. split; [exact Dat |].
  unfold instantiate in Inst. rewrite Min in Inst. unfold mem_limit in Inst. rewrite Max in Inst.
  destruct (_ <=? max_pages) eqn:Pages; [| discriminate]. apply N.leb_le in Pages.
  set (top := round8 _) in *. unfold max_pages, page_size in Pages.
  pose proof (N.div_mod top 65536 ltac:(discriminate)).
  pose proof (N.mod_lt top 65536 ltac:(discriminate)). lia.
Qed.

(** [clear_func top]: both globals set to [top], the memory unchanged. *)
Lemma clear_effect : forall M k top g m F sf st hp z1 tail,
  nth_error (wm_funcs M) k = Some (clear_func top) -> top < 2 ^ 32 ->
  g = V32 (Z.of_N hp) :: V32 z1 :: tail ->
  invoke F M k [] g m = ONormal sf st ->
  st = [V32 (Z.of_N top)] /\ s_globals sf = V32 (Z.of_N top) :: V32 (Z.of_N top) :: tail /\ s_mem sf = m.
Proof.
  intros M k top g m F sf st hp z1 tail Hk Small -> Hi.
  assert (Wrap : wrap I32 (Z.of_N top) = Z.of_N top).
  { apply wrap_small. rewrite modulus32. lia. }
  destruct F as [|F]; [unfold invoke in Hi; cbn in Hi; rewrite Hk in Hi; discriminate |].
  unfold invoke in Hi. cbn [step] in Hi. rewrite Hk in Hi.
  unfold clear_func in Hi. cbn -[wrap] in Hi. rewrite Wrap in Hi. cbn in Hi.
  injection Hi as <- <-. auto.
Qed.

(** [reset_carried]: global 0 set to global 1, the memory unchanged. *)
Lemma reset_effect : forall M k g m F sf st hp g1 tail,
  nth_error (wm_funcs M) k = Some reset_carried ->
  g = V32 (Z.of_N hp) :: V32 (Z.of_N g1) :: tail ->
  invoke F M k [] g m = ONormal sf st ->
  st = [V32 (Z.of_N g1)] /\ s_globals sf = V32 (Z.of_N g1) :: V32 (Z.of_N g1) :: tail /\ s_mem sf = m.
Proof.
  intros M k g m F sf st hp g1 tail Hk -> Hi.
  destruct F as [|F]; [unfold invoke in Hi; cbn in Hi; rewrite Hk in Hi; discriminate |].
  unfold invoke in Hi. cbn [step] in Hi. rewrite Hk in Hi. cbn in Hi.
  injection Hi as <- <-. auto.
Qed.

(** An instance that holds a state: its globals, its arena, global 1 between
    the headers and global 0. *)
Lemma holds_w_parts : forall W s g m, holds_w W s g m ->
  exists hp top tail, g = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail /\ arena g m hp /\
    heap_base (List.length (wp_sts W)) <= top <= hp.
Proof.
  intros W s g m (rows & _ & [[C _] _]).
  destruct C as (hp & g1 & tail & E & A & Le & _).
  exists hp, g1, tail. auto.
Qed.

(** ** A composition's module, as the host runs it *)

Section Glue.

Variable comp : nat -> prog -> option wasm_program.

Hypothesis comp_module : forall fuel q W, comp fuel q = Some W ->
  exists L st ld dm ins dsts outs, compile_carried_v L st ld dm ins (wp_sts W) dsts outs = Some (wp_module W).

Hypothesis comp_load : forall fuel q W s g m lim hp base img k F sf st,
  comp fuel q = Some W ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of q)) ->
  loadable_at W g m lim -> nth_error g 0 = Some (V32 (Z.of_N hp)) ->
  find_export load_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
  wc_agrees (getm m) base img ->
  lim <= N.of_nat base -> N.of_nat (base + List.length img) <= hp ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g m = ONormal sf st ->
  st = [V32 0] /\ holds_w W s (s_globals sf) (s_mem sf).

Hypothesis comp_step : forall fuel q W s g m g' m' inputs base img k F sf st hp' top,
  comp fuel q = Some W ->
  holds_w W s g m -> host_writes g m g' m' ->
  nth_error g' 0 = Some (V32 (Z.of_N hp')) -> nth_error g' 1 = Some (V32 (Z.of_N top)) ->
  find_export step_name (wm_exports (wp_module W)) = Some (EFunc k) ->
  encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) base = Some img ->
  wc_agrees (getm m') base img ->
  top <= N.of_nat base -> N.of_nat (base + List.length img) <= hp' ->
  invoke F (wp_module W) k [V32 (Z.of_nat base)] g' m' = ONormal sf st ->
  exists s' outputs h,
    tick fuel q s inputs = Some (s', outputs) /\
    st = [V32 (Z.of_N h)] /\
    holds_w W s' (s_globals sf) (s_mem sf) /\
    forall rd, decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
      outputs = facts_of (gk_outs (wp_code W)) (firstn (List.length (gk_outs (wp_code W))) rd) /\
      Rules.fresh s' s = facts_of (gk_states (wp_code W))
        (firstn (List.length (gk_states (wp_code W))) (skipn (List.length (gk_outs (wp_code W))) rd)) /\
      Rules.fresh s s' = facts_of (gk_states (wp_code W))
        (skipn (List.length (gk_outs (wp_code W)) + List.length (gk_states (wp_code W))) rd).

(** "clear" on an instance that may be loaded (a fresh one, or one that
    holds a state) leaves one that may be loaded at the static data's
    end, which it returns. *)
Lemma glue_clear : forall fuel q W g0 m0 kc g m lim F sf st,
  comp fuel q = Some W -> instantiate (skip_host W) = Some (g0, m0) ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  loadable_at W g m lim ->
  invoke F (skip_host W) kc [] g m = ONormal sf st ->
  exists top, st = [V32 (Z.of_N top)] /\ nth_error (s_globals sf) 1 = Some (V32 (Z.of_N top)) /\
    loadable_at W (s_globals sf) (s_mem sf) top.
Proof.
  intros fuel q W g0 m0 kc g m lim F sf st Comp Inst Ex L Run.
  destruct (host_export comp comp_module fuel q W clear_name kc Comp eq_refl eq_refl Ex) as [Ex0 Inv].
  rewrite Inv in Run. rewrite host_instantiate in Inst.
  destruct (comp_module fuel q W Comp) as (L0 & st0 & ld & dm & ins & dsts & outs & Module).
  destruct (carried_v_shape _ _ _ _ _ _ _ _ _ Module) as (d & b & Dat & _ & _ & _ & Fc & _ & Ec).
  destruct (carried_v_top_small _ _ _ _ _ _ _ _ _ _ _ Module Inst) as (d' & Dat' & Small).
  rewrite Dat in Dat'. injection Dat' as <-.
  rewrite Ec in Ex0. injection Ex0 as <-.
  set (top := round8 _) in Fc, Small.
  destruct L as (hp & z1 & tail & Eg & A & Lh & Base & Data).
  destruct (clear_effect _ _ top g m F sf st hp z1 tail Fc Small Eg Run) as (Est & Eg' & Em).
  rewrite Dat in Data. apply Forall_inv in Data. cbn [d_offset d_bytes] in Data. destruct Data as [DEnd DRead].
  pose proof A as (gx & _ & Hm & _ & H32 & Pg).
  assert (Ge : heap_base (List.length (wp_sts W)) + N.of_nat (List.length d) <= top) by apply round8_ge.
  assert (Fit : top <= mem_size m).
  { unfold top, mem_size. apply round8_le. unfold mem_size in Hm. lia. }
  exists top. split; [exact Est |]. rewrite Eg', Em. split; [reflexivity |].
  exists top, (Z.of_N top), tail. split; [reflexivity |].
  split; [exists (V32 (Z.of_N top) :: tail); split; [reflexivity |]; unfold heap_base, tab_hdr, tab_base in *; repeat split; lia |].
  split; [lia |]. split; [lia |].
  rewrite Dat. constructor; [| constructor]. cbn [d_offset d_bytes]. split; [exact Ge | exact DRead].
Qed.

(** "reset" on an instance that holds a state keeps it: global 0 is set to
    global 1, one of the theorems' host writes. *)
Lemma glue_reset : forall fuel q W kz s g m F sf st,
  comp fuel q = Some W ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  holds_w W s g m ->
  invoke F (skip_host W) kz [] g m = ONormal sf st ->
  holds_w W s (s_globals sf) (s_mem sf).
Proof.
  intros fuel q W kz s g m F sf st Comp Ex Holds Run.
  destruct (host_export comp comp_module fuel q W reset_name kz Comp eq_refl eq_refl Ex) as [Ex0 Inv].
  rewrite Inv in Run.
  destruct (comp_module fuel q W Comp) as (L0 & st0 & ld & dm & ins & dsts & outs & Module).
  destruct (carried_v_shape _ _ _ _ _ _ _ _ _ Module) as (d & b & _ & _ & _ & Fr & _ & Er & _).
  rewrite Er in Ex0. injection Ex0 as <-.
  destruct (holds_w_parts W s g m Holds) as (hp & top & tail & Eg & A & Lb & Lh).
  destruct (reset_effect _ _ g m F sf st hp top tail Fr Eg Run) as (_ & Eg' & Em).
  apply (holds_w_host W s g m); [exact Holds |].
  rewrite Eg', Em. exists hp, top, tail, top.
  split; [exact Eg |]. split; [reflexivity |]. split; [lia |]. split; [intros x _; reflexivity |].
  pose proof A as (gx & _ & Hm & H8 & H32 & Pg).
  exists (V32 (Z.of_N top) :: tail). split; [reflexivity |].
  unfold heap_base, tab_hdr, tab_base in Lb. repeat split; lia.
Qed.

(** What [load_facts] does: "clear", the state's image written at clear's
    result, "load" there, "reset". *)
Inductive glue_load (W : wasm_program) (kc kl kz : nat) (s : db) (g : list val) (m : mem) :
    list val -> mem -> Prop :=
| glue_load_at : forall F1 s1 base pages img F2 s2 r2 F3 s3 r3,
    invoke F1 (skip_host W) kc [] g m = ONormal s1 [V32 (Z.of_nat base)] ->
    encode_rels (wp_sts W) (split_rels (gk_states (wp_code W)) s) base = Some img ->
    put_ok (s_mem s1) pages base img ->
    invoke F2 (skip_host W) kl [V32 (Z.of_nat base)]
      (fst (host_put (s_globals s1) (s_mem s1) pages base img))
      (snd (host_put (s_globals s1) (s_mem s1) pages base img)) = ONormal s2 r2 ->
    invoke F3 (skip_host W) kz [] (s_globals s2) (s_mem s2) = ONormal s3 r3 ->
    glue_load W kc kl kz s g m (s_globals s3) (s_mem s3).

(** What the step hook and the reclaim check do between loads, in any
    order: a tick (the inputs' image at or above global 1, the step, the
    rows decoded), a reclaim (global 0 raised past the room, the memory
    grown, then the call, whatever it returns), a reset. *)
Inductive glue_run (W : wasm_program) (ks kr kz : nat) : list val -> mem ->
    list (db * list (list (list value))) -> list val -> mem -> Prop :=
| gr_done : forall g m, glue_run W ks kr kz g m [] g m
| gr_tick : forall g m hp top tail pages a inputs img F sf h rd rest g' m',
    g = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail -> top <= N.of_nat a ->
    encode_rels (wp_ins W) (split_rels (gk_rels (wp_code W)) (norm (ix_strip inputs))) a = Some img ->
    put_ok m pages a img ->
    invoke F (skip_host W) ks [V32 (Z.of_nat a)]
      (fst (host_put g m pages a img)) (snd (host_put g m pages a img)) = ONormal sf [V32 (Z.of_N h)] ->
    decode_rels (getm (s_mem sf)) (wp_rows W) (N.to_nat h) = Some rd ->
    glue_run W ks kr kz (s_globals sf) (s_mem sf) rest g' m' ->
    glue_run W ks kr kz g m ((inputs, rd) :: rest) g' m'
| gr_reclaim : forall g m hp top tail pages a F sf st evs g' m',
    g = V32 (Z.of_N hp) :: V32 (Z.of_N top) :: tail -> top <= N.of_nat a ->
    put_ok m pages a [] ->
    invoke F (skip_host W) kr [] (fst (host_put g m pages a [])) (snd (host_put g m pages a [])) = ONormal sf st ->
    glue_run W ks kr kz (s_globals sf) (s_mem sf) evs g' m' ->
    glue_run W ks kr kz g m evs g' m'
| gr_reset : forall g m F sf st evs g' m',
    invoke F (skip_host W) kz [] g m = ONormal sf st ->
    glue_run W ks kr kz (s_globals sf) (s_mem sf) evs g' m' ->
    glue_run W ks kr kz g m evs g' m'.

Theorem glue_run_sound : forall fuel q W ks kr kz, comp fuel q = Some W ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  forall evs s g m g' m', holds_w W s g m -> glue_run W ks kr kz g m evs g' m' ->
  exists s_end, ticks_agree fuel q (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel q W ks kr kz Comp Es Er Ez evs s g m g' m' Holds Run.
  destruct (host_export comp comp_module fuel q W step_name ks Comp eq_refl eq_refl Es) as [Ex0 Inv].
  revert s Holds.
  induction Run as [g m
    | g m hp top tail pages a inputs img F sf h rd rest g' m' Eg Gap Enc Ok Call Dec Rest IH
    | g m hp top tail pages a F sf st evs g' m' Eg Gap Ok Call Rest IH
    | g m F sf st evs g' m' Call Rest IH]; intros s Holds.
  - exists s. split; [reflexivity | exact Holds].
  - destruct (holds_w_parts W s g m Holds) as (hp0 & top0 & tail0 & Eg0 & A & Lb & Lh).
    rewrite Eg in Eg0. injection Eg0 as E1 E2 <-. apply N2Z.inj in E1, E2. subst hp0 top0.
    assert (Eight : 8 <= top) by (unfold heap_base, tab_hdr, tab_base in Lb; lia).
    destruct (host_put_writes g m pages a img hp top tail Eg A Eight Gap Ok) as (Host & G0 & G1 & Agree).
    rewrite Inv in Call.
    destruct (comp_step fuel q W s g m _ _ inputs a img ks F sf _ _ top
      Comp Holds Host G0 G1 Ex0 Enc Agree Gap (N.le_refl _) Call)
      as (s' & outputs & h' & Tick & Stack & Holds' & Rows).
    injection Stack as Eh. apply N2Z.inj in Eh. subst h'.
    destruct (Rows rd Dec) as (Eo & Ea & Ed).
    destruct (IH s' Holds') as (s_end & Agree' & HoldsEnd).
    exists s_end. split; [| exact HoldsEnd].
    cbn [ticks_agree]. exists s', outputs. auto.
  - destruct (holds_w_parts W s g m Holds) as (hp0 & top0 & tail0 & Eg0 & A & Lb & Lh).
    rewrite Eg in Eg0. injection Eg0 as E1 E2 <-. apply N2Z.inj in E1, E2. subst hp0 top0.
    assert (Eight : 8 <= top) by (unfold heap_base, tab_hdr, tab_base in Lb; lia).
    destruct (host_put_writes g m pages a [] hp top tail Eg A Eight Gap Ok) as (Host & _ & _ & _).
    exact (IH s (host_reclaim comp comp_module fuel q W s g m _ _ kr F sf st Comp Holds Host Er Call)).
  - exact (IH s (glue_reset fuel q W kz s g m F sf st Comp Ez Holds Call)).
Qed.

(** A load into an instance that may be loaded, then a run. *)
Theorem glue_load_run_sound : forall fuel q W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m',
  comp fuel q = Some W -> instantiate (skip_host W) = Some (g0, m0) ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of q)) ->
  loadable_at W g m lim ->
  glue_load W kc kl kz s g m g1 m1 -> glue_run W ks kr kz g1 m1 evs g' m' ->
  exists s_end, ticks_agree fuel q (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel q W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m'
    Comp Inst Ec El Es Er Ez Sorted States L Load Run.
  revert Run. destruct Load as [F1 s1 base pages img F2 s2 r2 F3 s3 r3 Clear Enc Ok Ld Reset]. intros Run.
  destruct (glue_clear fuel q W g0 m0 kc g m lim F1 s1 _ Comp Inst Ec L Clear) as (top & Est & _ & L1).
  injection Est as Eb. assert (Eb' : top <= N.of_nat base) by lia.
  destruct (host_put_loadable W _ _ top pages base img L1 Eb' Ok) as (L2 & G0 & Agree).
  destruct (host_export comp comp_module fuel q W load_name kl Comp eq_refl eq_refl El) as [El0 InvL].
  rewrite InvL in Ld.
  destruct (comp_load fuel q W s _ _ top _ base img kl F2 s2 r2 Comp Sorted States L2 G0 El0 Enc Agree
    Eb' (N.le_refl _) Ld) as [_ Holds].
  pose proof (glue_reset fuel q W kz s _ _ F3 s3 r3 Comp Ez Holds Reset) as Holds3.
  exact (glue_run_sound fuel q W ks kr kz Comp Es Er Ez evs s _ _ g' m' Holds3 Run).
Qed.


(** An instance's life, from its instantiation: loads (each of a sorted
    state whose facts are of the relations [sts], as [GirServer.loadable]
    checks), each followed by a run; each load from whatever the previous
    run left. *)
Inductive glue_life (sts : list rel) (W : wasm_program) (kc kl ks kr kz : nat) : list val -> mem ->
    list (db * list (db * list (list (list value)))) -> Prop :=
| gl_done : forall g m, glue_life sts W kc kl ks kr kz g m []
| gl_seg : forall g m s g1 m1 evs g2 m2 rest,
    StronglySorted flt s -> (forall f, In f s -> In (fst f) sts) ->
    glue_load W kc kl kz s g m g1 m1 -> glue_run W ks kr kz g1 m1 evs g2 m2 ->
    glue_life sts W kc kl ks kr kz g2 m2 rest ->
    glue_life sts W kc kl ks kr kz g m ((s, evs) :: rest).

Lemma glue_life_from : forall fuel q W kc kl ks kr kz g0 m0,
  comp fuel q = Some W ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  instantiate (skip_host W) = Some (g0, m0) ->
  forall g m segs lim, loadable_at W g m lim -> glue_life (states_of q) W kc kl ks kr kz g m segs ->
  Forall (fun seg => StronglySorted flt (fst seg) /\
    exists s_end, ticks_agree fuel q (wp_code W) (fst seg) (snd seg) s_end) segs.
Proof.
  intros fuel q W kc kl ks kr kz g0 m0 Comp Ec El Es Er Ez Inst g m segs lim L Life. revert lim L.
  induction Life as [g m | g m s g1 m1 evs g2 m2 rest Sorted States Load Run Rest IH]; intros lim L.
  - constructor.
  - destruct (glue_load_run_sound fuel q W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g2 m2
      Comp Inst Ec El Es Er Ez Sorted States L Load Run) as (s_end & Agree & Holds).
    destruct (holds_w_loadable W s_end g2 m2 Holds) as (top & _ & L2).
    constructor; [split; [exact Sorted | exists s_end; exact Agree] | exact (IH top L2)].
Qed.

(** Every run of an instance's life agrees with [tick] from its load. *)
Theorem glue_life_sound : forall fuel q W kc kl ks kr kz g m segs,
  comp fuel q = Some W ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  instantiate (skip_host W) = Some (g, m) ->
  glue_life (states_of q) W kc kl ks kr kz g m segs ->
  Forall (fun seg => StronglySorted flt (fst seg) /\
    exists s_end, ticks_agree fuel q (wp_code W) (fst seg) (snd seg) s_end) segs.
Proof.
  intros fuel q W kc kl ks kr kz g m segs Comp Ec El Es Er Ez Inst Life.
  destruct (host_fresh comp comp_module fuel q W g m Comp Inst) as (top & _ & L0).
  exact (glue_life_from fuel q W kc kl ks kr kz g m Comp Ec El Es Er Ez Inst g m segs top L0 Life).
Qed.

End Glue.

(** ** The server's arguments to the hooks ([GirServer], [KW]) *)

(** A tick through [KW]'s code hands the step [split_rels (gk_rels g) (norm
    (ix_strip inputs))], the value [glue_run] encodes, and reads the rows
    it returns as [glue_run]'s [rd] are read. *)
Lemma kw_step_arg : forall g t inputs,
  genc_tick g (pre KW t) (pre_in KW inputs) =
  match ir_step (gk_step g) (split_rels (gk_rels g) (norm (ix_strip inputs))) t with
  | Some (rows, tabs') =>
      Some (tabs', facts_of (gk_states g) (firstn (List.length (gk_states g)) (skipn (List.length (gk_outs g)) rows)),
            facts_of (gk_states g) (skipn (List.length (gk_outs g) + List.length (gk_states g)) rows),
            facts_of (gk_outs g) (firstn (List.length (gk_outs g)) rows))
  | None => None
  end.
Proof. reflexivity. Qed.

(** A load hands it [split_rels (gk_states g) s], of a state
    [GirServer.loadable] accepted: sorted, of state relations only
    ([loadable_spec]), [glue_life]'s premises. *)
Lemma kw_load_arg : forall g s, genc_load g s = ir_load (gk_load g) (split_rels (gk_states g) s).
Proof. reflexivity. Qed.

(** ** The skip path: [wasm_compile_w] at [ord_prog p], for [tick fuel p] *)

Section GlueWO.

Hypothesis step_prefix_tables_w : forall q p F s st hp G vs ws,
  step_pre_w proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem glue_load_run_sound_wo : forall fuel p W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m',
  wasm_compile_w fuel (ord_prog p) = Some W -> instantiate (skip_host W) = Some (g0, m0) ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim ->
  glue_load W kc kl kz s g m g1 m1 -> glue_run W ks kr kz g1 m1 evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m'
    Comp Inst Ec El Es Er Ez Sorted States L Load Run.
  rewrite <- (states_ord p) in States.
  destruct (glue_load_run_sound wasm_compile_w comp_module_w wasm_load_sound_w
    (wasm_step_sound_w step_prefix_tables_w) fuel (ord_prog p) W g0 m0 kc kl ks kr kz s g m lim g1 m1
    evs g' m' Comp Inst Ec El Es Er Ez Sorted States L Load Run) as (s_end & Agree & Holds).
  exists s_end. split; [| exact Holds].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree).
Qed.

Theorem glue_life_sound_wo : forall fuel p W kc kl ks kr kz g m segs,
  wasm_compile_w fuel (ord_prog p) = Some W ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  instantiate (skip_host W) = Some (g, m) ->
  glue_life (states_of p) W kc kl ks kr kz g m segs ->
  Forall (fun seg => exists s_end, ticks_agree fuel p (wp_code W) (fst seg) (snd seg) s_end) segs.
Proof.
  intros fuel p W kc kl ks kr kz g m segs Comp Ec El Es Er Ez Inst Life.
  rewrite <- (states_ord p) in Life.
  pose proof (glue_life_sound wasm_compile_w comp_module_w wasm_load_sound_w
    (wasm_step_sound_w step_prefix_tables_w) fuel (ord_prog p) W kc kl ks kr kz g m segs
    Comp Ec El Es Er Ez Inst Life) as All.
  eapply Forall_impl; [| exact All]. intros [s evs] [Sorted (s_end & Agree)].
  exists s_end. exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree).
Qed.

End GlueWO.

(** ** The same for the fused composition [wasm_compile_wf] *)

Section GlueWFO.

Hypothesis step_prefix_tables_wf : forall q p F s st hp G vs ws,
  step_pre_wf proved_lib_st q -> plan_static proved_lib_st q p ->
  step_reached q p F (cp_ip p ++ cp_prefix p) s st ->
  run_defs (map raw_rows (si_facts q) ++ tagged (si_rows q)) (gp_defs (gk_step (si_gc q))) = Some G ->
  gevals G [] (cp_es p) = Some vs -> st = rev ws ->
  minv proved_lib_st (heap_base (List.length (si_sts q))) (si_module q) (cp_cE p) (cp_Gs p) [] G []
    (List.length (c_locals (cp_c1 p))) hp s ->
  prefix_tables_v q p G vs ws s hp.

Theorem glue_load_run_sound_wfo : forall fuel p W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m',
  wasm_compile_wf fuel (ord_prog p) = Some W -> instantiate (skip_host W) = Some (g0, m0) ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  loadable_at W g m lim ->
  glue_load W kc kl kz s g m g1 m1 -> glue_run W ks kr kz g1 m1 evs g' m' ->
  exists s_end, ticks_agree fuel p (wp_code W) s evs s_end /\ holds_w W s_end g' m'.
Proof.
  intros fuel p W g0 m0 kc kl ks kr kz s g m lim g1 m1 evs g' m'
    Comp Inst Ec El Es Er Ez Sorted States L Load Run.
  rewrite <- (states_ord p) in States.
  destruct (glue_load_run_sound wasm_compile_wf comp_module_wf wasm_load_sound_wf
    (wasm_step_sound_wf step_prefix_tables_wf) fuel (ord_prog p) W g0 m0 kc kl ks kr kz s g m lim g1 m1
    evs g' m' Comp Inst Ec El Es Er Ez Sorted States L Load Run) as (s_end & Agree & Holds).
  exists s_end. split; [| exact Holds].
  exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree).
Qed.

Theorem glue_life_sound_wfo : forall fuel p W kc kl ks kr kz g m segs,
  wasm_compile_wf fuel (ord_prog p) = Some W ->
  find_export clear_name (wm_exports (skip_host W)) = Some (EFunc kc) ->
  find_export load_name (wm_exports (skip_host W)) = Some (EFunc kl) ->
  find_export step_name (wm_exports (skip_host W)) = Some (EFunc ks) ->
  find_export reclaim_name (wm_exports (skip_host W)) = Some (EFunc kr) ->
  find_export reset_name (wm_exports (skip_host W)) = Some (EFunc kz) ->
  instantiate (skip_host W) = Some (g, m) ->
  glue_life (states_of p) W kc kl ks kr kz g m segs ->
  Forall (fun seg => exists s_end, ticks_agree fuel p (wp_code W) (fst seg) (snd seg) s_end) segs.
Proof.
  intros fuel p W kc kl ks kr kz g m segs Comp Ec El Es Er Ez Inst Life.
  rewrite <- (states_ord p) in Life.
  pose proof (glue_life_sound wasm_compile_wf comp_module_wf wasm_load_sound_wf
    (wasm_step_sound_wf step_prefix_tables_wf) fuel (ord_prog p) W kc kl ks kr kz g m segs
    Comp Ec El Es Er Ez Inst Life) as All.
  eapply Forall_impl; [| exact All]. intros [s evs] [Sorted (s_end & Agree)].
  exists s_end. exact (ticks_agree_ord fuel p (wp_code W) evs s s_end Sorted Agree).
Qed.

End GlueWFO.

Timeout 300 Print Assumptions host_put_writes.
Timeout 300 Print Assumptions host_put_loadable.
Timeout 300 Print Assumptions glue_clear.
Timeout 300 Print Assumptions glue_reset.
Timeout 300 Print Assumptions glue_load_run_sound_wo.
Timeout 300 Print Assumptions glue_life_sound_wo.
Timeout 300 Print Assumptions glue_load_run_sound_wfo.
Timeout 300 Print Assumptions glue_life_sound_wfo.
Timeout 300 Print Assumptions kw_step_arg.
