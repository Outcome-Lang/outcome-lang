(** * The compiled tick against the evaluator

    [GirWasmTick.compile_tick_sound] says the module's decoded outputs are
    what GIR's [run_prog] computes; [GirProof.gen_run_spec] says GIR's tick
    of a generated program ([GirGen.gen]) is the evaluator's [tick]. Here
    the two are composed: running the host's sequence on the module of
    [gen]'s program (inputs: the state and input facts of each relation,
    encoded by [WasmCodec.encode_rels]; outputs decoded by
    [WasmCodec.decode_rels]) gives [tick]'s next state and outputs.

    The statement is parametric in the fragment [P] the simulation covers
    ([forall e db, P e = true -> sime L db e]), as [compile_value_sound]
    is: [compile_tick_gen_okA] instantiates it with
    [GirWasmSimAll.okA]/[sim_all_ok]; when the fragment grows (the
    primitives still outside [okA]), only that instance changes. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir WasmSub GirWasm GirWasmSim GirWasmSimAll WasmCodec
  GirWasmTick GirWasmTickOut GirGen GirProof.
Import ListNotations.

(** The host's reading of a tick's decoded result relations (outputs, then
    the state relations' next facts), as [GirGen.gen_run] reads
    [ir_exec]'s. *)
Definition run_of (g : gcode) (rows : list (list (list value))) : db * db :=
  let no := length (gc_outs g) in
  (facts_of (gc_states g) (skipn no rows), facts_of (gc_outs g) (firstn no rows)).

Lemma ir_exec_tick_rows : forall p facts v, run_prog p (map raw_rel facts) = Some v ->
  ir_exec p facts = tick_rows v.
Proof.
  intros p facts v H. unfold ir_exec, ir_exec_ref.
  replace (map (fun rows => GL (map (fun vs => GL (map GRaw vs)) rows)) facts) with (map raw_rel facts) by reflexivity.
  rewrite H. destruct v; try reflexivity.
Qed.

(** A normal return of the compiled tick, decoded, is the program's
    [ir_exec]: the GIR result relations on the decoded inputs. *)
Theorem compile_tick_ir_exec : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall nt p ins outs M facts b img F g m hp s h rows,
  forallb P (gp_defs p) = true -> P (gp_main p) = true ->
  compile_tick L nt p ins outs = Some M ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels ins facts b = Some img -> wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  invoke F M (entry_index M) [V32 (Z.of_nat b)] g m = ONormal s [V32 h] ->
  decode_rels (getm (s_mem s)) outs (Z.to_nat h) = Some rows ->
  ir_exec p facts = Some rows.
Proof.
  intros L P HP nt p ins outs M facts b img F g m hp s h rows Hd Hm Hc A Hdat He Hag Hb Hi Hdec.
  destruct (compile_tick_sound L P HP nt p ins outs M facts b img F g m hp s [V32 h] Hd Hm Hc A Hdat He Hag Hb Hi)
    as (v & rows' & h' & Er & Et & Eh & Ed).
  injection Eh as <-. rewrite Hdec in Ed. destruct (wc_oks outs rows'); [| discriminate]. injection Ed as <-.
  rewrite (ir_exec_tick_rows p facts v Er). exact Et.
Qed.

(** The tick theorem against the evaluator: for a program [gen] compiles
    whose GIR is in the fragment [P], the host's sequence on the state and
    the inputs (each relation's facts, [split_rels] of the merged
    database, as [gen_run] passes them) returning normally and decoding
    to [rows] means [tick] gives the next state and outputs [run_of g rows]. *)
Theorem compile_tick_tick : forall L (P : ge -> bool), (forall e db, P e = true -> sime L db e) ->
  forall fuel pr gc nt ins outs M state inputs b img F g m hp s h rows,
  gen fuel pr = Some gc -> StronglySorted flt state ->
  forallb P (gp_defs (gc_prog gc)) = true -> P (gp_main (gc_prog gc)) = true ->
  compile_tick L nt (gc_prog gc) ins outs = Some M ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels ins (split_rels (gc_rels gc) (add_facts inputs state)) b = Some img ->
  wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  invoke F M (entry_index M) [V32 (Z.of_nat b)] g m = ONormal s [V32 h] ->
  decode_rels (getm (s_mem s)) outs (Z.to_nat h) = Some rows ->
  tick fuel pr state inputs = Some (run_of gc rows).
Proof.
  intros L P HP fuel pr gc nt ins outs M state inputs b img F g m hp s h rows Hg Ss Hd Hm Hc A Hdat He Hag Hb Hi Hdec.
  pose proof (compile_tick_ir_exec L P HP nt _ ins outs M _ b img F g m hp s h rows Hd Hm Hc A Hdat He Hag Hb Hi Hdec) as Ex.
  apply (gen_run_spec fuel pr gc state inputs); [exact Hg | exact Ss |].
  unfold gen_run. rewrite Ex. reflexivity.
Qed.

(** The fragment proved today: [GirWasmSimAll.okA], any library with
    [lib_ok] ([WasmLib.proved_lib] is one). *)
Corollary compile_tick_tick_okA : forall L, lib_ok alloc L ->
  forall fuel pr gc nt ins outs M state inputs b img F g m hp s h rows,
  gen fuel pr = Some gc -> StronglySorted flt state ->
  forallb okA (gp_defs (gc_prog gc)) = true -> okA (gp_main (gc_prog gc)) = true ->
  compile_tick L nt (gc_prog gc) ins outs = Some M ->
  arena g m hp -> Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels ins (split_rels (gc_rels gc) (add_facts inputs state)) b = Some img ->
  wc_agrees (getm m) b img -> (N.of_nat (b + length img) <= hp)%N ->
  invoke F M (entry_index M) [V32 (Z.of_nat b)] g m = ONormal s [V32 h] ->
  decode_rels (getm (s_mem s)) outs (Z.to_nat h) = Some rows ->
  tick fuel pr state inputs = Some (run_of gc rows).
Proof.
  intros L Hlib. apply (compile_tick_tick L okA). intros e db H. exact (sim_all_ok L Hlib db e H).
Qed.

Print Assumptions compile_tick_ir_exec.
Print Assumptions compile_tick_tick.
Print Assumptions compile_tick_tick_okA.
