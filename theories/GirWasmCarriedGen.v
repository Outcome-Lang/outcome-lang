(** * Carried Wasm entries composed with the generated state programs *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  WasmSub GirWasm GirWasmProof GirWasmSim GirWasmFoot WasmCodec GirWasmTick
  GirWasmCarried GirWasmCarriedLoad GirWasmSimAll GirWasmLibFoot GirWasmFootAll.
Import ListNotations.

(** [crep] gives arrays at every state slot, so forgetting and rebuilding
    the array constructors is exact. *)
Lemma crep_rows_of : forall pr tabs state, crep pr tabs state ->
  map GA (map rows_of tabs) = tabs.
Proof.
  intros pr tabs state [Lt [_ [_ Htabs]]]. rewrite map_map.
  transitivity (map (fun v => v) tabs); [| apply map_id].
  apply map_ext_in. intros v Hv. apply In_nth_error in Hv as [j Ej].
  assert (Hj : (j < List.length (states_of pr))%nat).
  { rewrite <- Lt. apply nth_error_Some. congruence. }
  destruct (nth_error (states_of pr) j) as [r|] eqn:Er;
    [| apply nth_error_None in Er; lia].
  destruct (Htabs j r Er) as (gs & ts & Et & _).
  rewrite Ej in Et. injection Et as ->. reflexivity.
Qed.

(** Loading a sorted state establishes both the GIR representation and
    the Wasm carried invariant for exactly the same tables. *)
Theorem load_genh_sound : forall L (P : ge -> bool),
  (forall e db, P e = true -> sime_f L db e) ->
  forall fuel pr gc ins sts outs M state b img F hp z1 gtail m k s st,
  genh fuel pr = Some gc -> StronglySorted flt state ->
  (forall f, In f state -> In (fst f) (states_of pr)) ->
  forallb P (gp_defs (gk_load gc)) = true -> P (gp_main (gk_load gc)) = true ->
  forallb P (gp_defs (gk_dump gc)) = true -> P (gp_main (gk_dump gc)) = true ->
  compile_carried L (gk_step gc) (gk_load gc) (gk_dump gc) ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: gtail) m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts (split_rels (gk_states gc) state) b = Some img ->
  wc_agrees (getm m) b img -> (N.of_nat (b + List.length img) <= hp)%N ->
  (heap_base (List.length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: gtail) m = ONormal s st ->
  exists rows, genc_load gc state = Some (map GA rows) /\
    crep pr (map GA rows) state /\ st = [V32 0] /\
    cinv M sts rows (s_globals s) (s_mem s).
Proof.
  intros L P HP fuel pr gc ins sts outs M state b img F hp z1 gtail m k s st
    Hg Ss Hsr Hd Hm Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi.
  destruct (load_sound L P HP (gk_step gc) (gk_load gc) (gk_dump gc) ins sts outs M
    (split_rels (gk_states gc) state) b img F hp z1 gtail m k s st
    Hd Hm Hdd Hmd Hc Hk A Hdat He Hag Hb Hbb Hi)
    as (tabs & Er & Est & Lt & Hcv).
  assert (Hl : genc_load gc state = Some tabs).
  { unfold genc_load, ir_load, ir_load_ref.
    change (map raw_rows (split_rels (gk_states gc) state)) with
      (map raw_rel (split_rels (gk_states gc) state)).
    rewrite Er. reflexivity. }
  pose proof (genh_load_spec fuel pr gc state tabs Hg Ss Hsr Hl) as Hrep.
  exists (map rows_of tabs). rewrite (crep_rows_of pr tabs state Hrep).
  auto.
Qed.

Print Assumptions crep_rows_of.
Print Assumptions load_genh_sound.

(** Instantiate the expression hypothesis with F1's closed theorem. The
    library's ordinary and footprint contracts remain explicit. *)
Corollary load_genh_sound_okA : forall L, lib_ok alloc L -> lib_okF alloc L ->
  forall fuel pr gc ins sts outs M state b img F hp z1 gtail m k s st,
  genh fuel pr = Some gc -> StronglySorted flt state ->
  (forall f, In f state -> In (fst f) (states_of pr)) ->
  forallb okA (gp_defs (gk_load gc)) = true -> okA (gp_main (gk_load gc)) = true ->
  forallb okA (gp_defs (gk_dump gc)) = true -> okA (gp_main (gk_dump gc)) = true ->
  compile_carried L (gk_step gc) (gk_load gc) (gk_dump gc) ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: gtail) m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts (split_rels (gk_states gc) state) b = Some img ->
  wc_agrees (getm m) b img -> (N.of_nat (b + List.length img) <= hp)%N ->
  (heap_base (List.length sts) <= N.of_nat b)%N ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: gtail) m = ONormal s st ->
  exists rows, genc_load gc state = Some (map GA rows) /\
    crep pr (map GA rows) state /\ st = [V32 0] /\
    cinv M sts rows (s_globals s) (s_mem s).
Proof.
  intros L Hlib Hfoot. apply (load_genh_sound L okA).
  intros e db He. exact (sime_f_all L db e Hlib Hfoot He).
Qed.

Print Assumptions load_genh_sound_okA.
