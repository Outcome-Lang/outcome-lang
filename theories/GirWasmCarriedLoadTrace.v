(** * The executable load's array descriptors before header installation

    The boundary is obtained from invoke, not postulated as an execution
    hypothesis. Freshness, disjointness, and byte-copy origins are separate
    properties of the list-to-array implementation; ordinary lib_ok/lib_okF
    alone do not specify them. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirCarried GirInPlace
  WasmSub WasmCodec GirWasm GirWasmProof GirWasmSim GirWasmFoot GirWasmTick GirWasmTickOut GirWasmCons
  GirWasmCarried GirWasmCarriedHdr GirWasmCarriedFoot GirWasmCarriedLayout
  GirWasmCarriedLoad GirWasmCarriedGen GirWasmCarriedLoadOwn
  GirWasmCarriedLoadOrigin GirWasmCarriedOwn.
Import ListNotations.
Local Open Scope N_scope.
Set Default Timeout 20.

Definition load_arrays (sts : list (list ty)) (rows : list (list gv))
    (m : N -> byte) (hp : N) (p c : nat -> Z) : Prop :=
  forall j tys l, nth_error sts j = Some tys -> nth_error rows j = Some l ->
    fsY tab_base (heap_base (List.length sts)) m hp
      (YA (tab_ty tys)) [V32 (p j); V32 (c j)] (GA l).

Lemma load_boundary_arrays : forall sts rows m0 mf hp0 hp,
  load_boundary sts (map GA rows) m0 mf hp0 hp ->
  exists m3 p c,
    hp0 <= hp /\ same_below hp0 m0 m3 /\
    agree_out tab_base (heap_base (List.length sts)) hp m3 mf /\
    load_arrays sts rows m3 hp p c /\ load_headers sts mf p c.
Proof.
  intros sts rows m0 mf hp0 hp (m3 & base & ts & Le & Same & Ag & Len & Types & Fields & Headers).
  set (p := fun j => ld m3 (base + nth j (offsets 0 ts) 0) 4).
  set (c := fun j => ld m3 (base + nth j (offsets 0 ts) 0 + 4) 4).
  assert (At : forall j tys, nth_error sts j = Some tys ->
    exists l off, nth_error rows j = Some l /\
      nth_error ts j = Some (YA (tab_ty tys)) /\
      nth_error (offsets 0 ts) j = Some off /\
      p j = ld m3 (base + off) 4 /\ c j = ld m3 (base + off + 4) 4 /\
      rY tab_base (heap_base (List.length sts)) m3 hp (YA (tab_ty tys)) (base + off) (GA l)).
  { intros j tys Ej.
    assert (J : (j < List.length ts)%nat) by (rewrite Len; apply nth_error_Some; congruence).
    destruct (nth_error ts j) as [t|] eqn:Et; [| apply nth_error_None in Et; lia].
    destruct (nth_error (offsets 0 ts) j) as [off|] eqn:Eoff;
      [| apply nth_error_None in Eoff; rewrite offsets_len in Eoff; lia].
    destruct (flds_nth _ _ _ _ _ j t off Fields Et Eoff) as [v [Ev R]].
    rewrite nth_error_map in Ev. destruct (nth_error rows j) as [l|] eqn:El; [| discriminate].
    injection Ev as <-. destruct (load_types_nth ts sts Types j t tys Et Ej) as [-> | ->];
      [| contradiction].
    exists l, off. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    assert (E : nth j (offsets 0 ts) 0 = off) by (apply nth_error_nth; exact Eoff).
    unfold p, c. rewrite E. auto. }
  exists m3, p, c. split; [exact Le |]. split; [exact Same |]. split; [exact Ag |]. split.
  - intros j tys l Ej El. destruct (At j tys Ej) as (l' & off & El' & Et & Eoff & Ep & Ec & R).
    rewrite El in El'. injection El' as <-. rewrite Ep, Ec.
    destruct R as [[Ib Arr] Out]. split; [apply ld4_range |].
    split; [apply ld4_range | exact Arr].
  - intros j tys Ej. destruct (At j tys Ej) as (l & off & El & Et & Eoff & Ep & Ec & R).
    destruct (tabs_eff_nth _ _ _ _ _ _ j _ off Headers Et Eoff) as [E0 [E4 E8]].
    cbn [Nat.add] in E0, E4, E8. rewrite Ep, Ec. unfold ldN.
    split; [now rewrite E0 | auto].
Qed.

(** A genh load returns GA at every slot. Consequently the array branch
    above applies to its actual execution, even though cload also accepts
    YRef results for other load programs. *)
Theorem load_genh_b_boundary_sh : forall use_ins L (P : ge -> bool),
  (forall e db, P e = true -> sime_f L db e) ->
  forall fuel pr gc sts M state b img F hp z1 tail m k s st,
  genh_b use_ins fuel pr = Some gc -> StronglySorted flt state ->
  (forall f, In f state -> In (fst f) (states_of pr)) ->
  forallb P (gp_defs (gk_load gc)) = true -> P (gp_main (gk_load gc)) = true ->
  forallb P (gp_defs (gk_dump gc)) = true -> P (gp_main (gk_dump gc)) = true ->
  load_shape L (gk_load gc) (gk_dump gc) sts M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: tail) m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts (split_rels (gk_states gc) state) b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp ->
  heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: tail) m = ONormal s st ->
  exists rows top m3 p c,
    genc_load gc state = Some (map GA rows) /\ crep pr (map GA rows) state /\ st = [V32 0] /\
    cinv M sts rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    hp <= top /\ same_below hp (mem_bytes m) m3 /\
    agree_out tab_base (heap_base (List.length sts)) top m3 (mem_bytes (s_mem s)) /\
    load_arrays sts rows m3 top p c /\ load_headers sts (mem_bytes (s_mem s)) p c.
Proof.
  intros use_ins L P Sim fuel pr gc sts M state b img F hp z1 tail m k s st
    Gen Sorted State Hd Hm Hdd Hmd Comp Export A Data Enc Agree Bound Base Run.
  destruct (load_sound_boundary_sh L P Sim (gk_load gc) (gk_dump gc)
    sts M (split_rels (gk_states gc) state) b img F hp z1 tail m k s st
    Hd Hm Hdd Hmd Comp Export A Data Enc Agree Bound Base Run)
    as (tabs & Eval & Stack & Len & C & top & Top & Foot & Trace).
  assert (Load : genc_load gc state = Some tabs).
  { unfold genc_load, ir_load, ir_load_ref.
    change (map raw_rows (split_rels (gk_states gc) state)) with
      (map raw_rel (split_rels (gk_states gc) state)). rewrite Eval. reflexivity. }
  pose proof (genh_b_load_spec use_ins fuel pr gc state tabs Gen Sorted State Load) as Rep.
  pose proof (crep_rows_of pr tabs state Rep) as Arrays.
  rewrite <- Arrays in Trace.
  destruct (load_boundary_arrays sts (map rows_of tabs) _ _ _ _ Trace)
    as (m3 & p & c & Le & Same & Ag & Arr & Headers).
  exists (map rows_of tabs), top, m3, p, c.
  rewrite Arrays. auto 12.
Qed.

Theorem load_genh_boundary_sh : forall L (P : ge -> bool),
  (forall e db, P e = true -> sime_f L db e) ->
  forall fuel pr gc sts M state b img F hp z1 tail m k s st,
  genh fuel pr = Some gc -> StronglySorted flt state ->
  (forall f, In f state -> In (fst f) (states_of pr)) ->
  forallb P (gp_defs (gk_load gc)) = true -> P (gp_main (gk_load gc)) = true ->
  forallb P (gp_defs (gk_dump gc)) = true -> P (gp_main (gk_dump gc)) = true ->
  load_shape L (gk_load gc) (gk_dump gc) sts M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: tail) m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts (split_rels (gk_states gc) state) b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp ->
  heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: tail) m = ONormal s st ->
  exists rows top m3 p c,
    genc_load gc state = Some (map GA rows) /\ crep pr (map GA rows) state /\ st = [V32 0] /\
    cinv M sts rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    hp <= top /\ same_below hp (mem_bytes m) m3 /\
    agree_out tab_base (heap_base (List.length sts)) top m3 (mem_bytes (s_mem s)) /\
    load_arrays sts rows m3 top p c /\ load_headers sts (mem_bytes (s_mem s)) p c.
Proof. exact (load_genh_b_boundary_sh true). Qed.

Theorem load_genh_boundary : forall L (P : ge -> bool),
  (forall e db, P e = true -> sime_f L db e) ->
  forall fuel pr gc ins sts outs M state b img F hp z1 tail m k s st,
  genh fuel pr = Some gc -> StronglySorted flt state ->
  (forall f, In f state -> In (fst f) (states_of pr)) ->
  forallb P (gp_defs (gk_load gc)) = true -> P (gp_main (gk_load gc)) = true ->
  forallb P (gp_defs (gk_dump gc)) = true -> P (gp_main (gk_dump gc)) = true ->
  compile_carried L (gk_step gc) (gk_load gc) (gk_dump gc) ins sts outs = Some M ->
  find_export load_name (wm_exports M) = Some (EFunc k) ->
  arena (V32 (Z.of_N hp) :: V32 z1 :: tail) m hp ->
  Forall (fun d => data_ok (d_offset d) (d_bytes d) (mem_bytes m) hp) (wm_data M) ->
  encode_rels sts (split_rels (gk_states gc) state) b = Some img ->
  wc_agrees (getm m) b img -> N.of_nat (b + List.length img) <= hp ->
  heap_base (List.length sts) <= N.of_nat b ->
  invoke F M k [V32 (Z.of_nat b)] (V32 (Z.of_N hp) :: V32 z1 :: tail) m = ONormal s st ->
  exists rows top m3 p c,
    genc_load gc state = Some (map GA rows) /\ crep pr (map GA rows) state /\ st = [V32 0] /\
    cinv M sts rows (s_globals s) (s_mem s) /\
    nth_error (s_globals s) 1 = Some (V32 (Z.of_N top)) /\
    hp <= top /\ same_below hp (mem_bytes m) m3 /\
    agree_out tab_base (heap_base (List.length sts)) top m3 (mem_bytes (s_mem s)) /\
    load_arrays sts rows m3 top p c /\ load_headers sts (mem_bytes (s_mem s)) p c.
Proof.
  intros L P Sim fuel pr gc ins sts outs M state b img F hp z1 tail m k s st
    Gen Sorted State Hd Hm Hdd Hmd Comp.
  exact (load_genh_boundary_sh L P Sim fuel pr gc sts M state b img F hp z1 tail m k s st
    Gen Sorted State Hd Hm Hdd Hmd (compile_carried_load_shape _ _ _ _ _ _ _ _ Comp)).
Qed.

Timeout 300 Print Assumptions load_boundary_arrays.
Timeout 300 Print Assumptions load_genh_boundary_sh.
Timeout 300 Print Assumptions load_genh_boundary.

(** The certificate step needs at its first call. The host source and the
    carried result name the SAME string and payload address. *)
Definition loaded_strings (sts : list (list ty)) (rows : list (list gv))
    (m0 mf : N -> byte) (hp0 hp : N) : Prop :=
  forall j tys l i v o,
    nth_error sts j = Some tys -> nth_error rows j = Some l ->
    nth_error l i = Some v -> In o (str_offs tys) ->
    let dst := ldN mf (tab_hdr j) + msize (tab_ty tys) * N.of_nat i in
    exists src txt,
      rY tab_base (heap_base (List.length sts)) m0 hp0 (tab_ty tys) src v /\
      ldN mf (dst + o) = ldN m0 (src + o) /\
      ld mf (dst + o + 4) 4 = Z.of_nat (String.length txt) /\
      str_at m0 hp0 (ldN mf (dst + o)) txt /\
      str_at mf hp (ldN mf (dst + o)) txt /\
      outs tab_base (heap_base (List.length sts))
        (ldN mf (dst + o)) (N.of_nat (String.length txt)).

Theorem load_install_certificate : forall M sts rows g mf m0 m3 hp0 hp p c,
  cinv M sts rows g mf -> nth_error g 1 = Some (V32 (Z.of_N hp)) ->
  forallb (forallb flat_col) sts = true ->
  heap_base (List.length sts) <= hp0 -> hp0 <= hp -> hp < 2 ^ 32 ->
  same_below hp0 m0 m3 ->
  agree_out tab_base (heap_base (List.length sts)) hp m3 (mem_bytes mf) ->
  load_copies sts rows m0 m3 hp0 hp p c -> load_buffers_separate sts p c ->
  load_headers sts (mem_bytes mf) p c ->
  cinv_owned M sts rows g mf /\ loaded_strings sts rows m0 (mem_bytes mf) hp0 hp.
Proof.
  intros M sts rows g mf m0 m3 hp0 hp p c C Top Flat Base Le U32 Same Ag Copies Separate Headers.
  split.
  - exact (cinv_owned_load_copies M sts rows g mf m0 m3 hp0 hp p c
      C Top Flat Base Le U32 Same Ag Copies Separate Headers).
  - exact (load_copies_string_origin sts rows m0 m3 (mem_bytes mf) hp0 hp p c
      Base Le Same Ag Copies Headers).
Qed.

Timeout 300 Print Assumptions load_install_certificate.
