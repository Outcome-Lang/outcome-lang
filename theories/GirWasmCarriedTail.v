(** * The generated state suffix and the mutation-aware call rule

    This file deliberately does not assert [sime] for PInsRows. The named
    insertion contract supplies a different postcondition, usable after
    the ordinary prefix has finished. The syntax lemma locates that suffix;
    it does not by itself prove memory-view liveness of the prefix. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OC Require Import Types Order Expr Rules Plan Gir GirGen GirProof GirWasm WasmSub
  GirWasmProof GirWasmCarried GirWasmCarriedIns.
Import ListNotations.
Set Default Timeout 20.

Definition carried_tail_expr (e : ge) : Prop :=
  match e with
  | XGlob _ => True
  | XPrim (PInsRows _) [XGlob _; XGlob _] => True
  | _ => False
  end.

Lemma cgh_next_b_tail : forall use_ins C rs hs s acc s' nexts,
  Forall (fun x => carried_tail_expr (fst x)) acc ->
  cgh_next_b use_ins C rs hs s acc = Some (s', nexts) ->
  Forall (fun x => carried_tail_expr (fst x)) nexts /\
  List.length nexts = (List.length acc + List.length hs)%nat.
Proof.
  intros use_ins C rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Ha H.
  - cbn [cgh_next_b] in H. injection H as <- <-. split; [exact Ha | cbn; lia].
  - cbn [cgh_next_b] in H. destruct (tyof C h) as [ts|] eqn:Ets; [| discriminate].
    cbn [obind] in H. destruct (use_ins && existsb (copy_n (List.length ts)) (rules_of rs h)) eqn:Copy.
    + destruct (cg_merge (fun _ => C) ts (filter (fun r => negb (copy_n (List.length ts) r)) (rules_of rs h)) XNil)
        as [da|] eqn:Em; [| discriminate]. cbn [obind] in H.
      assert (A : Forall (fun x => carried_tail_expr (fst x))
        (acc ++ [(XPrim (PInsRows ts) [XGlob c; XGlob (gs_ng s)], (dec_rows (XGlob (gs_ng s)) ts, XNil))])).
      { apply Forall_app. split; [exact Ha |]. constructor; [exact I | constructor]. }
      destruct (IH _ _ _ _ A H) as [F L]. split; [exact F |]. rewrite length_app in L. cbn in L |- *. lia.
    + destruct (cg_head C rs h XNil) as [d|] eqn:Ed; [| discriminate]. cbn [obind] in H.
      eapply IH in H; [| apply Forall_app; split; [exact Ha | constructor; [exact I | constructor]]].
      destruct H as [F L]. split; [exact F |]. rewrite length_app in L. cbn in L |- *. lia.
Qed.

Lemma cgh_next_tail : forall C rs hs s acc s' nexts,
  Forall (fun x => carried_tail_expr (fst x)) acc ->
  cgh_next C rs hs s acc = Some (s', nexts) ->
  Forall (fun x => carried_tail_expr (fst x)) nexts /\
  List.length nexts = (List.length acc + List.length hs)%nat.
Proof. exact (cgh_next_b_tail true). Qed.

(** All final state expressions are a saved definition or a two-global
    insertion. Outputs/adds/dels precede them in the tuple. *)
Theorem genh_b_step_parts : forall use_ins fuel p g, genh_b use_ins fuel p = Some g ->
  exists outputs adds dels tables,
    gp_main (gk_step g) = XTup (outputs ++ adds ++ dels ++ tables) /\
    Forall carried_tail_expr tables /\
    List.length tables = List.length (gk_states g) /\
    List.length adds = List.length tables /\ List.length dels = List.length tables.
Proof.
  intros use_ins fuel p g H. unfold genh_b in H.
  destruct (negb (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel)); [discriminate |].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r))
    (rsort (map rname (decls p))))) as [tys|]; [| discriminate]. cbn [obind] in H.
  match type of H with context [all_some (map (lookup tys) ?st)] =>
    set (states := st) in *; destruct (all_some (map (lookup tys) states)) as [stys|]; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some (map (lookup ?ridx) states)] =>
    destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Esins; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cg_strata ?f ?s0 ?ss] =>
    destruct (cg_strata f s0 ss) as [s1|] eqn:Estr; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [cgh_next_b ?u ?C ?rs ?hs s1 []] =>
    destruct (cgh_next_b u C rs hs s1 []) as [[s2 nexts]|] eqn:Enext; [| discriminate] end.
  cbn [obind] in H.
  match type of H with context [all_some ?outl] =>
    destruct (all_some outl) as [outt|]; [| discriminate] end.
  cbn [obind] in H. injection H as <-. cbn [gk_step gk_states gp_main].
  eexists _, _, _, _. split; [reflexivity |].
  destruct (cgh_next_b_tail _ _ _ _ _ _ _ _ (Forall_nil _) Enext) as [T L].
  split.
  - apply Forall_forall. intros e He. apply in_map_iff in He as [x [<- Hx]].
    rewrite Forall_forall in T. exact (T x Hx).
  - rewrite !length_map. split; [| auto].
    cbn [List.length Nat.add] in L. rewrite !length_combine, length_seq in L.
    assert (Ls : List.length sins = List.length states).
    { exact (all_some_length' _ _ _ Esins). }
    rewrite Ls in L. lia.
Qed.

Theorem genh_step_parts : forall fuel p g, genh fuel p = Some g ->
  exists outputs adds dels tables,
    gp_main (gk_step g) = XTup (outputs ++ adds ++ dels ++ tables) /\
    Forall carried_tail_expr tables /\
    List.length tables = List.length (gk_states g) /\
    List.length adds = List.length tables /\ List.length dels = List.length tables.
Proof. exact (genh_b_step_parts true). Qed.

Corollary genh_checked_b_step_parts : forall use_ins fuel p g, genh_checked_b use_ins fuel p = Some g ->
  exists outputs adds dels tables,
    gp_main (gk_step g) = XTup (outputs ++ adds ++ dels ++ tables) /\
    Forall carried_tail_expr tables /\
    List.length tables = List.length (gk_states g) /\
    List.length adds = List.length tables /\ List.length dels = List.length tables.
Proof.
  intros use_ins fuel p g H. unfold genh_checked_b in H. destruct (genh_b use_ins fuel p) as [g'|] eqn:E; [| discriminate].
  destruct (refree_prog (gk_step g') && frame_ok (gk_step g') (List.length (gk_rels g')) (List.length (gk_states g')));
    [| discriminate]. injection H as <-. exact (genh_b_step_parts _ _ _ _ E).
Qed.

Corollary genh_checked_step_parts : forall fuel p g, genh_checked fuel p = Some g ->
  exists outputs adds dels tables,
    gp_main (gk_step g) = XTup (outputs ++ adds ++ dels ++ tables) /\
    Forall carried_tail_expr tables /\
    List.length tables = List.length (gk_states g) /\
    List.length adds = List.length tables /\ List.length dels = List.length tables.
Proof. exact (genh_checked_b_step_parts true). Qed.

Lemma call_no_escape : forall M run k s st,
  match step M run (ICall k) s st with OBranch _ _ _ | OReturn _ _ => False | _ => True end.
Proof.
  intros M run k s st. cbn [step]. destruct (nth_error (wm_funcs M) k) as [f|]; [| exact I].
  destruct (Nat.leb (List.length (fn_params f)) (List.length st)); [| exact I].
  destruct (args_ok (fn_params f) (rev (firstn (List.length (fn_params f)) st))); [| exact I].
  unfold call_out. destruct (run (fn_body f)
    (mk_state (call_locals f (rev (firstn (List.length (fn_params f)) st))) (s_globals s) (s_mem s)) [])
    as [s' st'|[|n] s' st'|s' st'| |];
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact I.
Qed.

(** This is the call rule for mutation-aware suffix compilation. Its
    conclusion uses [pins_post], never [grown] or ordinary [mpost]. *)
Theorem pins_call_wp : forall L tys tl f M k F s st hp j ws old ins rest P,
  pinsrows_frame L ->
  pl_inst L (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
  lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
  arena (s_globals s) (s_mem s) hp -> pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
  (forall s', pins_post s hp j tys old ins s' ->
    wp M (exec F M) rest s' (V32 (Z.of_N (tab_hdr j)) :: st) P) ->
  wp M (exec F M) (ICall k :: rest) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) P.
Proof.
  intros L tys tl f M k F s st hp j ws old ins rest P Contract Inst Prefix Fn A Pre Done.
  apply wp_cons. pose proof (call_no_escape M (exec F M) k s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st)) as Shape.
  destruct (step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st))
    as [s' st'|n s' st'|s' st'| |] eqn:E; try exact I; try contradiction.
  destruct (Contract tys tl f M k F s st hp j ws old ins s' st' Inst Prefix Fn A Pre E) as [-> Post].
  exact (Done s' Post).
Qed.

Timeout 300 Print Assumptions cgh_next_tail.
Timeout 300 Print Assumptions genh_step_parts.
Timeout 300 Print Assumptions genh_checked_step_parts.
Timeout 300 Print Assumptions call_no_escape.
Timeout 300 Print Assumptions pins_call_wp.
