(** * WasmClosureInst: [WasmClosure2.f_closure2] proved ([inst_ok], [inst_okF])

    The reach pass's closure ([PClosure] on rows of two integers,
    [GirFuseReach]) by breadth-first search: [closure_inst] and
    [closure_instF], for the edges as an array ([eref = false]) or as a
    carried table's header ([eref = true]). The body is the setup
    ([WasmClosureSetupAll.setup_ok]) then the key loop, the fuel check and
    the result ([WasmClosureMain.main_ok]); on a normal return the three
    arrays were strictly sorted (or the scans trap), the result's rows are
    the strictly sorted rows of [tab] and those [ClosureSet.creach]
    reaches, each reached within [maxlv] edges, and the fuel is at least
    [maxlv + 2]: [ClosureSet.cl_go_is_depth] gives [cl_go]'s value. The
    result is fresh above the arena top at the call. *)

From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm WasmClosure2 GirWasmLoop WasmClosureBase WasmClosureRows.
From OC Require Import WasmClosureBfs WasmClosureGroup WasmClosureKeys WasmClosureMain WasmClosureSetupAll.
From OC Require Import ClosureCore ClosureSet WasmBridge GirWasmFoot GirWasmFootCons GirWasmLibFoot.
From OC Require WasmMerge GirWasmProof.
Import ListNotations.

Local Open Scope Z_scope.

Definition r2 : gty := YT [YI; YI].
Definition ety (eref : bool) : gty := if eref then YRef r2 else YA r2.

(** ** A call, by its body *)

Lemma call_body : forall M F k s ws st fn, nth_error (wm_funcs M) k = Some fn ->
  length ws = length (fn_params fn) -> args_ok (fn_params fn) ws = true ->
  step M (exec (S F) M) (ICall k) s (rev ws ++ st) =
  call_out s (length (fn_results fn)) st
    (seq (step M (exec F M)) (fn_body fn) (mk_state (ws ++ map default_val (fn_locals fn)) (s_globals s) (s_mem s)) []).
Proof.
  intros M F k s ws st fn Hk Hl Ha. cbn [step]. rewrite Hk. cbv zeta.
  assert (E1 : firstn (length (fn_params fn)) (rev ws ++ st) = rev ws).
  { rewrite <- Hl, <- (length_rev ws). rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all. }
  assert (E2 : skipn (length (fn_params fn)) (rev ws ++ st) = st).
  { rewrite <- Hl, <- (length_rev ws). rewrite skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
  rewrite E1, E2, rev_involutive, Ha.
  rewrite (proj2 (Nat.leb_le _ _)) by (rewrite length_app, length_rev; lia).
  reflexivity.
Qed.

Lemma call_wpx : forall M F k s ws st fn (Q : state -> list val -> Prop),
  nth_error (wm_funcs M) k = Some fn -> length ws = length (fn_params fn) -> args_ok (fn_params fn) ws = true ->
  (forall s' st', Q s' st' -> length st' = length (fn_results fn)) ->
  wpx False M (exec F M) (fn_body fn) (mk_state (ws ++ map default_val (fn_locals fn)) (s_globals s) (s_mem s)) []
    Q (fun _ _ _ => False) ->
  step M (exec (S F) M) (ICall k) s (rev ws ++ st) = OTrap \/
  exists s' st', Q s' st' /\
    step M (exec (S F) M) (ICall k) s (rev ws ++ st) = ONormal (mk_state (s_locals s) (s_globals s') (s_mem s')) (st' ++ st).
Proof.
  intros M F k s ws st fn Q Hk Hl Ha HQ W. rewrite (call_body M F k s ws st fn Hk Hl Ha).
  unfold wpx in W.
  destruct (seq (step M (exec F M)) (fn_body fn) _ []) as [s' st' | n s' st' | s' st' | |]; cbn [call_out];
    try contradiction.
  - right. exists s', st'. rewrite (HQ s' st' W), Nat.eqb_refl. split; [exact W | reflexivity].
  - left. reflexivity.
Qed.

(** ** The arguments *)

Lemma rflats4 : forall m lim t1 t2 t3 t4 ws vs, rflats m lim [t1; t2; t3; t4] ws vs ->
  exists w1 w2 w3 w4 v1 v2 v3 v4, ws = w1 ++ w2 ++ w3 ++ w4 /\ vs = [v1; v2; v3; v4] /\
    rflat m lim t1 w1 v1 /\ rflat m lim t2 w2 v2 /\ rflat m lim t3 w3 v3 /\ rflat m lim t4 w4 v4.
Proof.
  intros m lim t1 t2 t3 t4 ws [|v1 [|v2 [|v3 [|v4 [|v5 vs]]]]]; cbn [rflats]; try tauto.
  intros [A [B [C [D E]]]]. do 8 eexists.
  split; [| split; [reflexivity | split; [exact A | split; [exact B | split; [exact C | exact D]]]]].
  rewrite <- (firstn_skipn (length (flat t1)) ws) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t2)) (skipn _ ws)) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t3)) (skipn _ (skipn _ ws))) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t4)) (skipn _ (skipn _ (skipn _ ws)))) at 1. rewrite E, app_nil_r. reflexivity.
Qed.

Lemma fsYs4 : forall a b m lim t1 t2 t3 t4 ws vs, fsYs a b m lim [t1; t2; t3; t4] ws vs ->
  exists w1 w2 w3 w4 v1 v2 v3 v4, ws = w1 ++ w2 ++ w3 ++ w4 /\ vs = [v1; v2; v3; v4] /\
    fsY a b m lim t1 w1 v1 /\ fsY a b m lim t2 w2 v2 /\ fsY a b m lim t3 w3 v3 /\ fsY a b m lim t4 w4 v4.
Proof.
  intros a b m lim t1 t2 t3 t4 ws [|v1 [|v2 [|v3 [|v4 [|v5 vs]]]]]; cbn [fsYs]; try tauto.
  intros [A [B [C [D E]]]]. do 8 eexists.
  split; [| split; [reflexivity | split; [exact A | split; [exact B | split; [exact C | exact D]]]]].
  rewrite <- (firstn_skipn (length (flat t1)) ws) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t2)) (skipn _ ws)) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t3)) (skipn _ (skipn _ ws))) at 1. f_equal.
  rewrite <- (firstn_skipn (length (flat t4)) (skipn _ (skipn _ (skipn _ ws)))) at 1. rewrite E, app_nil_r. reflexivity.
Qed.

(** An array of rows of two integers. *)
Lemma rflat_r2 : forall m lim ws v, rflat m lim (YA r2) ws v ->
  exists p rows, ws = [V32 p; V32 (Z.of_nat (length rows))] /\ tab_rows v = Some (map pz rows) /\
    0 <= p < 2 ^ 32 /\ rows_at m p rows /\ Forall rinr rows /\ (Z.to_N p + 16 * N.of_nat (length rows) <= lim)%N.
Proof.
  intros m lim ws v H.
  destruct ws as [|[p|z] [|[c|z'] [|]]]; destruct v; cbn [rflat] in H; try contradiction;
    destruct H as [Hp [Hc A]]; destruct (arr_rows m lim p c l ltac:(lia) A) as [rows [-> [R [I [-> [_ B]]]]]];
    exists p, rows; (split; [reflexivity |]); (split; [reflexivity |]); (split; [lia |]);
    (split; [exact R |]); (split; [exact I | exact B]).
Qed.

(** A carried table's header: its rows' pointer and count are its first two words. *)
Lemma rflat_r2_ref : forall m lim ws v, rflat m lim (YRef r2) ws v ->
  exists h rows, ws = [V32 h] /\ tab_rows v = Some (map pz rows) /\ 0 <= h /\ (Z.to_N h + 12 <= lim)%N /\
    0 <= ld m (Z.to_N h) 4 /\ ld m (Z.to_N h + 4) 4 = Z.of_nat (length rows) /\
    rows_at m (ld m (Z.to_N h) 4) rows /\ Forall rinr rows /\
    (Z.to_N (ld m (Z.to_N h) 4) + 16 * N.of_nat (length rows) <= lim)%N.
Proof.
  intros m lim ws v H.
  destruct ws as [|[h|z] [|]]; destruct v; cbn [rflat hdr] in H; try contradiction.
  destruct H as [Hh [_ [Ib [_ [_ A]]]]]. unfold ldN in A. unfold inb in Ib.
  pose proof (ld_range' m (Z.to_N h) 4) as Lr.
  destruct (arr_rows m lim (ld m (Z.to_N h) 4) _ l ltac:(lia) A) as [rows [-> [R [I [Ec [_ B]]]]]].
  exists h, rows. split; [reflexivity |]. split; [reflexivity |]. split; [lia |]. split; [lia |].
  split; [lia |]. split; [exact Ec |]. split; [exact R |]. split; [exact I | exact B].
Qed.

(** ** The value level *)

Lemma in_range_small : forall z, 0 <= z < 2 ^ 32 -> in_range z = true.
Proof. intros z H. unfold in_range, int_min, int_max. apply andb_true_iff. split; apply Z.leb_le; lia. Qed.

Lemma edges_ok_pz : forall ez, Sorted plt ez -> Z.of_nat (length ez) < 2 ^ 32 -> cl_edges_ok (map pz ez) = true.
Proof.
  intros ez S L. unfold cl_edges_ok. rewrite gsorted_pz by exact S. rewrite length_map, in_range_small by lia.
  replace (forallb cl_dpair (map pz ez)) with true; [reflexivity |].
  symmetry. apply forallb_forall. intros x Hx. apply in_map_iff in Hx as [r [<- _]]. reflexivity.
Qed.

Lemma creach_edge : forall E tab del k z, creach E tab del k z -> exists y, In (prow y z) E.
Proof. intros E tab del k z H. destruct H as [y z _ He _ | y z _ He _]; exists y; exact He. Qed.

(** The result's rows are rows of [tab] or reached ones: integers in range. *)
Lemma out_rinr : forall tz dz ez out, Forall rinr tz -> Forall rinr dz -> Forall rinr ez ->
  (forall a b, In (a, b) out <-> In (a, b) tz \/ creach (map pz ez) (map pz tz) (map pz dz) a b) -> Forall rinr out.
Proof.
  intros tz dz ez out IT ID IE Io. apply Forall_forall. intros [a b] Hr. apply Io in Hr as [Hr | Hc].
  - rewrite Forall_forall in IT. exact (IT _ Hr).
  - destruct (WasmClosureKeys.creach_del _ _ _ _ _ Hc) as [y Hy]. destruct (creach_edge _ _ _ _ _ Hc) as [x Hx].
    apply WasmClosureKeys.in_pz' in Hy, Hx. rewrite Forall_forall in ID, IE.
    split; [exact (proj1 (ID _ Hy)) | exact (proj2 (IE _ Hx))].
Qed.

Lemma closure_value : forall ts tv dv ev fn tz dz ez out D,
  tab_rows tv = Some (map pz tz) -> tab_rows dv = Some (map pz dz) -> tab_rows ev = Some (map pz ez) ->
  Sorted plt tz -> Sorted plt ez -> Z.of_nat (length dz) < 2 ^ 32 -> Z.of_nat (length ez) < 2 ^ 32 ->
  Z.of_nat (length out) < 2 ^ 32 -> Forall rinr out -> StronglySorted plt out ->
  (forall a b, In (a, b) out <-> In (a, b) tz \/ creach (map pz ez) (map pz tz) (map pz dz) a b) ->
  (forall a b, creach (map pz ez) (map pz tz) (map pz dz) a b ->
     exists d, (d <= D)%nat /\ cdepth (map pz ez) (map pz tz) (map pz dz) a d b) ->
  Z.of_nat D + 2 <= fn ->
  prim_sem (PClosure ts) [tv; dv; ev; GI fn] = Some (GA (map pz out)).
Proof.
  intros ts tv dv ev fn tz dz ez out D Tt Td Te St Se Ld Le Lo Fo So Io Do Hf.
  cbn [prim_sem]. rewrite Tt, Td, Te. cbv beta iota. rewrite edges_ok_pz by assumption.
  rewrite (cl_go_is_depth (map pz ez) (Z.to_nat fn) (map pz tz) (map pz dz) (map pz out) D).
  - reflexivity.
  - apply ipairs_pz.
  - apply ipairs_pz.
  - apply ipairs_pz.
  - apply sorted_pz, St.
  - rewrite length_map. apply in_range_small. lia.
  - apply ipairs_pz.
  - apply sorted_pz, StronglySorted_Sorted, So.
  - rewrite length_map. apply in_range_small. lia.
  - intros x. split.
    + intros Hx. apply in_map_iff in Hx as [[a b] [<- Hr]]. apply Io in Hr as [Hr | Hc].
      * left. apply in_map, Hr.
      * right. exists a, b. split; [reflexivity | exact Hc].
    + intros [Hx | [a [b [-> Hc]]]].
      * apply in_map_iff in Hx as [[a b] [<- Hr]]. apply in_map. apply Io. left. exact Hr.
      * change (prow a b) with (pz (a, b)). apply in_map. apply Io. right. exact Hc.
  - exact Do.
  - lia.
Qed.

(** ** The body *)

Section Body.
  Variables (M : wmodule) (P : list val) (g' : list val).
  Hypothesis H0 : nth_error (wm_funcs M) 0 = Some GirWasm.alloc.
  Variables (tz dz ez : list (Z * Z)) (tp dp ep : Z) (m : mem) (hp : N) (fl : nat) (fn : Z).
  Hypothesis Hp0 : nth_error P 0 = Some (V32 tp).
  Hypothesis Hp1 : nth_error P 1 = Some (V32 (Z.of_nat (length tz))).
  Hypothesis Hp2 : nth_error P 2 = Some (V32 dp).
  Hypothesis Hp3 : nth_error P 3 = Some (V32 (Z.of_nat (length dz))).
  Hypothesis Htp : 0 <= tp. Hypothesis Hdp : 0 <= dp. Hypothesis Hep : 0 <= ep.
  Hypothesis Htz : (Z.to_N tp + 16 * N.of_nat (length tz) <= hp)%N.
  Hypothesis Hdz : (Z.to_N dp + 16 * N.of_nat (length dz) <= hp)%N.
  Hypothesis Hez : (Z.to_N ep + 16 * N.of_nat (length ez) <= hp)%N.
  Hypothesis RT : rows_at (mem_bytes m) tp tz.
  Hypothesis RD : rows_at (mem_bytes m) dp dz.
  Hypothesis RE : rows_at (mem_bytes m) ep ez.
  Hypothesis IT : Forall rinr tz. Hypothesis ID : Forall rinr dz. Hypothesis IE : Forall rinr ez.
  Hypothesis Har : arena (V32 (Z.of_N hp) :: g') m hp.
  Hypothesis Hfl : nth_error P fl = Some (V64 (wrap I64 fn)).
  Hypothesis Hfn : in_range fn = true.

  (** A normal return: the result's two words, fresh rows above [hp]. *)
  Definition BQ (s : state) (st : list val) : Prop :=
    exists oa out D, st = [V32 (Z.of_nat (length out)); V32 oa] /\
      s_globals s = V32 (oa + 16 * Z.of_nat (length out)) :: g' /\
      arena (s_globals s) (s_mem s) (Z.to_N (oa + 16 * Z.of_nat (length out))) /\ (hp <= Z.to_N oa)%N /\ 0 <= oa /\
      same_below hp (mem_bytes m) (mem_bytes (s_mem s)) /\ rows_at (mem_bytes (s_mem s)) oa out /\
      Sorted plt tz /\ Sorted plt dz /\ Sorted plt ez /\ StronglySorted plt out /\
      (forall a b, In (a, b) out <-> In (a, b) tz \/ creach (map pz ez) (map pz tz) (map pz dz) a b) /\
      (forall a b, creach (map pz ez) (map pz tz) (map pz dz) a b ->
         exists d, (d <= D)%nat /\ cdepth (map pz ez) (map pz tz) (map pz dz) a d b) /\
      Z.of_nat D + 2 <= fn.

  Definition fuel_bound : nat := (4 * (length tz + length dz + length ez) + 3 * Z.to_nat (2 ^ 24) + 16)%nat.

  Lemma body_ok : forall F f, (fuel_bound <= F)%nat -> f kEp = ep -> f kEn = Z.of_nat (length ez) ->
    wpx False M (exec F M) (clq_body (length P) fl) (mk_state (P ++ enc f) (V32 (Z.of_N hp) :: g') m) [] BQ
      (fun _ _ _ => False).
  Proof.
    intros F f HF Fep Fen.
    pose proof (WasmMerge.arena_facts _ _ _ Har) as [Hsz [H8 H32]].
    pose proof (in_range_62 _ Hfn) as Rfn.
    rewrite body_split.
    refine (setup_ok M P g' H0 tz dz ez tp dp ep m hp Hp0 Hp1 Hp2 Hp3 Htp Hdp Hep Htz Hdz Hez RT RD RE IT ID IE Har
              F f _ _ _ _ ltac:(unfold fuel_bound in HF; lia) Fep Fen _).
    intros f0 m1 lo R sa qa ra lo1 hi1 R1 Ag A.
    destruct A as [Htz1 [Hdz1 [Hez1 [RT1 [RD1 [RE1 [St [Sd [Se [Hsa [Hqa [HR [Hoa [Rt [Rd [Re [Hlo [Hra [HRuns
      [F0 [Har1 [Se1 [Sb1 Hhs]]]]]]]]]]]]]]]]]]]]]]].
    assert (Etop : top dz R qa [] = Z.to_N (qa + 4 * (R + Z.of_nat (length dz)))) by (unfold top; f_equal; cbn [length]; lia).
    replace (qa + 4 * (R + Z.of_nat (length dz))) with (Z.of_N (top dz R qa [])) by (rewrite Etop; lia).
    rewrite <- Etop in Har1. replace (qa + 4 * (R + Z.of_nat (length dz))) with (Z.of_N (top dz R qa [])) in Har1
      by (rewrite Etop; lia).
    eapply wpx_mono; [intros Hf; exact Hf | | intros n s' st' Hb; exact Hb |].
    2: { apply (main_ok M P g' m1 H0 tz dz ez tp dp ep lo R sa qa ra lo1 hi1 R1) with (fn := fn); try assumption.
         all: unfold fuel_bound in HF; lia. }
    intros s' st' [out [mlv [-> [Gs [Har' [Sb' [Ro [KI Hf2]]]]]]]].
    destruct (kinv_end tz dz ez out mlv KI) as [So [Io Do]].
    pose proof (WasmMerge.arena_facts _ _ _ Har') as [_ [_ H32']]. unfold top in H32'.
    exists (qa + 4 * (R + Z.of_nat (length dz))), out, mlv.
    split; [reflexivity |].
    split; [rewrite Gs; unfold top; f_equal; f_equal; lia |].
    split; [exact Har' |]. split; [lia |]. split; [lia |].
    split; [intros x Hx; rewrite Sb' by lia; apply Sb1, Hx |].
    split; [exact Ro |]. split; [exact St |]. split; [exact Sd |]. split; [exact Se |].
    split; [exact So |]. split; [exact Io |]. split; [exact Do | exact Hf2].
  Qed.
End Body.

Print Assumptions body_ok.

(** ** The two headers: the edges' pointer and count into locals [b], [b + 1] *)

Lemma hdr_arr_ok : forall M P g m F ep ec rest st Q B,
  nth_error P 4 = Some (V32 ep) -> nth_error P 5 = Some (V32 ec) ->
  wpx False M (exec F M) rest (mk_state (P ++ enc (fupd (fupd (fun _ => 0) kEp ep) kEn ec)) g m) st Q B ->
  wpx False M (exec F M) ([ILocalGet 4; ILocalSet (length P); ILocalGet 5; ILocalSet (length P + 1)] ++ rest)
    (mk_state (P ++ enc (fun _ => 0)) g m) st Q B.
Proof. intros M P g m F ep ec rest st Q B H4 H5 K. cbn [app]. do 4 stp. exact K. Qed.

Lemma hdr_ref_ok : forall M P g m F h ep ec rest st Q B,
  nth_error P 4 = Some (V32 h) -> 0 <= h < 2 ^ 32 -> (Z.to_N h + 8 <= mem_size m)%N ->
  ld (mem_bytes m) (Z.to_N h + 0) 4 = ep -> ld (mem_bytes m) (Z.to_N h + 4) 4 = ec ->
  wpx False M (exec F M) rest (mk_state (P ++ enc (fupd (fupd (fun _ => 0) kEp ep) kEn ec)) g m) st Q B ->
  wpx False M (exec F M)
    ([ILocalGet 4; ILoad I32 None 0; ILocalSet (length P); ILocalGet 4; ILoad I32 None 4; ILocalSet (length P + 1)] ++ rest)
    (mk_state (P ++ enc (fun _ => 0)) g m) st Q B.
Proof. intros M P g m F h ep ec rest st Q B H4 Hh Hs L0 L4 K. cbn [app]. do 6 stp. exact K. Qed.

Lemma locals0 : map default_val clq_locals = enc (fun _ => 0).
Proof. reflexivity. Qed.

(** ** The result, fresh above the arena top *)

Lemma elems_rY_r2 : forall a b m lim l q, (b <= q)%N ->
  elems (rmem m lim (YT [YI; YI])) 16 q l -> elems (rY a b m lim (YT [YI; YI])) 16 q l.
Proof.
  intros a b m lim l. induction l as [|x l IH]; intros q Hq H; [exact I |].
  destruct H as [Hx Hl]. split; [| apply IH; [lia | exact Hl]].
  destruct x as [| | | | xs | | | | | |]; cbn [rmem rY] in Hx |- *; try contradiction.
  destruct xs as [|x1 [|x2 [|x3 xs]]]; cbn [flds] in Hx |- *; try tauto.
  destruct Hx as [H1 [H2 H3]].
  destruct x1; cbn [rmem rY] in H1 |- *; try contradiction. destruct x2; cbn [rmem rY] in H2 |- *; try contradiction.
  split; [split; [exact H1 | apply outs_above; lia] |].
  split; [split; [exact H2 | apply outs_above; lia] | exact H3].
Qed.

(** ** The instances *)

Ltac cl_args Hargs :=
  destruct (rflats4 _ _ _ _ _ _ _ _ Hargs) as [w1 [w2 [w3 [w4 [tv [dv [ev [fv [-> [-> [A1 [A2 [A3 A4]]]]]]]]]]]]];
  destruct (rflat_r2 _ _ _ _ A1) as [tp [tz [-> [Tt [Htp [RT [IT Btz]]]]]]];
  destruct (rflat_r2 _ _ _ _ A2) as [dp [dz [-> [Td [Hdp [RD [ID Bdz]]]]]]];
  destruct (rflat_YI _ _ _ _ A4) as [fn [-> [-> Hfn]]].

Lemma bq_len : forall g' tz dz ez m hp fn s' st', BQ g' tz dz ez m hp fn s' st' -> length st' = 2%nat.
Proof. intros g' tz dz ez m hp fn s' st' [oa [out [D [-> _]]]]. reflexivity. Qed.

(** A normal return of the body meets [call_spec], and [call_specF]. *)
Lemma bq_spec : forall ts tv dv ev g' tz dz ez m hp fn locs st s' st',
  tab_rows tv = Some (map pz tz) -> tab_rows dv = Some (map pz dz) -> tab_rows ev = Some (map pz ez) ->
  Forall rinr tz -> Forall rinr dz -> Forall rinr ez ->
  Z.of_nat (length dz) < 2 ^ 32 -> Z.of_nat (length ez) < 2 ^ 32 ->
  BQ g' tz dz ez m hp fn s' st' ->
  call_spec (ONormal (mk_state locs (s_globals s') (s_mem s')) (st' ++ st)) (mk_state locs (V32 (Z.of_N hp) :: g') m)
    st hp (YA r2) (prim_sem (PClosure ts) [tv; dv; ev; GI fn]) /\
  forall a b, (b <= hp)%N ->
    call_specF (ONormal (mk_state locs (s_globals s') (s_mem s')) (st' ++ st)) st a b (YA r2)
      (prim_sem (PClosure ts) [tv; dv; ev; GI fn]).
Proof.
  intros ts tv dv ev g' tz dz ez m hp fn locs st s' st' Tt Td Te IT ID IE Ld Le
    [oa [out [D [-> [Gs [Har' [Hle [Hoa0 [Sb [Ro [St [Sd [Se [So [Io [Do Hf2]]]]]]]]]]]]]]]].
  pose proof (WasmMerge.arena_facts _ _ _ Har') as [_ [_ H32']].
  assert (Fo : Forall rinr out) by exact (out_rinr tz dz ez out IT ID IE Io).
  assert (Ev : prim_sem (PClosure ts) [tv; dv; ev; GI fn] = Some (GA (map pz out)))
    by (apply (closure_value ts tv dv ev fn tz dz ez out D); assumption || lia).
  rewrite Ev. split.
  - cbn [call_spec s_locals s_globals s_mem].
    exists (GA (map pz out)), (Z.to_N (oa + 16 * Z.of_nat (length out))), [V32 oa; V32 (Z.of_nat (length out))].
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |]. split; [rewrite Gs; reflexivity |].
    split; [exact Har' |]. split; [lia |]. split; [exact Sb |].
    cbn [rflat]. split; [lia |]. split; [lia |].
    apply rows_arr; [lia | exact Ro | exact Fo | lia | lia].
  - intros a b Hb. cbn [call_specF s_globals s_mem]. intros hp2 res v Har2 Est Ev2 Hr.
    rewrite (arena_hp_uniq _ _ _ _ Har2 Har') in *.
    change ([V32 (Z.of_nat (length out)); V32 oa] ++ st) with (rev [V32 oa; V32 (Z.of_nat (length out))] ++ st) in Est.
    apply res_inj in Est. subst res. injection Ev2 as <-.
    cbn [rflat fsY] in Hr |- *. destruct Hr as [Pa [Pc [Hc [Ib E]]]].
    split; [exact Pa |]. split; [exact Pc |]. split; [exact Hc |]. split; [exact Ib |].
    apply elems_rY_r2; [lia | exact E].
Qed.

Theorem closure_inst_arr : forall L ts,
  inst_ok GirWasm.alloc L (PClosure ts) [YA r2; YA r2; YA r2; YI] (YA r2) (f_closure2 false).
Proof.
  intros L ts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  cl_args Hargs.
  destruct (rflat_r2 _ _ _ _ A3) as [ep [ez [-> [Te [Hep [RE [IE Bez]]]]]]].
  destruct s as [locs gs m]. pose proof Har as Har0. destruct Har0 as [g' [Eg [Hsz [H8 [H32 _]]]]].
  cbn [s_globals s_mem s_locals] in *. subst gs.
  cbn [app].
  set (ws := [V32 tp; V32 (Z.of_nat (length tz)); V32 dp; V32 (Z.of_nat (length dz)); V32 ep; V32 (Z.of_nat (length ez));
              V64 (wrap I64 fn)]).
  assert (W : forall F, (fuel_bound tz dz ez <= F)%nat ->
    wpx False M (exec F M) (fn_body (f_closure2 false))
      (mk_state (ws ++ map default_val (fn_locals (f_closure2 false))) (V32 (Z.of_N hp) :: g') m) []
      (BQ g' tz dz ez m hp fn) (fun _ _ _ => False)).
  { intros F HF. change (fn_locals (f_closure2 false)) with clq_locals. rewrite locals0.
    change (fn_body (f_closure2 false)) with
      ([ILocalGet 4; ILocalSet (length ws); ILocalGet 5; ILocalSet (length ws + 1)] ++ clq_body (length ws) 6).
    apply (hdr_arr_ok M ws _ m F ep (Z.of_nat (length ez))); [reflexivity | reflexivity |].
    apply (body_ok M ws g' H0 tz dz ez tp dp ep m hp 6 fn); try reflexivity; try assumption; try lia. }
  assert (Ld : Z.of_nat (length dz) < 2 ^ 32) by lia. assert (Le : Z.of_nat (length ez) < 2 ^ 32) by lia.
  split.
  - apply call_spec_fuel with (N := S (fuel_bound tz dz ez)). intros F HF. destruct F as [|F]; [lia |].
    destruct (call_wpx M F k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 false) _ Hk eq_refl eq_refl
                (bq_len g' tz dz ez m hp fn) (W F ltac:(lia))) as [E | [s' [st' [Hq E]]]];
      fold ws; rewrite E; [exact I |].
    exact (proj1 (bq_spec ts tv dv ev g' tz dz ez m hp fn locs st s' st' Tt Td Te IT ID IE Ld Le Hq)).
  - intros v _. exists (S (fuel_bound tz dz ez)).
    destruct (call_wpx M (fuel_bound tz dz ez) k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 false) _ Hk
                eq_refl eq_refl (bq_len g' tz dz ez m hp fn) (W _ (le_n _))) as [E | [s' [st' [Hq E]]]];
      fold ws; rewrite E; discriminate.
Qed.

Theorem closure_inst_ref : forall L ts,
  inst_ok GirWasm.alloc L (PClosure ts) [YA r2; YA r2; YRef r2; YI] (YA r2) (f_closure2 true).
Proof.
  intros L ts. split; [reflexivity | split; [reflexivity |]].
  intros M k s st hp ws vs Hpre Hk Har Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  cl_args Hargs.
  destruct (rflat_r2_ref _ _ _ _ A3) as [h [ez [-> [Te [Hh [Hh12 [Hep [Hec [RE [IE Bez]]]]]]]]]].
  destruct s as [locs gs m]. pose proof Har as Har0. destruct Har0 as [g' [Eg [Hsz [H8 [H32 _]]]]].
  cbn [s_globals s_mem s_locals] in *. subst gs.
  cbn [app].
  set (ep := ld (mem_bytes m) (Z.to_N h) 4) in *.
  set (ws := [V32 tp; V32 (Z.of_nat (length tz)); V32 dp; V32 (Z.of_nat (length dz)); V32 h; V64 (wrap I64 fn)]).
  assert (W : forall F, (fuel_bound tz dz ez <= F)%nat ->
    wpx False M (exec F M) (fn_body (f_closure2 true))
      (mk_state (ws ++ map default_val (fn_locals (f_closure2 true))) (V32 (Z.of_N hp) :: g') m) []
      (BQ g' tz dz ez m hp fn) (fun _ _ _ => False)).
  { intros F HF. change (fn_locals (f_closure2 true)) with clq_locals. rewrite locals0.
    change (fn_body (f_closure2 true)) with
      ([ILocalGet 4; ILoad I32 None 0; ILocalSet (length ws); ILocalGet 4; ILoad I32 None 4; ILocalSet (length ws + 1)] ++
       clq_body (length ws) 5).
    apply (hdr_ref_ok M ws _ m F h ep (Z.of_nat (length ez))); [reflexivity | lia | lia | rewrite N.add_0_r; reflexivity
      | exact Hec |].
    apply (body_ok M ws g' H0 tz dz ez tp dp ep m hp 5 fn); try reflexivity; try assumption; try lia. }
  assert (Ld : Z.of_nat (length dz) < 2 ^ 32) by lia. assert (Le : Z.of_nat (length ez) < 2 ^ 32) by lia.
  split.
  - apply call_spec_fuel with (N := S (fuel_bound tz dz ez)). intros F HF. destruct F as [|F]; [lia |].
    destruct (call_wpx M F k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 true) _ Hk eq_refl eq_refl
                (bq_len g' tz dz ez m hp fn) (W F ltac:(lia))) as [E | [s' [st' [Hq E]]]];
      fold ws; rewrite E; [exact I |].
    exact (proj1 (bq_spec ts tv dv ev g' tz dz ez m hp fn locs st s' st' Tt Td Te IT ID IE Ld Le Hq)).
  - intros v _. exists (S (fuel_bound tz dz ez)).
    destruct (call_wpx M (fuel_bound tz dz ez) k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 true) _ Hk
                eq_refl eq_refl (bq_len g' tz dz ez m hp fn) (W _ (le_n _))) as [E | [s' [st' [Hq E]]]];
      fold ws; rewrite E; discriminate.
Qed.

Theorem closure_instF_arr : forall L ts,
  inst_okF GirWasm.alloc L (PClosure ts) [YA r2; YA r2; YA r2; YI] (YA r2) (f_closure2 false).
Proof.
  intros L ts M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  cl_args Hargs.
  destruct (rflat_r2 _ _ _ _ A3) as [ep [ez [-> [Te [Hep [RE [IE Bez]]]]]]].
  destruct s as [locs gs m]. pose proof Har as Har0. destruct Har0 as [g' [Eg [Hsz [H8 [H32 _]]]]].
  cbn [s_globals s_mem s_locals] in *. subst gs.
  cbn [app].
  set (ws := [V32 tp; V32 (Z.of_nat (length tz)); V32 dp; V32 (Z.of_nat (length dz)); V32 ep; V32 (Z.of_nat (length ez));
              V64 (wrap I64 fn)]).
  assert (W : forall F, (fuel_bound tz dz ez <= F)%nat ->
    wpx False M (exec F M) (fn_body (f_closure2 false))
      (mk_state (ws ++ map default_val (fn_locals (f_closure2 false))) (V32 (Z.of_N hp) :: g') m) []
      (BQ g' tz dz ez m hp fn) (fun _ _ _ => False)).
  { intros F HF. change (fn_locals (f_closure2 false)) with clq_locals. rewrite locals0.
    change (fn_body (f_closure2 false)) with
      ([ILocalGet 4; ILocalSet (length ws); ILocalGet 5; ILocalSet (length ws + 1)] ++ clq_body (length ws) 6).
    apply (hdr_arr_ok M ws _ m F ep (Z.of_nat (length ez))); [reflexivity | reflexivity |].
    apply (body_ok M ws g' H0 tz dz ez tp dp ep m hp 6 fn); try reflexivity; try assumption; try lia. }
  assert (Ld : Z.of_nat (length dz) < 2 ^ 32) by lia. assert (Le : Z.of_nat (length ez) < 2 ^ 32) by lia.
  apply call_specF_fuel with (N := S (fuel_bound tz dz ez)). intros F HF. destruct F as [|F]; [lia |].
  destruct (call_wpx M F k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 false) _ Hk eq_refl eq_refl
              (bq_len g' tz dz ez m hp fn) (W F ltac:(lia))) as [E | [s' [st' [Hq E]]]];
    fold ws; rewrite E; [exact I |].
  exact (proj2 (bq_spec ts tv dv ev g' tz dz ez m hp fn locs st s' st' Tt Td Te IT ID IE Ld Le Hq) a b Hb).
Qed.

Theorem closure_instF_ref : forall L ts,
  inst_okF GirWasm.alloc L (PClosure ts) [YA r2; YA r2; YRef r2; YI] (YA r2) (f_closure2 true).
Proof.
  intros L ts M k s st hp ws vs a b Hpre Hk Har Hb Hf.
  pose proof (fsYs_rflats _ _ _ _ _ _ _ Hf) as Hargs.
  pose proof (lib_prefix_alloc L M Hpre) as H0.
  cl_args Hargs.
  destruct (rflat_r2_ref _ _ _ _ A3) as [h [ez [-> [Te [Hh [Hh12 [Hep [Hec [RE [IE Bez]]]]]]]]]].
  destruct s as [locs gs m]. pose proof Har as Har0. destruct Har0 as [g' [Eg [Hsz [H8 [H32 _]]]]].
  cbn [s_globals s_mem s_locals] in *. subst gs.
  cbn [app].
  set (ep := ld (mem_bytes m) (Z.to_N h) 4) in *.
  set (ws := [V32 tp; V32 (Z.of_nat (length tz)); V32 dp; V32 (Z.of_nat (length dz)); V32 h; V64 (wrap I64 fn)]).
  assert (W : forall F, (fuel_bound tz dz ez <= F)%nat ->
    wpx False M (exec F M) (fn_body (f_closure2 true))
      (mk_state (ws ++ map default_val (fn_locals (f_closure2 true))) (V32 (Z.of_N hp) :: g') m) []
      (BQ g' tz dz ez m hp fn) (fun _ _ _ => False)).
  { intros F HF. change (fn_locals (f_closure2 true)) with clq_locals. rewrite locals0.
    change (fn_body (f_closure2 true)) with
      ([ILocalGet 4; ILoad I32 None 0; ILocalSet (length ws); ILocalGet 4; ILoad I32 None 4; ILocalSet (length ws + 1)] ++
       clq_body (length ws) 5).
    apply (hdr_ref_ok M ws _ m F h ep (Z.of_nat (length ez))); [reflexivity | lia | lia | rewrite N.add_0_r; reflexivity
      | exact Hec |].
    apply (body_ok M ws g' H0 tz dz ez tp dp ep m hp 5 fn); try reflexivity; try assumption; try lia. }
  assert (Ld : Z.of_nat (length dz) < 2 ^ 32) by lia. assert (Le : Z.of_nat (length ez) < 2 ^ 32) by lia.
  apply call_specF_fuel with (N := S (fuel_bound tz dz ez)). intros F HF. destruct F as [|F]; [lia |].
  destruct (call_wpx M F k (mk_state locs (V32 (Z.of_N hp) :: g') m) ws st (f_closure2 true) _ Hk eq_refl eq_refl
              (bq_len g' tz dz ez m hp fn) (W F ltac:(lia))) as [E | [s' [st' [Hq E]]]];
    fold ws; rewrite E; [exact I |].
  exact (proj2 (bq_spec ts tv dv ev g' tz dz ez m hp fn locs st s' st' Tt Td Te IT ID IE Ld Le Hq) a b Hb).
Qed.

Theorem closure_inst : forall L ts eref,
  inst_ok GirWasm.alloc L (PClosure ts) [YA r2; YA r2; ety eref; YI] (YA r2) (f_closure2 eref).
Proof. intros L ts [|]; [apply closure_inst_ref | apply closure_inst_arr]. Qed.

Theorem closure_instF : forall L ts eref,
  inst_okF GirWasm.alloc L (PClosure ts) [YA r2; YA r2; ety eref; YI] (YA r2) (f_closure2 eref).
Proof. intros L ts [|]; [apply closure_instF_ref | apply closure_instF_arr]. Qed.

Print Assumptions closure_inst.
Print Assumptions closure_instF.
