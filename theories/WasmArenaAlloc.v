(** * GirWasm's allocator satisfies WasmArena's [alloc_ok]

    This discharges the allocator hypothesis of the arena primitives
    ([WasmArena.concat_call], [WasmShow.show_call]) for modules whose
    function 0 is [GirWasm.alloc], as every module the compiler emits is. *)

From Stdlib Require Import ZArith NArith List Lia.
From OC Require Import WasmSub WasmPrims WasmArena.
From OC Require WasmShow.
From OC Require GirWasm GirWasmAlloc.
Import ListNotations.

Local Open Scope Z_scope.

Theorem alloc_ok_0 : forall M, nth_error (wm_funcs M) 0 = Some GirWasm.alloc -> alloc_ok M 0.
Proof.
  intros M Hf F s st n hp g' Hg Har Hhp Hn.
  pose proof (GirWasmAlloc.alloc_spec M (S F) s n st (Z.to_N hp) Hf Har Hn) as H.
  pose proof (GirWasmAlloc.alloc_fuel M (S F) s n st Hf ltac:(discriminate)) as Hfu.
  unfold alloc_res.
  destruct (step M (exec (S F) M) (ICall 0) s (V32 n :: st)) as [s' st' | | | |] eqn:E;
    try contradiction; try (left; reflexivity).
  destruct H as [Est [Hloc [Har' [Htl [Hsame Hsz]]]]].
  destruct Har' as [g'' [Eg' [Hle [H8 [H32 Hpg]]]]].
  right. exists hp, (Z.of_N (Z.to_N hp + Z.to_N n)), (s_mem s').
  destruct s' as [l' gs' m']. cbn [s_locals s_globals s_mem] in *. subst.
  rewrite Hg in Htl. cbn in Htl. subst g''.
  rewrite Z2N.id by lia.
  repeat split; try lia.
  intros a Ha. apply Hsame. destruct Har as [? [_ [Hle0 _]]]. lia.
Qed.

(** The arena primitives in a module whose function 0 is GirWasm's
    allocator: no hypothesis left. *)
Definition concat_call_alloc M kc (Hf : nth_error (wm_funcs M) 0 = Some GirWasm.alloc)
  (Hkc : nth_error (wm_funcs M) kc = Some (f_concat 0)) := concat_call M 0 kc (alloc_ok_0 M Hf) Hkc.

Definition show_call_alloc M ks (Hf : nth_error (wm_funcs M) 0 = Some GirWasm.alloc)
  (Hks : nth_error (wm_funcs M) ks = Some (WasmShow.f_show 0)) := WasmShow.show_call M 0 ks (alloc_ok_0 M Hf) Hks.
