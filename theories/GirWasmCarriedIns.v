(** * The named insertion obligation (a predicate, not a proved instance)

    This contract is deliberately separate from [inst_ok]. See the closed
    theorem [GirWasmCarriedLib.call_spec_ref_length]: the old contract
    forbids changing the table's count. Proving this predicate for ins_fn
    still requires an effect-aware compiler simulation and ownership of
    the writable table; no such simulation is assumed here. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Sorted.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Gir WasmSub GirWasm GirWasmProof GirWasmFoot
  GirWasmFootUnion GirWasmCarried.
Import ListNotations.
Local Open Scope N_scope.

Definition ins_write (m : N -> byte) (j : nat) (tys : list ty) (x : N) : Prop :=
  (tab_hdr j <= x < tab_hdr j + 16) \/
  (ldN m (tab_hdr j) <= x < ldN m (tab_hdr j) +
    msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4)).

Definition same_below_except (hp : N) (W : N -> Prop) (m m' : N -> byte) : Prop :=
  forall x, x < hp -> ~ W x -> m' x = m x.

(** Row fields themselves are writable; their string payloads must not
    alias any writable table byte. This excludes payloads pointing into
    the header, another old row's pointer, or unused reserved capacity. *)
Definition ins_payloads_out (m : N -> byte) (j : nat) (tys : list ty) (n : nat) : Prop :=
  forall i o x, (i < n)%nat -> In o (str_offs tys) ->
    let a := ldN m (tab_hdr j) + msize (tab_ty tys) * N.of_nat i + o in
    ldN m a <= x < ldN m a + Z.to_N (ld m (a + 4) 4) ->
    ~ ins_write m j tys x.

Definition pins_pre (m : N -> byte) (hp : N) (j : nat) (tys : list ty)
    (tl : gty) (ws : list val) (old ins : list gv) : Prop :=
  forallb flat_col tys = true /\ 0 < msize (tab_ty tys) /\
  (tl = YL (tab_ty tys) \/ tl = YV (tab_ty tys)) /\
  ctab m hp j tys old /\ tab_hdr j + 16 <= hp /\
  (tab_hdr j + 16 <= ldN m (tab_hdr j) \/
    ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4) <= tab_hdr j) /\
  fsY2 (tab_hdr j) (tab_hdr j + 16) (ldN m (tab_hdr j))
    (ldN m (tab_hdr j) + msize (tab_ty tys) * Z.to_N (ld m (tab_hdr j + 8) 4))
    m hp tl ws (GL ins) /\
  ins_payloads_out m j tys (List.length old) /\
  StronglySorted (fun a b => row_cmp a b = Lt) old /\
  StronglySorted (fun a b => row_cmp a b = Lt) ins /\
  prim_sem (PInsRows tys) [GRef j old; GL ins] = Some (GRef j (gmerge row_cmp old ins)) /\
  Z.to_N (ld m (tab_hdr j + 12) 4) <= N.of_nat (List.length old) /\
  2 * N.of_nat (List.length old + List.length ins) < 2 ^ 32 /\
  2 * N.of_nat (List.length old + List.length ins) * msize (tab_ty tys) < 2 ^ 32 /\
  4 * N.of_nat (List.length ins) < 2 ^ 32.

Definition pins_post (s : state) (hp : N) (j : nat) (tys : list ty)
    (old ins : list gv) (s' : state) : Prop :=
  let m := mem_bytes (s_mem s) in
  let m' := mem_bytes (s_mem s') in
  let p := ldN m (tab_hdr j) in
  let cap := Z.to_N (ld m (tab_hdr j + 8) 4) in
  let sz := msize (tab_ty tys) in
  exists hp', arena (s_globals s') (s_mem s') hp' /\ hp <= hp' /\
    s_locals s' = s_locals s /\ tl (s_globals s') = tl (s_globals s) /\
    same_below_except hp (ins_write m j tys) m m' /\
    ctab m' hp' j tys (gmerge row_cmp old ins) /\
    StronglySorted (fun a b => row_cmp a b = Lt) (gmerge row_cmp old ins) /\
    (if N.of_nat (List.length old + List.length ins) <=? cap then
       ldN m' (tab_hdr j) = p /\ Z.to_N (ld m' (tab_hdr j + 8) 4) = cap /\
       Z.to_N (ld m' (tab_hdr j + 12) 4) <= Z.to_N (ld m (tab_hdr j + 12) 4) /\
       (forall x, p <= x < p + sz * Z.to_N (ld m' (tab_hdr j + 12) 4) -> m' x = m x)
     else hp <= ldN m' (tab_hdr j) /\
       ld m' (tab_hdr j + 12) 4 = ld m (tab_hdr j + 12) 4 /\
       (forall x, p <= x < p + sz * cap -> m' x = m x)).

(** The primitive piece should prove this for the chosen library's
    PInsRows instances. Every normal call returns the same table handle.
    Traps/fuel exhaustion impose no postcondition; the server must reload
    before reusing state after either. *)
Definition pinsrows_frame (L : prim_lib) : Prop :=
  forall tys tl f M k F s st hp j ws old ins s' st',
    pl_inst L (PInsRows tys) [YRef (tab_ty tys); tl] = Some (YRef (tab_ty tys), f) ->
    lib_prefix alloc L M -> nth_error (wm_funcs M) k = Some f ->
    arena (s_globals s) (s_mem s) hp -> pins_pre (mem_bytes (s_mem s)) hp j tys tl ws old ins ->
    step M (exec F M) (ICall k) s (rev (V32 (Z.of_N (tab_hdr j)) :: ws) ++ st) = ONormal s' st' ->
    st' = V32 (Z.of_N (tab_hdr j)) :: st /\ pins_post s hp j tys old ins s'.

(** The ordinary frame is a special case; no axiom is introduced. *)
Lemma same_below_except_empty : forall hp m m',
  same_below_except hp (fun _ => False) m m' <-> same_below hp m m'.
Proof. intros. unfold same_below_except, same_below. split; intros H x Hx; auto. Qed.

Print Assumptions same_below_except_empty.
