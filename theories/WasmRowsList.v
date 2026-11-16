(** * WasmRowsList: row comparison with list columns, inline

    [WasmRows.cmpb] compares records of flat columns. The rows of a view
    with a [collect] column are like [(int, list<int>)]: a list column is
    a pointer to cells ([GirWasm.cells]: next pointer at offset 0, the
    element at [payload]). [cmpbL] compares such rows as [Gir.row_cmp]
    does ([vals_cmp] on the decoded rows; a list decodes to [VNil] /
    [VCons], which [value_cmp] orders lexicographically, the empty list
    first, each element by [value_cmp]).

    A list column's code ([lcol]) saves the two row addresses (locals
    [ka], [kb]) on the operand stack, walks both lists with [ka] and [kb]
    as cursors ([lbody], one cell per iteration), leaves the comparison
    as an i64 from a block, restores [ka] and [kb] from the stack and
    keeps the result in [kt]: like every column's code it changes only
    the scratch local [kt], so [cmpbL] meets the sort and merge kernels'
    comparison hypothesis ([WasmSortV]'s [Hcmp]) as [cmpb] does.

    Elements are scalars without strings ([YI], [YB], [YU]) or pairs of
    them ([lelem]): each element pair is compared by [WasmRows.ccols]
    from the cell's payload, code without calls or loops, so at any fuel
    ([eblk_spec], through [noloop_step]). Strings inside list elements
    are not covered: the kernels give the comparison block fuel above
    the memory limit only ([N.to_nat lim + 1 < F]), and element [i]'s
    string comparison runs [i] loop iterations deep, which that bound
    does not cover (cells and string bytes may overlap in memory as far
    as [rmem] says). The cursor loop itself needs at most the list's
    length in fuel, below the limit ([cells_len_le]).

    This file depends on Stdlib, the language's theories, [WasmSub],
    [GirWasm] and the flat comparison ([WasmRows], [WasmPairs]). *)

From Stdlib Require Import ZArith NArith List Bool String Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Rules Expr Gir GirFacts WasmSub WasmPrims GirWasm WasmBridge WasmRows WasmMerge
  WasmPairs.
From OC Require GirWasmProof GirWasmFoldL GirProof.
Import ListNotations.

Local Open Scope Z_scope.

(** ** The column types *)

(** Scalars compared without a call. *)
Definition scal (t : gty) : bool := match t with YI | YB | YU => true | _ => false end.

(** List elements: a scalar, or a pair of scalars (an ol pair). *)
Definition lelem (te : gty) : bool :=
  match te with YT [a; b] => scal a && scal b | _ => scal te end.

(** Columns [cmpbL] compares: flat ones and lists of [lelem] elements. *)
Definition cmp_col (t : gty) : bool :=
  match t with YL te => lelem te | _ => flat_col t end.

(** The instances' gate: the same row type twice, columns [cmp_col]. *)
Definition cmp_row (a b : list gty) : bool := gty_eqb (YT a) (YT b) && forallb cmp_col a.

Lemma cmp_row_eq : forall a b, cmp_row a b = true -> b = a /\ forallb cmp_col a = true.
Proof.
  intros a b H. unfold cmp_row in H. apply andb_true_iff in H as [E F].
  apply GirWasmProof.gty_eqb_eq in E. injection E as <-. auto.
Qed.

Lemma flat_cmp_col : forall t, flat_col t = true -> cmp_col t = true.
Proof. intros t H. destruct t; try discriminate; reflexivity. Qed.

Lemma scal_flat : forall t, scal t = true -> flat_col t = true.
Proof. intros t H. destruct t; try discriminate; reflexivity. Qed.

Lemma lelem_flat_val : forall te, lelem te = true -> flat_val te = true.
Proof.
  intros te H. destruct te as [| | | | | ts | | | | | |]; try discriminate H; try reflexivity.
  destruct ts as [|a [|b [|]]]; try discriminate H. cbn [lelem] in H. cbn [flat_val].
  apply andb_true_iff in H as [Ha Hb]. rewrite (scal_flat a Ha), (scal_flat b Hb). reflexivity.
Qed.

Lemma lelem_vcols : forall te, lelem te = true -> forallb scal (vcols te) = true.
Proof.
  intros te H. destruct te as [| | | | | ts | | | | | |]; try discriminate H; try reflexivity.
  destruct ts as [|a [|b [|]]]; try discriminate H. cbn [lelem] in H. cbn [vcols forallb].
  rewrite andb_true_r. exact H.
Qed.

(** ** The code *)

(** One cell pair per iteration, the cursors in [ka] and [kb]: the first
    list ended (0 if both ended, else -1), the second ended (1), the
    elements differ (their comparison), else the next cells. Inside the
    loop inside the column's result block: [IBr 2] from an [IIf] leaves
    that block. *)
Definition eblk (kstr ka kb kt : nat) (te : gty) : instr :=
  IBlock (Some I64) (ccols kstr ka kb kt (vcols te) payload ++ [IConst I64 0]).

Definition lbody (kstr ka kb kt : nat) (te : gty) : list instr :=
  [ILocalGet ka; IEqz I32;
   IIf None [ILocalGet kb; IEqz I32; IIf None [IConst I64 0; IBr 3] []; IConst I64 (-1); IBr 2] [];
   ILocalGet kb; IEqz I32;
   IIf None [IConst I64 1; IBr 2] [];
   eblk kstr ka kb kt te;
   IWrap; ILocalTee kt;
   IIf None [ILocalGet kt; IExtendS; IBr 2] [];
   ILocalGet ka; ILoad I32 None 0; ILocalSet ka;
   ILocalGet kb; ILoad I32 None 0; ILocalSet kb;
   IBr 0].

(** A list column at offset [o]: the row addresses saved on the stack,
    the lists' heads into [ka], [kb], the loop, the addresses restored;
    a nonzero comparison leaves [cmpbL]'s block ([IBr 1] from the [IIf],
    as [ccol] does). *)
Definition lblk (kstr ka kb kt : nat) (te : gty) (o : N) : instr :=
  IBlock (Some I64)
    [ILocalGet ka; ILoad I32 None o; ILocalSet ka;
     ILocalGet kb; ILoad I32 None o; ILocalSet kb;
     ILoop None (lbody kstr ka kb kt te); IUnreachable].

Definition lcol (kstr ka kb kt : nat) (te : gty) (o : N) : list instr :=
  [ILocalGet ka; ILocalGet kb; lblk kstr ka kb kt te o;
   IWrap; ILocalSet kt; ILocalSet kb; ILocalSet ka;
   ILocalGet kt; IIf None [ILocalGet kt; IExtendS; IBr 1] []].

Definition ccolL (kstr ka kb kt : nat) (t : gty) (o : N) : list instr :=
  match t with YL te => lcol kstr ka kb kt te o | _ => ccol kstr ka kb kt t o end.

Fixpoint ccolsL (kstr ka kb kt : nat) (ts : list gty) (off : N) : list instr :=
  match ts with
  | [] => []
  | t :: ts' => ccolL kstr ka kb kt t (up (galign t) off) ++ ccolsL kstr ka kb kt ts' (up (galign t) off + msize t)
  end.

(** The comparison block: pushes [vals_cmp] of the two records as an i64. *)
Definition cmpbL (kstr ka kb kt : nat) (ts : list gty) : instr :=
  IBlock (Some I64) (ccolsL kstr ka kb kt ts 0 ++ [IConst I64 0]).

Lemma ccolsL_flat : forall kstr ka kb kt ts off, forallb flat_col ts = true ->
  ccolsL kstr ka kb kt ts off = ccols kstr ka kb kt ts off.
Proof.
  intros kstr ka kb kt ts. induction ts as [|t ts IH]; intros off H; [reflexivity |].
  cbn [forallb] in H. apply andb_true_iff in H as [Ht H]. cbn [ccolsL ccols]. rewrite IH by exact H.
  destruct t; try discriminate Ht; reflexivity.
Qed.

(** ** Code without loops or calls runs the same at any fuel *)

Fixpoint noloop (i : instr) : bool :=
  match i with
  | IBlock _ b => forallb noloop b
  | IIf _ a b => forallb noloop a && forallb noloop b
  | ILoop _ _ | ICall _ => false
  | _ => true
  end.

Lemma seq_ext : forall (e1 e2 : instr -> state -> list val -> outcome) is,
  Forall (fun i => forall s st, e1 i s st = e2 i s st) is -> forall s st, seq e1 is s st = seq e2 is s st.
Proof.
  intros e1 e2 is H. induction H as [|i r Hi Hr IH]; intros s st; [reflexivity |].
  cbn [seq]. rewrite Hi. destruct (e2 i s st); try reflexivity. apply IH.
Qed.

Lemma noloop_forall : forall M r1 r2 body,
  Forall (fun i => noloop i = true -> forall s st, step M r1 i s st = step M r2 i s st) body ->
  forallb noloop body = true -> Forall (fun i => forall s st, step M r1 i s st = step M r2 i s st) body.
Proof.
  intros M r1 r2 body H Hb. apply Forall_forall. intros i Hi.
  apply (proj1 (Forall_forall _ _) H i Hi). exact (proj1 (forallb_forall _ _) Hb i Hi).
Qed.

Lemma noloop_step : forall M r1 r2 i, noloop i = true -> forall s st, step M r1 i s st = step M r2 i s st.
Proof.
  intros M r1 r2 i.
  induction i as [bt body IH | bt body IH | bt a b IHa IHb | i N1 N2 N3] using instr_ind'; intros Hn s st;
    cbn [noloop] in Hn.
  - cbn [step]. rewrite (seq_ext _ _ body (noloop_forall M r1 r2 body IH Hn) s []). reflexivity.
  - discriminate.
  - apply andb_true_iff in Hn as [Ha Hb]. cbn [step]. destruct st as [|[c|c] st']; try reflexivity.
    rewrite (seq_ext _ _ a (noloop_forall M r1 r2 a IHa Ha) s []).
    rewrite (seq_ext _ _ b (noloop_forall M r1 r2 b IHb Hb) s []). reflexivity.
  - destruct i; try reflexivity; try discriminate Hn;
      exfalso; first [eapply N1; reflexivity | eapply N2; reflexivity | eapply N3; reflexivity].
Qed.

Lemma ccols_noloop : forall kstr ka kb kt ts off, forallb scal ts = true ->
  forallb noloop (ccols kstr ka kb kt ts off) = true.
Proof.
  intros kstr ka kb kt ts. induction ts as [|t ts IH]; intros off H; [reflexivity |].
  cbn [forallb] in H. apply andb_true_iff in H as [Ht H]. cbn [ccols]. rewrite forallb_app, IH by exact H.
  destruct t; try discriminate Ht; reflexivity.
Qed.

Lemma eblk_noloop : forall kstr ka kb kt te, lelem te = true -> noloop (eblk kstr ka kb kt te) = true.
Proof.
  intros kstr ka kb kt te H. cbn [eblk noloop]. rewrite forallb_app, ccols_noloop by exact (lelem_vcols te H).
  reflexivity.
Qed.

(** ** A list's cells are at most [lim] (distinct nonzero addresses below it) *)

Lemma nodup_map_seq : forall (f : nat -> nat) n s,
  (forall i k, (s <= i < s + n)%nat -> (s <= k < s + n)%nat -> f i = f k -> i = k) -> NoDup (map f (List.seq s n)).
Proof.
  induction n as [|n IH]; intros s H; cbn [List.seq map]; constructor.
  - intros Hin. apply in_map_iff in Hin as [i [Ei Hi]]. apply in_seq in Hi.
    assert (i = s) by (apply H; lia). lia.
  - apply IH. intros i k Hi Hk E. apply H; lia.
Qed.

Lemma cptr_add : forall m p i k, GirWasmFoldL.cptr m p (i + k) = GirWasmFoldL.cptr m (GirWasmFoldL.cptr m p i) k.
Proof. intros m p i. revert p. induction i as [|i IH]; intros p k; [reflexivity |]. cbn [GirWasmFoldL.cptr Nat.add]. apply IH. Qed.

Lemma cells_len_le : forall R m lim p l, cells R m lim p l -> (List.length l <= N.to_nat lim)%nat.
Proof.
  intros R m lim p l Hc. set (n := List.length l).
  assert (Nz : forall i, (i < n)%nat -> GirWasmFoldL.cptr m p i <> 0%N /\ (GirWasmFoldL.cptr m p i + 8 <= lim)%N).
  { intros i Hi. destruct (nth_error l i) as [x|] eqn:Ex; [| apply nth_error_None in Ex; unfold n in Hi; lia].
    destruct (GirWasmFoldL.cells_at R m lim l p i x Hc Ex) as [H0 [Hb _]]. unfold inb, payload in Hb. auto. }
  assert (Zn : GirWasmFoldL.cptr m p n = 0%N).
  { pose proof (GirWasmFoldL.cells_skip R m lim l p n Hc ltac:(unfold n; lia)) as Hs. unfold n in Hs.
    rewrite skipn_all in Hs. exact Hs. }
  assert (Inj : forall i k, (i < n)%nat -> (k < n)%nat -> GirWasmFoldL.cptr m p i = GirWasmFoldL.cptr m p k -> i = k).
  { intros i k Hi Hk E. destruct (Nat.lt_trichotomy i k) as [Lt | [Eq | Gt]]; [exfalso | exact Eq | exfalso].
    - assert (E2 : GirWasmFoldL.cptr m p (i + (n - k)) = GirWasmFoldL.cptr m p (k + (n - k)))
        by (rewrite !cptr_add, E; reflexivity).
      replace (k + (n - k))%nat with n in E2 by lia. rewrite Zn in E2.
      apply (proj1 (Nz (i + (n - k))%nat ltac:(lia))). exact E2.
    - assert (E2 : GirWasmFoldL.cptr m p (k + (n - i)) = GirWasmFoldL.cptr m p (i + (n - i)))
        by (rewrite !cptr_add, E; reflexivity).
      replace (i + (n - i))%nat with n in E2 by lia. rewrite Zn in E2.
      apply (proj1 (Nz (k + (n - i))%nat ltac:(lia))). exact E2. }
  set (xs := map (fun i => N.to_nat (GirWasmFoldL.cptr m p i)) (List.seq 0 n)).
  assert (Nd : NoDup xs).
  { apply nodup_map_seq. intros i k Hi Hk E. cbv beta in E. apply Inj; [lia | lia |]. lia. }
  assert (Inc : incl xs (List.seq 0 (N.to_nat lim))).
  { intros y Hy. unfold xs in Hy. apply in_map_iff in Hy as [i [<- Hi]]. apply in_seq in Hi.
    apply in_seq. destruct (Nz i ltac:(lia)). lia. }
  pose proof (NoDup_incl_length Nd Inc) as Ln. unfold xs in Ln. rewrite length_map, !length_seq in Ln. lia.
Qed.

(** ** Decoding *)

Lemma dec_GL_nil : dec (GL []) = Some VNil.
Proof. reflexivity. Qed.

Lemma dec_GL_cons : forall x r, dec (GL (x :: r)) =
  match dec x, dec (GL r) with Some a, Some b => Some (VCons a b) | _, _ => None end.
Proof. reflexivity. Qed.

Lemma cells_dec : forall m lim te, lelem te = true -> forall l p, cells (rmem m lim te) m lim p l ->
  exists u, dec (GL l) = Some u.
Proof.
  intros m lim te Hte. induction l as [|x l IH]; intros p H; [exists VNil; reflexivity |].
  destruct H as [_ [_ [Hx Hr]]]. destruct (val_dec _ _ te _ x (lelem_flat_val te Hte) Hx) as [a Da].
  destruct (IH _ Hr) as [b Db]. exists (VCons a b). rewrite dec_GL_cons, Da, Db. reflexivity.
Qed.

Lemma colL_dec : forall m lim t a x, cmp_col t = true -> rmem m lim t a x -> exists u, dec x = Some u.
Proof.
  intros m lim t a x Ht H. destruct t; try (exact (rmem_dec _ _ _ _ _ Ht H)).
  destruct x; cbn [rmem] in H; try contradiction. destruct H as [_ Hc].
  exact (cells_dec m lim t Ht l _ Hc).
Qed.

Lemma fldsL_decs : forall m lim ts b off x, forallb cmp_col ts = true -> flds (rmem m lim) ts b off x ->
  exists u, decs x = Some u.
Proof.
  intros m lim ts. induction ts as [|t ts IH]; intros b off x Hts H; destruct x as [|x0 x]; try contradiction.
  - exists []. reflexivity.
  - cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts]. destruct H as [H0 H].
    destruct (colL_dec _ _ _ _ _ Ht H0) as [u0 D0]. destruct (IH _ _ _ Hts H) as [u D].
    exists (u0 :: u). unfold decs in *. cbn [map all_some]. rewrite D0, D. reflexivity.
Qed.

(** ** Locals *)

Lemma upd_comm : forall l n k v w, n <> k -> upd (upd l n v) k w = upd (upd l k w) n v.
Proof.
  induction l as [|x l IH]; intros [|n] [|k] v w H; cbn [upd]; try reflexivity; try lia.
  rewrite IH by lia. reflexivity.
Qed.

Lemma up_galign8 : forall t, up (galign t) payload = payload.
Proof. intros t. destruct t; reflexivity. Qed.

(** ** One element pair, at any fuel *)

Section Elem.
  Variables (M : wmodule) (kstr ka kb kt : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hat : ka <> kt.
  Hypothesis Hbt : kb <> kt.

  Lemma eblk_spec : forall F1 c1 c2 m gs lim L x y st te,
    0 <= c1 < 2 ^ 32 -> 0 <= c2 < 2 ^ 32 -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    lok ka kb kt c1 c2 L -> lelem te = true ->
    rmem (mem_bytes m) lim te (Z.to_N c1 + payload) x -> rmem (mem_bytes m) lim te (Z.to_N c2 + payload) y ->
    exists u w z, dec x = Some u /\ dec y = Some w /\
      step M (exec F1 M) (eblk kstr ka kb kt te) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (value_cmp u w))) :: st).
  Proof.
    intros F1 c1 c2 m gs lim L x y st te P1 P2 Hl H32 HL Hte Hx Hy.
    pose proof (lelem_flat_val te Hte) as Hv.
    rewrite <- (up_galign8 te) in Hx, Hy.
    destruct (val_flds _ _ te (Z.to_N c1) payload x Hv eq_refl Hx) as [xs [u0 [a0 [Fx [Du0 [Ea0 Vx]]]]]].
    destruct (val_flds _ _ te (Z.to_N c2) payload y Hv eq_refl Hy) as [ys [w0 [b0 [Fy [Dw0 [Eb0 Vy]]]]]].
    destruct (ccols_spec M kstr ka kb kt (S (N.to_nat lim)) Hstr Hat Hbt c1 c2 m gs lim P1 P2 Hl H32 ltac:(lia)
                (vcols te) payload L xs ys HL (vcols_flat te Hv) Fx Fy) as [u [w [Du [Dw C]]]].
    rewrite Du0 in Du. injection Du as <-. rewrite Dw0 in Dw. injection Dw as <-.
    exists a0, b0.
    assert (E : exists z, step M (exec (S (S (N.to_nat lim))) M) (eblk kstr ka kb kt te) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (vals_cmp u0 w0))) :: st)).
    { unfold eblk. rewrite step_block0, seq_app.
      destruct (vals_cmp u0 w0); cbn [cout] in C; destruct C as [z E]; rewrite E; exists z; reflexivity. }
    destruct E as [z E]. exists z. split; [exact Ea0 | split; [exact Eb0 |]].
    rewrite <- (vform_cmp te u0 a0 w0 b0 Vx Vy).
    rewrite (noloop_step M (exec F1 M) (exec (S (S (N.to_nat lim))) M) _ (eblk_noloop kstr ka kb kt te Hte)).
    exact E.
  Qed.
End Elem.

(** ** The cursor loop *)

Lemma cmp_int_wrap : forall c, wrap I32 (wrap I64 (cmp_int c)) =? 0 = match c with Eq => true | _ => false end.
Proof. intros []; reflexivity. Qed.

Lemma cmp_int_ext : forall c, c <> Eq ->
  wrap I64 (signed I32 (wrap I32 (wrap I32 (wrap I64 (cmp_int c))))) = wrap I64 (cmp_int c).
Proof. intros [] _; reflexivity. Qed.

Lemma ldN_range : forall m a, 0 <= GirWasm.ld m a 4 < 2 ^ 32.
Proof.
  intros m a. unfold GirWasm.ld. pose proof (le_Z_bound (read_bytes m a 4)) as B.
  rewrite read_bytes_length in B. change (8 * Z.of_nat 4) with 32 in B. lia.
Qed.

Section CmpL.
  Variables (M : wmodule) (kstr ka kb kt : nat) (F : nat).
  Hypothesis Hstr : nth_error (wm_funcs M) kstr = Some f_strcmp.
  Hypothesis Hat : ka <> kt.
  Hypothesis Hbt : kb <> kt.
  Hypothesis Hab : ka <> kb.
  Variables (pa pb : Z) (m : mem) (gs : list val) (lim : N).
  Hypothesis Hpa : 0 <= pa < 2 ^ 32.
  Hypothesis Hpb : 0 <= pb < 2 ^ 32.
  Hypothesis Hlim : (lim <= mem_size m)%N.
  Hypothesis H32 : (lim < 2 ^ 32)%N.
  Hypothesis HF : (N.to_nat lim < F)%nat.

  Let mb := mem_bytes m.

  (** What a column's code gives from locals [L] ([WasmRows.cout]). *)
  Definition coutL (L : list val) (c : comparison) (o : outcome) : Prop :=
    match c with
    | Eq => exists x, o = ONormal (mk_state (upd L kt (V32 x)) gs m) []
    | _ => exists x, o = OBranch 0 (mk_state (upd L kt (V32 x)) gs m) [V64 (wrap I64 (cmp_int c))]
    end.

  Lemma lokU : forall L z, lok ka kb kt pa pb L -> lok ka kb kt pa pb (upd L kt (V32 z)).
  Proof.
    intros L z [A [B [x0 C]]]. split; [| split].
    - rewrite nth_upd_ne by exact Hat. exact A.
    - rewrite nth_upd_ne by exact Hbt. exact B.
    - exists z. eapply nth_upd_eq. exact C.
  Qed.

  Section Loop.
    Variables (te : gty) (L0 : list val) (x0 : Z).
    Hypothesis Hte : lelem te = true.
    Hypothesis La : nth_error L0 ka = Some (V32 pa).
    Hypothesis Lb : nth_error L0 kb = Some (V32 pb).
    Hypothesis Lt : nth_error L0 kt = Some (V32 x0).

    (** The locals inside a list column: the cursors and the scratch. *)
    Definition lst (a b z : Z) : list val := upd (upd (upd L0 ka (V32 a)) kb (V32 b)) kt (V32 z).

    Lemma lst_a : forall a b z, nth_error (lst a b z) ka = Some (V32 a).
    Proof.
      intros. unfold lst. rewrite nth_upd_ne by exact Hat. rewrite nth_upd_ne by exact Hab.
      exact (nth_upd_eq _ _ _ _ La).
    Qed.

    Lemma lst_b : forall a b z, nth_error (lst a b z) kb = Some (V32 b).
    Proof.
      intros. unfold lst. rewrite nth_upd_ne by exact Hbt.
      apply (nth_upd_eq _ _ _ (V32 pb)). rewrite nth_upd_ne by lia. exact Lb.
    Qed.

    Lemma lst_t : forall a b z, nth_error (lst a b z) kt = Some (V32 z).
    Proof.
      intros. unfold lst. apply (nth_upd_eq _ _ _ (V32 x0)).
      rewrite nth_upd_ne by lia. rewrite nth_upd_ne by lia. exact Lt.
    Qed.

    Lemma lst_set_a : forall a b z a', upd (lst a b z) ka (V32 a') = lst a' b z.
    Proof.
      intros. unfold lst. rewrite (upd_comm _ kt ka) by lia. rewrite (upd_comm _ kb ka) by lia.
      rewrite upd_upd. reflexivity.
    Qed.

    Lemma lst_set_b : forall a b z b', upd (lst a b z) kb (V32 b') = lst a b' z.
    Proof. intros. unfold lst. rewrite (upd_comm _ kt kb) by lia. rewrite upd_upd. reflexivity. Qed.

    Lemma lst_set_t : forall a b z z', upd (lst a b z) kt (V32 z') = lst a b z'.
    Proof. intros. unfold lst. rewrite upd_upd. reflexivity. Qed.

    Lemma lst_seta : forall a b z a', set_val (lst a b z) ka (V32 a') = Some (lst a' b z).
    Proof. intros. rewrite (set_val_upd _ _ (V32 a') (V32 a) (lst_a a b z) eq_refl), lst_set_a. reflexivity. Qed.

    Lemma lst_setb : forall a b z b', set_val (lst a b z) kb (V32 b') = Some (lst a b' z).
    Proof. intros. rewrite (set_val_upd _ _ (V32 b') (V32 b) (lst_b a b z) eq_refl), lst_set_b. reflexivity. Qed.

    Lemma lst_sett : forall a b z z', set_val (lst a b z) kt (V32 z') = Some (lst a b z').
    Proof. intros. rewrite (set_val_upd _ _ (V32 z') (V32 z) (lst_t a b z) eq_refl), lst_set_t. reflexivity. Qed.

    Lemma lst_init : forall a b, upd (upd L0 ka (V32 a)) kb (V32 b) = lst a b x0.
    Proof.
      intros. unfold lst. symmetry. apply (upd_same _ kt (V32 x0)).
      rewrite nth_upd_ne by lia. rewrite nth_upd_ne by lia. exact Lt.
    Qed.

    Lemma lst_home : forall z, lst pa pb z = upd L0 kt (V32 z).
    Proof.
      intros. unfold lst.
      rewrite (upd_same L0 ka (V32 pa)) by exact La.
      rewrite (upd_same L0 kb (V32 pb)) by exact Lb. reflexivity.
    Qed.

    Lemma lst_lok : forall a b z, lok ka kb kt a b (lst a b z).
    Proof. intros. split; [apply lst_a | split; [apply lst_b | exists z; apply lst_t]]. Qed.

    Ltac gl := repeat (progress (
      cbn [seq step exec_basic nth_error as_t eval_rel bool_val typeof vt_eqb
           block_out bt_arity exec_load access_width option_map fst snd with_locals
           mkval s_locals s_mem s_globals List.app Z.eqb Nat.eqb Nat.leb Datatypes.length firstn];
      rewrite ?lst_a, ?lst_b, ?lst_t, ?lst_seta, ?lst_setb, ?lst_sett, ?wrap0, ?wrap1, ?wrap_le4, ?wrap_wrap, ?Nof4,
        ?cmp_int_wrap;
      repeat match goal with H : wrap _ _ = _ |- _ => rewrite H end;
      repeat match goal with H : in_bounds _ _ _ = true |- _ => rewrite H end;
      repeat match goal with H : (_ =? _) = false |- _ => rewrite H end)).

    Lemma lloop : forall l1 l2 c1 c2 z F1,
      (List.length l1 < F1)%nat ->
      0 <= c1 < 2 ^ 32 -> 0 <= c2 < 2 ^ 32 ->
      cells (rmem mb lim te) mb lim (Z.to_N c1) l1 -> cells (rmem mb lim te) mb lim (Z.to_N c2) l2 ->
      exists u w, dec (GL l1) = Some u /\ dec (GL l2) = Some w /\
        exists a b z', step M (exec F1 M) (ILoop None (lbody kstr ka kb kt te)) (mk_state (lst c1 c2 z) gs m) [] =
          OBranch 0 (mk_state (lst a b z') gs m) [V64 (wrap I64 (cmp_int (value_cmp u w)))].
    Proof.
      induction l1 as [|x r IH]; intros l2 c1 c2 z F1 HF1 P1 P2 C1 C2.
      - cbn [cells] in C1. assert (E1 : c1 = 0) by lia. subst c1.
        destruct l2 as [|y r2].
        + cbn [cells] in C2. assert (E2 : c2 = 0) by lia. subst c2.
          exists VNil, VNil. split; [reflexivity | split; [reflexivity |]].
          exists 0, 0, z. unfold lbody. gl. reflexivity.
        + destruct (cells_dec mb lim te Hte (y :: r2) _ C2) as [w Dw].
          destruct C2 as [N2 _].
          assert (Q2 : (c2 =? 0) = false) by (apply Z.eqb_neq; lia).
          assert (W2 : wrap I32 c2 = c2) by (apply wrap_small; lia).
          exists VNil, w. split; [reflexivity | split; [exact Dw |]].
          rewrite dec_GL_cons in Dw. destruct (dec y), (dec (GL r2)); try discriminate Dw. injection Dw as <-.
          exists 0, c2, z. unfold lbody. gl. reflexivity.
      - pose proof C1 as C1'. destruct C1 as [N1 [B1 [Hx R1]]].
        assert (Q1 : (c1 =? 0) = false) by (apply Z.eqb_neq; lia).
        assert (W1 : wrap I32 c1 = c1) by (apply wrap_small; lia).
        destruct (cells_dec mb lim te Hte (x :: r) _ C1') as [u Du].
        destruct l2 as [|y r2].
        + cbn [cells] in C2. assert (E2 : c2 = 0) by lia. subst c2.
          exists u, VNil. split; [exact Du | split; [reflexivity |]].
          rewrite dec_GL_cons in Du. destruct (dec x), (dec (GL r)); try discriminate Du. injection Du as <-.
          exists c1, 0, z. unfold lbody. gl. reflexivity.
        + destruct C2 as [N2 [B2 [Hy R2]]].
          assert (Q2 : (c2 =? 0) = false) by (apply Z.eqb_neq; lia).
          assert (W2 : wrap I32 c2 = c2) by (apply wrap_small; lia).
          destruct (eblk_spec M kstr ka kb kt Hstr Hat Hbt F1 c1 c2 m gs lim (lst c1 c2 z) x y [] te P1 P2 Hlim H32
                      (lst_lok c1 c2 z) Hte Hx Hy) as [ex [ey [z1 [Ex [Ey Eb]]]]].
          rewrite lst_set_t in Eb.
          destruct (cells_dec mb lim te Hte r _ R1) as [ur Dr].
          destruct (cells_dec mb lim te Hte r2 _ R2) as [wr Dr2].
          clear Du.
          exists (VCons ex ur), (VCons ey wr).
          split; [rewrite dec_GL_cons, Ex, Dr; reflexivity |].
          split; [rewrite dec_GL_cons, Ey, Dr2; reflexivity |].
          assert (Ib1 : in_bounds m (Z.to_N c1 + 0) 4 = true)
            by (unfold inb, payload in B1; unfold in_bounds; apply N.leb_le; lia).
          assert (Ib2 : in_bounds m (Z.to_N c2 + 0) 4 = true)
            by (unfold inb, payload in B2; unfold in_bounds; apply N.leb_le; lia).
          cbn [value_cmp].
          destruct (value_cmp ex ey) eqn:Ec; try (rewrite Ec in Eb).
          * (* the elements are equal: the next cells *)
            pose (n1 := le_Z (read_bytes (mem_bytes m) (Z.to_N c1 + 0) 4)).
            pose (n2 := le_Z (read_bytes (mem_bytes m) (Z.to_N c2 + 0) 4)).
            assert (Rn1 : 0 <= n1 < 2 ^ 32) by exact (ldN_range (mem_bytes m) (Z.to_N c1 + 0)).
            assert (Rn2 : 0 <= n2 < 2 ^ 32) by exact (ldN_range (mem_bytes m) (Z.to_N c2 + 0)).
            assert (Cn1 : cells (rmem mb lim te) mb lim (Z.to_N n1) r).
            { unfold n1. rewrite N.add_0_r. exact R1. }
            assert (Cn2 : cells (rmem mb lim te) mb lim (Z.to_N n2) r2).
            { unfold n2. rewrite N.add_0_r. exact R2. }
            destruct F1 as [|F2]; [cbn [List.length] in HF1; lia |].
            destruct (IH r2 n1 n2 (wrap I32 (wrap I64 (cmp_int Eq))) F2 ltac:(cbn [List.length] in HF1; lia)
                        Rn1 Rn2 Cn1 Cn2) as [u' [w' [Du' [Dw' [a [b [z' Eloop]]]]]]].
            rewrite Dr in Du'. injection Du' as <-. rewrite Dr2 in Dw'. injection Dw' as <-.
            exists a, b, z'.
            unfold lbody. gl. rewrite Eb. gl.
            fold n1 n2. rewrite exec_S, seq1. exact Eloop.
          * (* first smaller *)
            exists c1, c2, (wrap I32 (wrap I64 (cmp_int Datatypes.Lt))).
            unfold lbody. gl. rewrite Eb. gl. reflexivity.
          * (* first greater *)
            exists c1, c2, (wrap I32 (wrap I64 (cmp_int Gt))).
            unfold lbody. gl. rewrite Eb. gl. reflexivity.
    Qed.

    (** The list column at offset [o] of the rows at [pa], [pb]. *)
    Lemma lcol_run : forall o x y,
      rmem mb lim (YL te) (Z.to_N pa + o) x -> rmem mb lim (YL te) (Z.to_N pb + o) y ->
      exists u w, dec x = Some u /\ dec y = Some w /\
        coutL L0 (value_cmp u w) (seq (step M (exec (S F) M)) (lcol kstr ka kb kt te o) (mk_state L0 gs m) []).
    Proof.
      intros o x y Hx Hy.
      destruct x as [| | | | | | | l1 | | |]; cbn [rmem] in Hx; try contradiction.
      destruct y as [| | | | | | | l2 | | |]; cbn [rmem] in Hy; try contradiction.
      destruct Hx as [Bx Cx]. destruct Hy as [By Cy].
      pose (h1 := le_Z (read_bytes (mem_bytes m) (Z.to_N pa + o) 4)).
      pose (h2 := le_Z (read_bytes (mem_bytes m) (Z.to_N pb + o) 4)).
      assert (R1 : 0 <= h1 < 2 ^ 32) by exact (ldN_range (mem_bytes m) (Z.to_N pa + o)).
      assert (R2 : 0 <= h2 < 2 ^ 32) by exact (ldN_range (mem_bytes m) (Z.to_N pb + o)).
      assert (Cx' : cells (rmem mb lim te) mb lim (Z.to_N h1) l1) by exact Cx.
      assert (Cy' : cells (rmem mb lim te) mb lim (Z.to_N h2) l2) by exact Cy.
      pose proof (cells_len_le _ _ _ _ _ Cx') as Len.
      destruct (lloop l1 l2 h1 h2 x0 (S F) ltac:(lia) R1 R2 Cx' Cy') as [u [w [Du [Dw [a [b [z' Eloop]]]]]]].
      exists u, w. split; [exact Du | split; [exact Dw |]].
      assert (Wa : wrap I32 pa = pa) by (apply wrap_small; lia).
      assert (Wb : wrap I32 pb = pb) by (apply wrap_small; lia).
      assert (Iba : in_bounds m (Z.to_N pa + o) 4 = true)
        by (unfold inb in Bx; unfold in_bounds; apply N.leb_le; lia).
      assert (Ibb : in_bounds m (Z.to_N pb + o) 4 = true)
        by (unfold inb in By; unfold in_bounds; apply N.leb_le; lia).
      assert (S1 : set_val L0 ka (V32 h1) = Some (upd L0 ka (V32 h1))) by exact (set_val_upd _ _ (V32 h1) _ La eq_refl).
      assert (N1 : nth_error (upd L0 ka (V32 h1)) kb = Some (V32 pb)) by (rewrite nth_upd_ne by lia; exact Lb).
      assert (S2 : set_val (upd L0 ka (V32 h1)) kb (V32 h2) = Some (lst h1 h2 x0))
        by (rewrite (set_val_upd _ _ (V32 h2) _ N1 eq_refl), lst_init; reflexivity).
      assert (Eblk : step M (exec (S F) M) (lblk kstr ka kb kt te o) (mk_state L0 gs m) [V32 pb; V32 pa] =
                     ONormal (mk_state (lst a b z') gs m) [V64 (wrap I64 (cmp_int (value_cmp u w))); V32 pb; V32 pa]).
      { unfold lblk. rewrite step_block0.
        change [ILocalGet ka; ILoad I32 None o; ILocalSet ka; ILocalGet kb; ILoad I32 None o; ILocalSet kb;
                ILoop None (lbody kstr ka kb kt te); IUnreachable]
          with ([ILocalGet ka; ILoad I32 None o; ILocalSet ka; ILocalGet kb; ILoad I32 None o; ILocalSet kb] ++
                [ILoop None (lbody kstr ka kb kt te); IUnreachable]).
        rewrite seq_app.
        assert (Pre : seq (step M (exec (S F) M))
                        [ILocalGet ka; ILoad I32 None o; ILocalSet ka; ILocalGet kb; ILoad I32 None o; ILocalSet kb]
                        (mk_state L0 gs m) [] = ONormal (mk_state (lst h1 h2 x0) gs m) []).
        { repeat (progress (cbn [seq step exec_basic exec_load access_width option_map fst s_mem s_locals mkval
                                  with_locals];
                            rewrite ?La, ?Wa, ?Wb, ?Nof4, ?Iba, ?Ibb, ?wrap_le4; fold h1 h2; rewrite ?S1, ?N1, ?S2)).
          reflexivity. }
        rewrite Pre. cbn [seq]. rewrite Eloop. reflexivity. }
      unfold lcol. cbn [seq step exec_basic s_locals]. rewrite La.
      cbn [seq step exec_basic s_locals]. rewrite Lb.
      cbn [seq]. rewrite Eblk.
      destruct (value_cmp u w) eqn:Ec; gl; cbn [coutL].
      - exists (wrap I32 (wrap I64 (cmp_int Eq))). rewrite lst_home. reflexivity.
      - exists (wrap I32 (wrap I64 (cmp_int Datatypes.Lt))). rewrite lst_home. reflexivity.
      - exists (wrap I32 (wrap I64 (cmp_int Gt))). rewrite lst_home. reflexivity.
    Qed.
  End Loop.

  (** One column, flat or a list. *)
  Lemma colL_spec : forall t off L x y, lok ka kb kt pa pb L -> cmp_col t = true ->
    rmem mb lim t (Z.to_N pa + up (galign t) off) x -> rmem mb lim t (Z.to_N pb + up (galign t) off) y ->
    exists u w, dec x = Some u /\ dec y = Some w /\
      coutL L (value_cmp u w)
        (seq (step M (exec (S F) M)) (ccolL kstr ka kb kt t (up (galign t) off)) (mk_state L gs m) []).
  Proof.
    intros t off L x y HL Ht Hx Hy.
    destruct t as [| | | | | ts | ta tb | te | te | te | te | tys]; cbn [cmp_col] in Ht; try discriminate Ht.
    5: { destruct HL as [La [Lb [x0 Lt]]]. exact (lcol_run te L x0 Ht La Lb Lt _ x y Hx Hy). }
    all: match goal with |- context [ccolL _ _ _ _ ?t _] =>
           assert (Hf : forallb flat_col [t] = true) by reflexivity end.
    all: destruct (ccols_spec M kstr ka kb kt F Hstr Hat Hbt pa pb m gs lim Hpa Hpb Hlim H32 HF _ off L [x] [y] HL Hf
                    (conj Hx I) (conj Hy I)) as [u1 [w1 [Du [Dw C]]]].
    all: unfold decs in Du, Dw; cbn [map all_some] in Du, Dw.
    all: destruct (dec x) as [u0 |] eqn:Ex; [| discriminate Du]; destruct (dec y) as [w0 |] eqn:Ey; [| discriminate Dw].
    all: injection Du as <-; injection Dw as <-.
    all: exists u0, w0; split; [reflexivity | split; [reflexivity |]].
    all: cbn [ccols] in C; rewrite app_nil_r in C; cbn [ccolL].
    all: cbn [vals_cmp] in C; destruct (value_cmp u0 w0) eqn:Ec; try (rewrite Ec in C); cbn [cout] in C; exact C.
  Qed.

  Lemma ccolsL_spec : forall ts off L x y, lok ka kb kt pa pb L -> forallb cmp_col ts = true ->
    flds (rmem mb lim) ts (Z.to_N pa) off x -> flds (rmem mb lim) ts (Z.to_N pb) off y ->
    exists u w, decs x = Some u /\ decs y = Some w /\
      coutL L (vals_cmp u w) (seq (step M (exec (S F) M)) (ccolsL kstr ka kb kt ts off) (mk_state L gs m) []).
  Proof.
    induction ts as [|t ts IH]; intros off L x y HL Hts Hx Hy.
    - destruct x; [| contradiction]. destruct y; [| contradiction].
      exists [], []. split; [reflexivity | split; [reflexivity |]].
      destruct HL as [_ [_ [x0 C]]]. exists x0. rewrite upd_same by exact C. reflexivity.
    - destruct x as [|x0 x]; [contradiction |]. destruct y as [|y0 y]; [contradiction |].
      destruct Hx as [Hx0 Hx]. destruct Hy as [Hy0 Hy].
      cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts].
      destruct (colL_spec t off L x0 y0 HL Ht Hx0 Hy0) as [u0 [w0 [Du [Dw C]]]].
      cbn [ccolsL]. rewrite seq_app.
      destruct (value_cmp u0 w0) eqn:Ec; cbn [coutL] in C; destruct C as [z E]; rewrite E.
      + destruct (IH _ _ x y (lokU L z HL) Hts Hx Hy) as [u [w [Du' [Dw' C']]]].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec.
        destruct (vals_cmp u w); cbn [coutL] in C' |- *; destruct C' as [z' E']; rewrite E', upd_upd;
          eexists; reflexivity.
      + destruct (fldsL_decs _ _ _ _ _ _ Hts Hx) as [u Du']. destruct (fldsL_decs _ _ _ _ _ _ Hts Hy) as [w Dw'].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec. cbn [coutL seq]. eexists. reflexivity.
      + destruct (fldsL_decs _ _ _ _ _ _ Hts Hx) as [u Du']. destruct (fldsL_decs _ _ _ _ _ _ Hts Hy) as [w Dw'].
        exists (u0 :: u), (w0 :: w).
        unfold decs in *. cbn [map all_some]. rewrite Du, Dw, Du', Dw'.
        split; [reflexivity | split; [reflexivity |]].
        cbn [vals_cmp]. rewrite Ec. cbn [coutL seq]. eexists. reflexivity.
  Qed.

  (** The block ([WasmRows.cmpb_spec] for list columns too). *)
  Theorem cmpbL_spec : forall ts L x y st, lok ka kb kt pa pb L -> forallb cmp_col ts = true ->
    flds (rmem mb lim) ts (Z.to_N pa) 0 x -> flds (rmem mb lim) ts (Z.to_N pb) 0 y ->
    exists u w z, decs x = Some u /\ decs y = Some w /\
      step M (exec (S F) M) (cmpbL kstr ka kb kt ts) (mk_state L gs m) st =
      ONormal (mk_state (upd L kt (V32 z)) gs m) (V64 (wrap I64 (cmp_int (vals_cmp u w))) :: st).
  Proof.
    intros ts L x y st HL Hts Hx Hy.
    destruct (ccolsL_spec ts 0 L x y HL Hts Hx Hy) as [u [w [Du [Dw C]]]].
    exists u, w. unfold cmpbL. cbn [step]. rewrite seq_app.
    destruct (vals_cmp u w); cbn [coutL] in C; destruct C as [z E]; rewrite E; exists z;
      (split; [exact Du | split; [exact Dw |]]); reflexivity.
  Qed.
End CmpL.

Check cmpbL_spec.

(** ** Rows with list columns, copied byte for byte *)

Section Reloc.
  Variables (m0 m1 : N -> byte) (hp lim1 : N).
  Hypothesis Hsame : same_below hp m0 m1.
  Hypothesis Hlim : (hp <= lim1)%N.

  (** A list field: the pointer is copied, the cells lie below [hp]. *)
  Lemma fieldL_reloc : forall t src dst x, cmp_col t = true ->
    rmem m0 hp t src x ->
    (forall j, (j < msize t)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize t <= lim1)%N ->
    rmem m1 lim1 t dst x.
  Proof.
    intros t src dst x Ht H Hb Hd.
    destruct t as [| | | | | ts | ta tb | te | te | te | te | tys]; cbn [cmp_col] in Ht; try discriminate Ht;
      try exact (field_reloc m0 m1 hp lim1 Hsame Hlim _ src dst x Ht H Hb Hd).
    destruct x; cbn [rmem] in H |- *; try contradiction.
    destruct H as [Ib Hc]. unfold inb in Ib. cbn [msize] in Hb, Hd.
    assert (Ep : ldN m1 dst = ldN m0 src).
    { unfold ldN. f_equal. apply ld_shift. intros j Hj. apply Hb; cbn in Hj; lia. }
    split; [unfold inb; lia |]. rewrite Ep.
    exact (GirWasmProof.cells_mono _ _ m0 m1 hp lim1 (conj Hsame Hlim)
             (fun q v Hv => GirWasmProof.rmem_mono te m0 m1 hp lim1 q v (conj Hsame Hlim) Hv) l _ Hc).
  Qed.

  Lemma fldsL_reloc : forall ts off src dst l, forallb cmp_col ts = true ->
    flds (rmem m0 hp) ts src off l ->
    (forall j, (off <= j < fend ts off)%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + fend ts off <= lim1)%N ->
    flds (rmem m1 lim1) ts dst off l.
  Proof.
    induction ts as [|t ts IH]; intros off src dst l Hts H Hb Hd; destruct l as [|x l]; cbn [flds] in *; auto.
    cbn [forallb] in Hts. apply andb_true_iff in Hts as [Ht Hts]. destruct H as [Hx Hl].
    cbn [fend fold_left] in Hb, Hd. fold (fend ts (up (galign t) off + msize t)%N) in Hb, Hd.
    pose proof (fend_ge ts (up (galign t) off + msize t)%N) as Fe.
    pose proof (up_ge (galign t) off (galign_pos t)) as Up.
    split.
    - apply (fieldL_reloc t (src + up (galign t) off) (dst + up (galign t) off) x Ht Hx); [| lia].
      intros j Hj Hh. rewrite <- !N.add_assoc. apply Hb; lia.
    - apply (IH _ src dst l Hts Hl); [| exact Hd]. intros j Hj Hh. apply Hb; lia.
  Qed.

  Theorem rowL_reloc : forall ts src dst v, forallb cmp_col ts = true ->
    rmem m0 hp (YT ts) src v ->
    (forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize (YT ts) <= lim1)%N ->
    rmem m1 lim1 (YT ts) dst v.
  Proof.
    intros ts src dst v Hts H Hb Hd. destruct v; cbn [rmem] in H |- *; try contradiction.
    pose proof (msize_YT_fend ts).
    apply (fldsL_reloc ts 0 src dst l Hts H); [| lia]. intros j Hj Hh. apply Hb; lia.
  Qed.
End Reloc.

(** ** The kernels' comparison hypothesis, at locals 0, 2 and 8 *)

Section RowsL.
  Variables (ts : list gty).
  Hypothesis Hts : forallb cmp_col ts = true.

  Lemma rowsL_cmp : forall M, nth_error (wm_funcs M) 1 = Some f_strcmp ->
    forall F m lim L gs st pa pb x y, (N.to_nat lim + 1 < F)%nat -> (lim <= mem_size m)%N -> (lim < 2 ^ 32)%N ->
    0 <= pa < 2 ^ 32 -> 0 <= pb < 2 ^ 32 ->
    nth_error L 0 = Some (V32 pa) -> nth_error L 2 = Some (V32 pb) -> (exists x0, nth_error L 8 = Some (V32 x0)) ->
    rmem (mem_bytes m) lim (YT ts) (Z.to_N pa) x -> rmem (mem_bytes m) lim (YT ts) (Z.to_N pb) y ->
    exists z, step M (exec F M) (cmpbL 1 0 2 8 ts) (mk_state L gs m) st =
      ONormal (mk_state (upd L 8 (V32 z)) gs m) (V64 (wrap I64 (cmp_int (row_cmp x y))) :: st).
  Proof.
    intros M Hstr F m lim L gs st pa pb x y HF Hl H32 Hpa Hpb L0 L2 L8 Hx Hy.
    destruct x; cbn [rmem] in Hx; try contradiction. destruct y; cbn [rmem] in Hy; try contradiction.
    destruct F as [|F]; [lia |].
    destruct (cmpbL_spec M 1 0 2 8 F Hstr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
                pa pb m gs lim Hpa Hpb Hl H32 ltac:(lia) ts L l l0 st (conj L0 (conj L2 L8)) Hts Hx Hy)
      as [u [w [z [Du [Dw E]]]]].
    exists z. rewrite (row_cmp_decs _ _ _ _ Du Dw). exact E.
  Qed.

  Lemma rowsL_reloc : forall m0 m1 hp lim1 src dst v, same_below hp m0 m1 -> (hp <= lim1)%N ->
    rmem m0 hp (YT ts) src v -> (forall j, (j < msize (YT ts))%N -> (src + j < hp)%N -> m1 (dst + j)%N = m0 (src + j)%N) ->
    (dst + msize (YT ts) <= lim1)%N -> rmem m1 lim1 (YT ts) dst v.
  Proof. intros m0 m1 hp lim1 src dst v Hs Hl Hr Hb Hd. exact (rowL_reloc m0 m1 hp lim1 Hs Hl ts src dst v Hts Hr Hb Hd). Qed.

  Lemma rowsL_good : forall m lim a v, rmem m lim (YT ts) a v -> good_row v.
  Proof.
    intros m lim a v H. destruct v; cbn [rmem] in H; try contradiction.
    destruct (fldsL_decs _ _ _ _ _ _ Hts H) as [u Du]. exists l, u. auto.
  Qed.
End RowsL.

Print Assumptions cmpbL_spec.
Print Assumptions rowsL_cmp.
Print Assumptions rowsL_reloc.
