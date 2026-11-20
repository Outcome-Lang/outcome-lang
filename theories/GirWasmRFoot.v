(** * The row-relocatable footprint [fsR] (#257 item c, #233 item 2)

    [fsY a b] (GirWasmFoot) says every byte a value's representation reads
    is outside [[a, b)]. A carried table's rows lie in its own capacity, so
    its array view is never [fsY] against that capacity, and neither is a
    row read from it, nor a vector of it ([PToList]). The region footprint
    simulation ([simF]) therefore cannot be used once such a value is in
    the environment, although no value computed from it points into the
    rows: rule bodies copy a row's fields, [XCons] and the record builders
    copy a row inline, and the merges copy rows into fresh arrays.

    [fsR a b] is [fsY a b] with one exemption: the rows of an array, a
    vector or a carried table of flat rows ([flat_row]: fields of [YU],
    [YB], [YI], [YS], or raw rows of flat columns), and a flat row reached
    through a pointer ([YT]/[YRaw] held in locals), may lie anywhere; their
    string payloads must still avoid [[a, b)] ([rrow]). Every other read
    (list cells and links, records stored inline, sum blocks, descriptors
    stored in memory, string payloads) is outside [[a, b)], as in [fsY].

    So, against a table's capacity: the table's own view, its rows and its
    vectors are [fsR] (the carried invariant puts their payloads outside
    the capacity), every other carried table and every fresh value is
    [fsR] (it is [fsY], [fsY_fsR]), and [fsR] is a property of the value
    alone: no static taint check is needed. Where [fsR] and [fsY] agree
    ([transparent] types, which include the step's outputs [YL (YRaw _)]),
    [fsR] gives [fsY] back ([fsR_fsY]); for an array of flat rows it gives
    the payload half, and the rows' own place comes from where the array
    was allocated.

    This file: the definitions, the representation lemmas ([rR_rmem],
    [fsR_rflat], [rR_mono], [fsR_mono], [fsR_below], [fsY_fsR]) and the
    statement of the companion [simR]/[sime_r] (as [simF]/[sime_f]). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem
  GirWasmSim GirWasmRow GirWasmFoot.
Import ListNotations.

Local Open Scope N_scope.

(** ** Flat rows *)

Definition flat_fld (t : gty) : bool := match t with YU | YB | YI | YS => true | _ => false end.

Definition flat_row (t : gty) : bool :=
  match t with
  | YT ts => forallb flat_fld ts
  | YRaw tys => forallb flat_col tys
  | _ => false
  end.

(** A field's string payload avoids [[a, b)]. *)
Definition sfld (a b : N) (m : N -> byte) (t : gty) (q : N) (v : gv) : Prop :=
  match t, v with
  | YS, GS s => outs a b (ldN m q) (N.of_nat (String.length s))
  | _, _ => True
  end.

(** The same for a raw row's fields, laid out by their ol types. *)
Fixpoint fldsP (a b : N) (m : N -> byte) (tys : list ty) (base off : N) (l : list gv) : Prop :=
  match tys, l with
  | t :: ts', x :: l' =>
      (match t, x with
       | TStr, GS s => outs a b (ldN m (base + up (talign t) off)) (N.of_nat (String.length s))
       | _, _ => True
       end) /\ fldsP a b m ts' base (up (talign t) off + msize_ty t) l'
  | _, _ => True
  end.

(** A flat row at [q], anywhere, with its strings' payloads outside [[a, b)]. *)
Definition rrow (a b : N) (m : N -> byte) (lim : N) (te : gty) (q : N) (x : gv) : Prop :=
  match te, x with
  | YT ts, GT l => flds (fun t q' v => rmem m lim t q' v /\ sfld a b m t q' v) ts q 0 l
  | YRaw tys, GL l => exists gs, raw_row tys l gs /\ flds_ty m lim tys q 0 gs /\ fldsP a b m tys q 0 gs
  | _, _ => False
  end.

(** An array's element: a flat row by [rrow], else by [R]. *)
Definition relt (a b : N) (m : N -> byte) (lim : N) (te : gty) (R : N -> gv -> Prop) : N -> gv -> Prop :=
  fun q x => if flat_row te then rrow a b m lim te q x else R q x.

(** [rY] with the rows of flat-row arrays exempt. *)
Fixpoint rR (a b : N) (m : N -> byte) (lim : N) (t : gty) (p : N) (v : gv) {struct t} : Prop :=
  match t, v with
  | YU, GU => True
  | YB, GB bb => (inb lim p 4 /\ ld m p 4 = (if bb then 1 else 0)%Z) /\ outs a b p 4
  | YI, GI n => (in_range n = true /\ inb lim p 8 /\ ld m p 8 = wrap I64 n) /\ outs a b p 8
  | YS, GS s => (inb lim p 8 /\ str_at m lim (ldN m p) s /\ ld m (p + 4) 4 = Z.of_nat (String.length s)) /\
                outs a b p 8 /\ outs a b (ldN m p) (N.of_nat (String.length s))
  | YT ts, GT l => flds (rR a b m lim) ts p 0 l
  | YRaw tys, GL l => exists gs, raw_row tys l gs /\ flds_ty m lim tys p 0 gs /\ fldstyO a b m tys p 0 gs
  | YSum ta tb, (GInl _ | GInr _) =>
      (inb lim p 4 /\ sumb (rR a b m lim ta) (rR a b m lim tb) m lim (ldN m p) v) /\ outs a b p 4 /\ outs a b (ldN m p) 4
  | YL te, GL l =>
      (inb lim p 4 /\ cells (rR a b m lim te) m lim (ldN m p) l) /\ outs a b p 4 /\
      cellsO (fun _ _ => True) a b m (ldN m p) l
  | YA te, (GA l | GRef _ l) =>
      (inb lim p 8 /\ arr (relt a b m lim te (rR a b m lim te)) (msize te) lim (ldN m p) (ld m (p + 4) 4) l) /\ outs a b p 8
  | YV te, GL l =>
      (inb lim p 8 /\ arr (relt a b m lim te (rR a b m lim te)) (msize te) lim (ldN m p) (ld m (p + 4) 4) l) /\ outs a b p 8
  | YRef te, GRef _ _ => (inb lim p 4 /\ hdr (relt a b m lim te (rR a b m lim te)) (msize te) m lim (ldN m p) v) /\ outs a b p 4
  | _, _ => False
  end.

(** [fsY] with the same exemption, and a flat row held by its pointer exempt. *)
Definition fsR (a b : N) (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  match t, ws, v with
  | YU, [], GU => True
  | YB, [V32 z], GB bb => z = (if bb then 1 else 0)%Z
  | YI, [V64 z], GI n => in_range n = true /\ z = wrap I64 n
  | YS, [V32 p; V32 n], GS s =>
      ((0 <= p < 2 ^ 32)%Z /\ n = Z.of_nat (String.length s) /\ str_at m lim (Z.to_N p) s) /\
      outs a b (Z.to_N p) (N.of_nat (String.length s))
  | YT ts, [V32 p], GT l =>
      (0 <= p < 2 ^ 32)%Z /\ relt a b m lim (YT ts) (fun q x => match x with GT l0 => flds (rR a b m lim) ts q 0 l0 | _ => False end) (Z.to_N p) v
  | YRaw tys, [V32 p], GL l =>
      (0 <= p < 2 ^ 32)%Z /\
      relt a b m lim (YRaw tys) (fun q x => match x with
                                  | GL l0 => exists gs, raw_row tys l0 gs /\ flds_ty m lim tys q 0 gs /\ fldstyO a b m tys q 0 gs
                                  | _ => False end) (Z.to_N p) v
  | YSum ta tb, [V32 p], (GInl _ | GInr _) =>
      ((0 <= p < 2 ^ 32)%Z /\ sumb (rR a b m lim ta) (rR a b m lim tb) m lim (Z.to_N p) v) /\ outs a b (Z.to_N p) 4
  | YL te, [V32 p], GL l =>
      ((0 <= p < 2 ^ 32)%Z /\ cells (rR a b m lim te) m lim (Z.to_N p) l) /\ cellsO (fun _ _ => True) a b m (Z.to_N p) l
  | YA te, [V32 p; V32 c], (GA l | GRef _ l) =>
      (0 <= p < 2 ^ 32)%Z /\ (0 <= c < 2 ^ 32)%Z /\ arr (relt a b m lim te (rR a b m lim te)) (msize te) lim (Z.to_N p) c l
  | YV te, [V32 p; V32 c], GL l =>
      (0 <= p < 2 ^ 32)%Z /\ (0 <= c < 2 ^ 32)%Z /\ arr (relt a b m lim te (rR a b m lim te)) (msize te) lim (Z.to_N p) c l
  | YRef te, [V32 p], GRef _ _ => (0 <= p < 2 ^ 32)%Z /\ hdr (relt a b m lim te (rR a b m lim te)) (msize te) m lim (Z.to_N p) v
  | _, _, _ => False
  end.

(** The environment's entries are [fsR]. *)
Definition fenvR (a b : N) (m : N -> byte) (lim : N) (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => fsR a b m lim (fst e) (lslice ls (snd e) (nflat (fst e))) v) Es vs.

(** The companion of [sim] for [fsR], as [simF] for [fsY]. *)
Definition simR (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (t : gty) (code : list instr)
    (c' : cst) : Prop :=
  forall M F G rho s st hp cE a b, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    b <= hp -> outs a b db (N.of_nat (length (c_data cE))) ->
    fenvR a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G -> fenvR a b (mem_bytes (s_mem s)) hp (s_locals s) Rs rho ->
    wp M (exec F M) code s st (fun s' st' => forall hp' v ws,
      grown (length (c_locals c)) hp s hp' s' -> st' = rev ws ++ st -> geval G rho e = Some v ->
      rflat (mem_bytes (s_mem s')) hp' t ws v -> fsR a b (mem_bytes (s_mem s')) hp' t ws v).

Definition sime_r (L : prim_lib) (db : N) (e : ge) : Prop :=
  sime L db e /\
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> simR L db Gs Rs e c t code c'.

(** ** The flat rows *)

Lemma flds_and_l : forall (R1 R2 : gty -> N -> gv -> Prop) ts p off l,
  flds (fun t q v => R1 t q v /\ R2 t q v) ts p off l -> flds R1 ts p off l.
Proof.
  intros R1 R2 ts. induction ts as [|t ts IH]; intros p off l H; destruct l as [|x l]; cbn [flds] in *; auto.
  destruct H as [[H1 _] Hl]. split; [exact H1 | eapply IH; exact Hl].
Qed.

Lemma flds_impl2 : forall (R R' : gty -> N -> gv -> Prop) ts p off l,
  (forall t q v, In t ts -> R t q v -> R' t q v) -> flds R ts p off l -> flds R' ts p off l.
Proof.
  intros R R' ts. induction ts as [|t ts IH]; intros p off l HR H; destruct l as [|x l]; cbn [flds] in *; auto.
  destruct H as [Hx Hl]. split; [apply HR; [left; reflexivity | exact Hx] |].
  apply IH; [intros t' q v Hin; apply HR; right; exact Hin | exact Hl].
Qed.

Lemma rrow_rmem : forall a b m lim te q x, rrow a b m lim te q x -> rmem m lim te q x.
Proof.
  intros a b m lim te q x H. destruct te; destruct x; cbn [rrow rmem] in *; try contradiction.
  - exact (flds_and_l _ _ _ _ _ _ H).
  - destruct H as [gs [Hr [Hf _]]]. exists gs. auto.
Qed.

Lemma sfld_mono : forall a b m m' lim lim' t q v, mono m m' lim lim' -> rmem m lim t q v -> sfld a b m t q v ->
  sfld a b m' t q v.
Proof.
  intros a b m m' lim lim' t q v Hm Hr H. destruct t; destruct v; cbn [sfld rmem] in *; try exact I.
  destruct Hr as [Hb _]. rewrite (mono_ldN m m' lim lim' q Hm) by (unfold inb in Hb; lia). exact H.
Qed.

Lemma fldsP_mono : forall tys a b m m' lim lim' base off l, mono m m' lim lim' -> flds_ty m lim tys base off l ->
  fldsP a b m tys base off l -> fldsP a b m' tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b m m' lim lim' base off l Hm Hf H; destruct l as [|x l];
    cbn [fldsP flds_ty] in *; auto.
  destruct Hf as [Hx Hl]. destruct H as [H1 H2]. split; [| eapply IH; eauto].
  destruct t; destruct x; try exact I. cbn [rmem_ty] in Hx. destruct Hx as [Hb _].
  rewrite (mono_ldN m m' lim lim' _ Hm) by (unfold inb in Hb; lia). exact H1.
Qed.

Lemma rrow_mono : forall a b m m' lim lim' te q x, mono m m' lim lim' -> rrow a b m lim te q x -> rrow a b m' lim' te q x.
Proof.
  intros a b m m' lim lim' te q x Hm H. destruct te; destruct x; cbn [rrow] in *; try contradiction.
  - eapply flds_impl2; [| exact H]. intros t q' v _ [Hr Hs].
    split; [exact (rmem_mono _ _ _ _ _ _ _ Hm Hr) | exact (sfld_mono _ _ _ _ _ _ _ _ _ Hm Hr Hs)].
  - destruct H as [gs [Hr [Hf Hp]]]. exists gs. split; [exact Hr |].
    split; [eapply flds_ty_mono; eauto | eapply fldsP_mono; eauto].
Qed.

Ltac obR := match goal with Lh : (?lim <= ?a)%N |- outs ?a _ ?p ?k =>
  apply (outs_below _ _ p k lim); [unfold inb, payload in *; lia | exact Lh] end.

Lemma rmem_rrow_below : forall a b m lim te q x, lim <= a -> flat_row te = true -> rmem m lim te q x ->
  rrow a b m lim te q x.
Proof.
  intros a b m lim te q x L Fl H. destruct te; cbn [flat_row] in Fl; try discriminate; destruct x; cbn [rrow rmem] in *;
    try contradiction.
  - clear Fl. revert q l H. generalize 0 as off. induction ts as [|t ts IH]; intros off q l H; destruct l as [|x l];
      cbn [flds] in *; auto.
    destruct H as [Hx Hl]. split; [| exact (IH _ _ _ Hl)]. split; [exact Hx |].
    destruct t; destruct x; cbn [sfld rmem] in *; try exact I. destruct Hx as [Hb [[Hs _] _]]. obR.
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr |]. split; [exact Hf |].
    clear Fl Hr. revert q gs Hf. generalize 0 as off. induction tys as [|t tys IH]; intros off q gs Hf;
      destruct gs as [|x gs]; cbn [fldsP flds_ty] in *; auto.
    destruct Hf as [Hx Hl]. split; [| exact (IH _ _ _ Hl)].
    destruct t; destruct x; try exact I. cbn [rmem_ty] in Hx. destruct Hx as [Hb [[Hs _] _]]. obR.
Qed.

Lemma rY_rrow : forall a b m lim te q x, flat_row te = true -> rY a b m lim te q x -> rrow a b m lim te q x.
Proof.
  intros a b m lim te q x Fl H. destruct te; cbn [flat_row] in Fl; try discriminate; destruct x; cbn [rrow rY] in *;
    try contradiction.
  - revert Fl q l H. generalize 0 as off. induction ts as [|t ts IH]; intros off Fl q l H; destruct l as [|x l];
      cbn [flds forallb] in *; auto.
    apply andb_true_iff in Fl as [Ft Fl].
    destruct H as [Hx Hl]. split; [| exact (IH _ Fl _ _ Hl)].
    split; [exact (rY_rmem _ _ _ _ _ _ _ Hx) |].
    destruct t; cbn [flat_fld] in Ft; try discriminate; destruct x; cbn [sfld rY] in *; try exact I; try contradiction.
    destruct Hx as [_ [_ O]]. exact O.
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |]. split; [exact Hf |].
    clear Hr Fl. revert q gs Hf Ho. generalize 0 as off. induction tys as [|t tys IH]; intros off q gs Hf Ho;
      destruct gs as [|x gs]; cbn [fldsP flds_ty fldstyO] in *; auto.
    destruct Hf as [Hx Hl]. destruct Ho as [O1 O2]. split; [| exact (IH _ _ _ Hl O2)].
    destruct t; destruct x; try exact I. cbn [rtyO] in O1. destruct O1 as [_ O]. exact O.
Qed.

(** ** [rR] and [fsR] are representations *)

Lemma relt_rmem : forall a b m lim te (R : N -> gv -> Prop),
  (forall q x, R q x -> rmem m lim te q x) -> forall q x, relt a b m lim te R q x -> rmem m lim te q x.
Proof.
  intros a b m lim te R HR q x H. unfold relt in H. destruct (flat_row te); [exact (rrow_rmem _ _ _ _ _ _ _ H) | exact (HR _ _ H)].
Qed.

Lemma rR_rmem : forall t a b m lim p v, rR a b m lim t p v -> rmem m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v H; destruct v; cbn [rR rmem] in *; try contradiction; try exact I.
  - destruct H as [H _]; exact H.
  - destruct H as [H _]; exact H.
  - destruct H as [H _]; exact H.
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x Hx. exact (Ht _ _ _ _ _ _ Hx).
  - destruct H as [[Hb Hs] _]. split; [exact Hb |].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hs] _]. split; [exact Hb |].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc].
    apply relt_rmem. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc].
    apply relt_rmem. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc].
    apply relt_rmem. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply hdr_mono; [apply mono_refl | | exact Hc].
    apply relt_rmem. intros; eapply IHe; eauto.
  - destruct H as [gs [Hr [Hf _]]]. exists gs. split; assumption.
Qed.

Lemma fsR_rflat : forall a b m lim t ws v, fsR a b m lim t ws v -> rflat m lim t ws v.
Proof.
  intros a b m lim t ws v H. destruct t; cbn [fsR rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [H _]; exact H.
  - destruct H as [Hp Hf]. split; [exact Hp |]. unfold relt in Hf. destruct (flat_row (YT ts)).
    + exact (rrow_rmem _ _ _ _ _ _ _ Hf).
    + eapply flds_mono; [| exact Hf]. apply Forall_forall. intros t _ p' x Hx. exact (rR_rmem _ _ _ _ _ _ _ Hx).
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply sumb_mono; [apply mono_refl | intros; eapply rR_rmem; eauto | intros; eapply rR_rmem; eauto | exact Hs].
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply sumb_mono; [apply mono_refl | intros; eapply rR_rmem; eauto | intros; eapply rR_rmem; eauto | exact Hs].
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply cells_mono; [apply mono_refl | intros; eapply rR_rmem; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_rmem. intros; eapply rR_rmem; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_rmem. intros; eapply rR_rmem; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_rmem. intros; eapply rR_rmem; eauto.
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [apply mono_refl | | exact Hs]. apply relt_rmem. intros; eapply rR_rmem; eauto.
  - destruct H as [Hp Hf]. split; [exact Hp |]. unfold relt in Hf. destruct (flat_row (YRaw tys)).
    + exact (rrow_rmem _ _ _ _ _ _ _ Hf).
    + destruct Hf as [gs [Hr [Hf _]]]. exists gs. auto.
Qed.

(** ** Growth keeps them *)

Lemma relt_mono : forall a b m m' lim lim' te (R R' : N -> gv -> Prop), mono m m' lim lim' ->
  (forall q x, R q x -> R' q x) -> forall q x, relt a b m lim te R q x -> relt a b m' lim' te R' q x.
Proof.
  intros a b m m' lim lim' te R R' Hm HR q x H. unfold relt in *. destruct (flat_row te);
    [exact (rrow_mono _ _ _ _ _ _ _ _ _ Hm H) | exact (HR _ _ H)].
Qed.

Lemma rR_mono : forall t a b m m' lim lim' p v, mono m m' lim lim' -> rR a b m lim t p v -> rR a b m' lim' t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m m' lim lim' p v Hm H; destruct v; cbn [rR] in *; try contradiction; try exact I.
  - destruct H as [[Hb E] O]. split; [| exact O]. split; [eapply mono_inb; eauto |].
    rewrite (mono_ld m m' lim lim') by (try exact Hm; unfold inb in *; lia). exact E.
  - destruct H as [[Hr [Hb E]] O]. split; [| exact O]. split; [exact Hr |]. split; [eapply mono_inb; eauto |].
    rewrite (mono_ld m m' lim lim') by (try exact Hm; unfold inb in *; lia). exact E.
  - destruct H as [[Hb [Hs E]] [O1 O2]].
    rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| split; assumption]. split; [eapply mono_inb; eauto |]. split; [eapply str_at_mono; eauto | exact E].
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x. apply Ht. exact Hm.
  - destruct H as [[Hb Hs] [O1 O2]]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [| split; assumption]. split; [eapply mono_inb; eauto |].
    eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hs] [O1 O2]]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [| split; assumption]. split; [eapply mono_inb; eauto |].
    eapply sumb_mono; [exact Hm | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hc] [O1 O2]]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [split; [eapply mono_inb; eauto | eapply cells_mono; [exact Hm | intros; eapply IHe; eauto | exact Hc]] |].
    split; [exact O1 |]. eapply cellsO_mono; [exact Hm | | exact Hc | exact O2]. intros; exact I.
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | | exact Hc]].
    apply relt_mono; [exact Hm | intros; eapply IHe; eauto].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | | exact Hc]].
    apply relt_mono; [exact Hm | intros; eapply IHe; eauto].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | | exact Hc]].
    apply relt_mono; [exact Hm | intros; eapply IHe; eauto].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply hdr_mono; [exact Hm | | exact Hc]].
    apply relt_mono; [exact Hm | intros; eapply IHe; eauto].
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |].
    split; [eapply flds_ty_mono; eauto | eapply fldstyO_mono; eauto].
Qed.

Lemma fsR_mono : forall a b m m' lim lim' t ws v, mono m m' lim lim' -> fsR a b m lim t ws v -> fsR a b m' lim' t ws v.
Proof.
  intros a b m m' lim lim' t ws v Hm H.
  destruct t; cbn [fsR] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [[Hp [Hn Hs]] O]. split; [| exact O]. split; [exact Hp |]. split; [exact Hn | eapply str_at_mono; eauto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply relt_mono; [exact Hm | | exact Hf].
    intros q x Hx. destruct x; try contradiction. eapply flds_mono; [| exact Hx]. apply Forall_forall. intros t _ p' y. apply rR_mono. exact Hm.
  - destruct H as [[Hp Hs] O]. split; [| exact O]. split; [exact Hp |].
    eapply sumb_mono; [exact Hm | intros; eapply rR_mono; eauto | intros; eapply rR_mono; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [| exact O]. split; [exact Hp |].
    eapply sumb_mono; [exact Hm | intros; eapply rR_mono; eauto | intros; eapply rR_mono; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] |].
    + eapply cells_mono; [exact Hm | intros; eapply rR_mono; eauto | exact Hs].
    + eapply cellsO_mono; [exact Hm | | exact Hs | exact O]. intros; exact I.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | | exact Hs]. apply relt_mono; [exact Hm | intros; eapply rR_mono; eauto].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | | exact Hs]. apply relt_mono; [exact Hm | intros; eapply rR_mono; eauto].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | | exact Hs]. apply relt_mono; [exact Hm | intros; eapply rR_mono; eauto].
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [exact Hm | | exact Hs]. apply relt_mono; [exact Hm | intros; eapply rR_mono; eauto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply relt_mono; [exact Hm | | exact Hf].
    intros q x Hx. destruct x; try contradiction. destruct Hx as [gs [Hr [Hf' Ho]]]. exists gs. split; [exact Hr |].
    split; [eapply flds_ty_mono; eauto | eapply fldstyO_mono; eauto].
Qed.

Lemma fenvR_mono : forall a b m m' lim lim' ls Es vs, mono m m' lim lim' ->
  fenvR a b m lim ls Es vs -> fenvR a b m' lim' ls Es vs.
Proof.
  intros a b m m' lim lim' ls Es vs Hm H. eapply Forall2_impl; [| exact H]. intros e v He. eapply fsR_mono; eauto.
Qed.

(** ** A value laid out below [a] *)

Lemma relt_below : forall a b m lim te (R : N -> gv -> Prop), lim <= a ->
  (forall q x, rmem m lim te q x -> R q x) -> forall q x, rmem m lim te q x -> relt a b m lim te R q x.
Proof.
  intros a b m lim te R L HR q x H. unfold relt. destruct (flat_row te) eqn:Fl;
    [exact (rmem_rrow_below _ _ _ _ _ _ _ L Fl H) | exact (HR _ _ H)].
Qed.

Lemma rmem_rR_below : forall t a b m lim p v, lim <= a -> rmem m lim t p v -> rR a b m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v L H; destruct v; cbn [rR rmem] in *; try contradiction; try exact I.
  - split; [exact H | destruct H as [Hb _]; obR].
  - split; [exact H | destruct H as [_ [Hb _]]; obR].
  - split; [exact H |]. destruct H as [Hb [[Hs _] _]]. split; obR.
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x. apply Ht. exact L.
  - destruct H as [Hb Hs]. split; [split; [exact Hb |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
    + destruct Hs as [Hi _]. split; obR.
  - destruct H as [Hb Hs]. split; [split; [exact Hb |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
    + destruct Hs as [Hi _]. split; obR.
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] |].
    split; [obR | eapply cellsO_below; eauto].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]] | obR].
    apply relt_below; [exact L | intros; eapply IHe; eauto].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]] | obR].
    apply relt_below; [exact L | intros; eapply IHe; eauto].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]] | obR].
    apply relt_below; [exact L | intros; eapply IHe; eauto].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply hdr_mono; [apply mono_refl | | exact Hc]] | obR].
    apply relt_below; [exact L | intros; eapply IHe; eauto].
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr |]. split; [exact Hf | eapply fldstyO_below; eauto].
Qed.

Lemma fsR_below : forall a b m lim t ws v, lim <= a -> rflat m lim t ws v -> fsR a b m lim t ws v.
Proof.
  intros a b m lim t ws v L H. destruct t; cbn [fsR rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - split; [exact H |]. destruct H as [_ [_ [Hb _]]]. obR.
  - destruct H as [Hp Hf]. split; [exact Hp |]. apply relt_below; [exact L | | exact Hf].
    intros q x Hx. destruct x; cbn [rmem] in Hx; try contradiction. eapply flds_mono; [| exact Hx].
    apply Forall_forall. intros t _ p' y. apply rmem_rR_below. exact L.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply rmem_rR_below; eauto | intros; eapply rmem_rR_below; eauto | exact Hs].
    + destruct Hs as [Hi _]. obR.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply rmem_rR_below; eauto | intros; eapply rmem_rR_below; eauto | exact Hs].
    + destruct Hs as [Hi _]. obR.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply cells_mono; [apply mono_refl | intros; eapply rmem_rR_below; eauto | exact Hs].
    + eapply cellsO_below; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_below; [exact L | intros; eapply rmem_rR_below; eauto].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_below; [exact L | intros; eapply rmem_rR_below; eauto].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_below; [exact L | intros; eapply rmem_rR_below; eauto].
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [apply mono_refl | | exact Hs]. apply relt_below; [exact L | intros; eapply rmem_rR_below; eauto].
  - destruct H as [Hp [gs [Hr Hf]]]. split; [exact Hp |]. apply relt_below; [exact L | | exists gs; auto].
    intros q x Hx. destruct x; cbn [rmem] in Hx; try contradiction. destruct Hx as [gs' [Hr' Hf']].
    exists gs'. split; [exact Hr' |]. split; [exact Hf' | eapply fldstyO_below; eauto].
Qed.

Lemma rR_rrow : forall a b m lim te q x, flat_row te = true -> rR a b m lim te q x -> rrow a b m lim te q x.
Proof.
  intros a b m lim te q x Fl H. destruct te; cbn [flat_row] in Fl; try discriminate; destruct x; cbn [rrow rR] in *;
    try contradiction.
  - revert Fl q l H. generalize 0 as off. induction ts as [|t ts IH]; intros off Fl q l H; destruct l as [|x l];
      cbn [flds forallb] in *; auto.
    apply andb_true_iff in Fl as [Ft Fl].
    destruct H as [Hx Hl]. split; [| exact (IH _ Fl _ _ Hl)].
    split; [exact (rR_rmem _ _ _ _ _ _ _ Hx) |].
    destruct t; cbn [flat_fld] in Ft; try discriminate; destruct x; cbn [sfld rR] in *; try exact I; try contradiction.
    destruct Hx as [_ [_ O]]. exact O.
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |]. split; [exact Hf |].
    clear Hr Fl. revert q gs Hf Ho. generalize 0 as off. induction tys as [|t tys IH]; intros off q gs Hf Ho;
      destruct gs as [|x gs]; cbn [fldsP flds_ty fldstyO] in *; auto.
    destruct Hf as [Hx Hl]. destruct Ho as [O1 O2]. split; [| exact (IH _ _ _ Hl O2)].
    destruct t; destruct x; try exact I. cbn [rtyO] in O1. destruct O1 as [_ O]. exact O.
Qed.

Lemma relt_of_rR : forall a b m lim te q x, rR a b m lim te q x -> relt a b m lim te (rR a b m lim te) q x.
Proof.
  intros a b m lim te q x H. unfold relt. destruct (flat_row te) eqn:Fl; [exact (rR_rrow _ _ _ _ _ _ _ Fl H) | exact H].
Qed.

(** ** [fsY] values are [fsR] *)

Lemma relt_of_rY : forall a b m lim te (R : N -> gv -> Prop),
  (forall q x, rY a b m lim te q x -> R q x) -> forall q x, rY a b m lim te q x -> relt a b m lim te R q x.
Proof.
  intros a b m lim te R HR q x H. unfold relt. destruct (flat_row te) eqn:Fl;
    [exact (rY_rrow _ _ _ _ _ _ _ Fl H) | exact (HR _ _ H)].
Qed.

Lemma rY_rR : forall t a b m lim p v, rY a b m lim t p v -> rR a b m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v H; destruct v; cbn [rR rY] in *; try contradiction; try exact I; try exact H.
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x. apply Ht.
  - destruct H as [[Hb Hs] O]. split; [split; [exact Hb |] | exact O].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hs] O]. split; [split; [exact Hb |] | exact O].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]. apply relt_of_rY. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]. apply relt_of_rY. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]. apply relt_of_rY. intros; eapply IHe; eauto.
  - destruct H as [[Hb Hc] O]. split; [split; [exact Hb |] | exact O].
    eapply hdr_mono; [apply mono_refl | | exact Hc]. apply relt_of_rY. intros; eapply IHe; eauto.
Qed.

Lemma fsY_fsR : forall a b m lim t ws v, fsY a b m lim t ws v -> fsR a b m lim t ws v.
Proof.
  intros a b m lim t ws v H. destruct t; cbn [fsR fsY] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [Hp Hf]. split; [exact Hp |]. unfold relt. destruct (flat_row (YT ts)) eqn:Fl.
    + exact (rY_rrow _ _ _ _ (YT ts) _ (GT l) Fl Hf).
    + cbv beta iota. eapply flds_mono; [| exact Hf]. apply Forall_forall. intros t _ p' x. apply rY_rR.
  - destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] | exact O].
    eapply sumb_mono; [apply mono_refl | intros; eapply rY_rR; eauto | intros; eapply rY_rR; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] | exact O].
    eapply sumb_mono; [apply mono_refl | intros; eapply rY_rR; eauto | intros; eapply rY_rR; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] | exact O].
    eapply cells_mono; [apply mono_refl | intros; eapply rY_rR; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_of_rY. intros; eapply rY_rR; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_of_rY. intros; eapply rY_rR; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]. apply relt_of_rY. intros; eapply rY_rR; eauto.
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [apply mono_refl | | exact Hs]. apply relt_of_rY. intros; eapply rY_rR; eauto.
  - destruct H as [Hp [gs [Hr [Hf Ho]]]]. split; [exact Hp |]. unfold relt. destruct (flat_row (YRaw tys)) eqn:Fl.
    + apply (rY_rrow a b m lim (YRaw tys) _ (GL l) Fl). cbn [rY]. exists gs. auto.
    + cbv beta iota. exists gs. auto.
Qed.

Lemma fenv_fenvR : forall a b m lim ls Es vs, fenv a b m lim ls Es vs -> fenvR a b m lim ls Es vs.
Proof. intros a b m lim ls Es vs H. eapply Forall2_impl; [| exact H]. intros e v He. exact (fsY_fsR _ _ _ _ _ _ _ He). Qed.

Timeout 300 Print Assumptions fsR_rflat.
Timeout 300 Print Assumptions fsR_mono.
Timeout 300 Print Assumptions fsR_below.
Timeout 300 Print Assumptions fsY_fsR.
