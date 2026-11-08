(** * Footprints: values that read no byte of a region (item 8a, foundation)

    [fsafe a b m lim t ws v]: the value keeps its representation in any
    memory that agrees with [m] below [lim] outside [[a, b)]. This is the
    semantic frame of the design doc's "Footprint plan"; the carried step
    needs it for the gap [[g1, b)] (copies by [keep_str]/[move_tab]) and,
    in the typed form [fsY] proposed there, for the header region.

    Proved here, for any type: [fsafe_rflat] (it is a representation),
    [fsafe_below] (a value laid out below [a] reads nothing of [[a, b)]),
    [fsafe_mono] (survives the [mono] growth every construct does),
    [fsafe_write] (survives any write inside [[a, b)] or at or above the
    bound: the carried step's use), [fsafe_sub] (a smaller region). *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmAlloc GirWasmProof GirWasmFrag GirWasmMem GirWasmSim.
Import ListNotations.

Local Open Scope N_scope.

Definition agree_out (a b lim : N) (m m' : N -> byte) : Prop :=
  forall x, x < lim -> (x < a \/ b <= x) -> m' x = m x.

Definition fsafe (a b : N) (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  forall m', agree_out a b lim m m' -> rflat m' lim t ws v.

Lemma fsafe_rflat : forall a b m lim t ws v, fsafe a b m lim t ws v -> rflat m lim t ws v.
Proof. intros a b m lim t ws v H. apply H. intros x _ _. reflexivity. Qed.

Lemma fsafe_below : forall a b m lim t ws v, lim <= a -> rflat m lim t ws v -> fsafe a b m lim t ws v.
Proof.
  intros a b m lim t ws v L H m' Ag. eapply rflat_mono; [| exact H].
  split; [| lia]. intros x Hx. apply Ag; lia.
Qed.

Lemma fsafe_mono : forall a b m m2 lim lim2 t ws v, mono m m2 lim lim2 ->
  fsafe a b m lim t ws v -> fsafe a b m2 lim2 t ws v.
Proof.
  intros a b m m2 lim lim2 t ws v [Sb L] H m' Ag.
  apply (rflat_mono t m' m' lim lim2); [split; [intros x _; reflexivity | exact L] |].
  apply H. intros x Hx Ho. rewrite (Ag x ltac:(lia) Ho). apply Sb. exact Hx.
Qed.

Lemma fsafe_write : forall a b m m2 lim t ws v, agree_out a b lim m m2 ->
  fsafe a b m lim t ws v -> fsafe a b m2 lim t ws v.
Proof.
  intros a b m m2 lim t ws v A H m' Ag. apply H. intros x Hx Ho. rewrite (Ag x Hx Ho). apply A; assumption.
Qed.

Lemma fsafe_sub : forall a b a' b' m lim t ws v, a <= a' -> b' <= b ->
  fsafe a b m lim t ws v -> fsafe a' b' m lim t ws v.
Proof.
  intros a b a' b' m lim t ws v L1 L2 H m' Ag. apply H. intros x Hx Ho. apply Ag; [exact Hx | lia].
Qed.

(** The write itself: memory after any store into [[a, b)] agrees outside. *)
Lemma agree_out_refl : forall a b lim m, agree_out a b lim m m.
Proof. intros a b lim m x _ _. reflexivity. Qed.

Lemma agree_out_trans : forall a b lim m1 m2 m3, agree_out a b lim m1 m2 -> agree_out a b lim m2 m3 ->
  agree_out a b lim m1 m3.
Proof. intros a b lim m1 m2 m3 A B x Hx Ho. rewrite (B x Hx Ho). apply A; assumption. Qed.

Print Assumptions fsafe_mono.
Print Assumptions fsafe_write.

(** ** The typed footprint [fsY] and the companion statement [simF]

    Choice made here (recorded in the design doc, "Footprint companion:
    status"): [fsY] is POSITIONAL, not the semantic [fsafe] the note
    proposed for YRef-free types. A semantic frame cannot be pushed through
    a load: from "[rmem] holds in every memory agreeing outside [[a, b)]"
    one cannot tell that the loaded words themselves lie outside [[a, b)],
    so a projection, a case payload or a list element would have no
    footprint. [fsY] is therefore [rflat] with every [rmem] replaced by
    [rY], which is [rmem] plus "the bytes this read takes are outside
    [[a, b)]" ([outs]) at each direct read: scalars, a string's descriptor
    and bytes, a sum's pointer and tag, a list's cell pointers and next
    links, array descriptors (elements by their own [rY]), record fields
    by theirs. The one exemption is a table header ([hdr] at [YRef], at any
    depth): its 12 bytes are read without [outs], the rows it points to by
    [rY]. So [YRef] is allowed anywhere (nothing is refused), and:
    - [fsY_rflat]: [fsY] implies [rflat] (every type);
    - [fsY_mono]: [fsY] survives [mono] growth (every type);
    - [fsY_below]: a value laid out below [a] is [fsY] (every type);
    - [fsY_fsafe], [fsY_write] (for [yfree] types, no [YRef] inside): it is
      [fsafe], and it survives any write inside [[a, b)] or above the
      bound. At [YRef] the header region is exempt, so a write to the
      headers may change the rows view; what [fsY] at [YRef te] gives is
      that the rows view read through the header in [m] is [rY] at [te]
      (the note's "rows view [fsafe] at [YA te]"). *)

(** The [k] bytes from [p] are outside [[a, b)]. Zero bytes are outside
    anything. *)
Definition outs (a b p k : N) : Prop := forall x, p <= x -> x < p + k -> x < a \/ b <= x.

(** A list's cells from [p]: each cell's next link (4 bytes at the cell)
    outside [[a, b)], each element by [R]. The element predicate is
    passed so that the type fixpoints below can use it nested. *)
Fixpoint cellsO (R : N -> gv -> Prop) (a b : N) (m : N -> byte) (p : N) (l : list gv) : Prop :=
  match l with
  | [] => True
  | x :: r => outs a b p 4 /\ R (p + payload) x /\ cellsO R a b m (ldN m p) r
  end.

(** The reads of an ol value laid out by [rmem_ty] (the raw rows of
    [YRaw]) are outside [[a, b)]; shape mismatches are [rmem_ty]'s
    business, so they are [True] here. *)
Fixpoint rtyO (a b : N) (m : N -> byte) (t : ty) (p : N) (v : gv) {struct t} : Prop :=
  match t, v with
  | TUnit, _ => True
  | TBool, _ => outs a b p 4
  | TInt, _ => outs a b p 8
  | TStr, GS s => outs a b p 8 /\ outs a b (ldN m p) (N.of_nat (String.length s))
  | TStr, _ => True
  | TProd ta tb, GT [x; y] => rtyO a b m ta p x /\ rtyO a b m tb (p + up (talign tb) (msize_ty ta)) y
  | TProd _ _, _ => True
  | TSum ta tb, GInl x => outs a b p 4 /\ outs a b (ldN m p) 4 /\ rtyO a b m ta (ldN m p + payload) x
  | TSum ta tb, GInr x => outs a b p 4 /\ outs a b (ldN m p) 4 /\ rtyO a b m tb (ldN m p + payload) x
  | TSum _ _, _ => True
  | TList te, GL l => outs a b p 4 /\ cellsO (rtyO a b m te) a b m (ldN m p) l
  | TList _, _ => True
  end.

Fixpoint fldstyO (a b : N) (m : N -> byte) (tys : list ty) (base off : N) (l : list gv) : Prop :=
  match tys, l with
  | t :: ts', x :: l' => rtyO a b m t (base + up (talign t) off) x /\ fldstyO a b m ts' base (up (talign t) off + msize_ty t) l'
  | _, _ => True
  end.

(** [rmem] with its reads outside [[a, b)], table headers exempt. *)
Fixpoint rY (a b : N) (m : N -> byte) (lim : N) (t : gty) (p : N) (v : gv) {struct t} : Prop :=
  match t, v with
  | YU, GU => True
  | YB, GB bb => (inb lim p 4 /\ ld m p 4 = (if bb then 1 else 0)%Z) /\ outs a b p 4
  | YI, GI n => (in_range n = true /\ inb lim p 8 /\ ld m p 8 = wrap I64 n) /\ outs a b p 8
  | YS, GS s => (inb lim p 8 /\ str_at m lim (ldN m p) s /\ ld m (p + 4) 4 = Z.of_nat (String.length s)) /\
                outs a b p 8 /\ outs a b (ldN m p) (N.of_nat (String.length s))
  | YT ts, GT l => flds (rY a b m lim) ts p 0 l
  | YRaw tys, GL l => exists gs, raw_row tys l gs /\ flds_ty m lim tys p 0 gs /\ fldstyO a b m tys p 0 gs
  | YSum ta tb, (GInl _ | GInr _) =>
      (inb lim p 4 /\ sumb (rY a b m lim ta) (rY a b m lim tb) m lim (ldN m p) v) /\ outs a b p 4 /\ outs a b (ldN m p) 4
  | YL te, GL l =>
      (inb lim p 4 /\ cells (rY a b m lim te) m lim (ldN m p) l) /\ outs a b p 4 /\
      cellsO (fun _ _ => True) a b m (ldN m p) l
  | YA te, (GA l | GRef _ l) => (inb lim p 8 /\ arr (rY a b m lim te) (msize te) lim (ldN m p) (ld m (p + 4) 4) l) /\ outs a b p 8
  | YV te, GL l => (inb lim p 8 /\ arr (rY a b m lim te) (msize te) lim (ldN m p) (ld m (p + 4) 4) l) /\ outs a b p 8
  | YRef te, GRef _ _ => (inb lim p 4 /\ hdr (rY a b m lim te) (msize te) m lim (ldN m p) v) /\ outs a b p 4
  | _, _ => False
  end.

(** [rflat] with [rY] for [rmem], and the direct reads outside [[a, b)]. *)
Definition fsY (a b : N) (m : N -> byte) (lim : N) (t : gty) (ws : list val) (v : gv) : Prop :=
  match t, ws, v with
  | YU, [], GU => True
  | YB, [V32 z], GB bb => z = (if bb then 1 else 0)%Z
  | YI, [V64 z], GI n => in_range n = true /\ z = wrap I64 n
  | YS, [V32 p; V32 n], GS s =>
      ((0 <= p < 2 ^ 32)%Z /\ n = Z.of_nat (String.length s) /\ str_at m lim (Z.to_N p) s) /\
      outs a b (Z.to_N p) (N.of_nat (String.length s))
  | YT ts, [V32 p], GT l => (0 <= p < 2 ^ 32)%Z /\ flds (rY a b m lim) ts (Z.to_N p) 0 l
  | YRaw tys, [V32 p], GL l =>
      (0 <= p < 2 ^ 32)%Z /\ exists gs, raw_row tys l gs /\ flds_ty m lim tys (Z.to_N p) 0 gs /\ fldstyO a b m tys (Z.to_N p) 0 gs
  | YSum ta tb, [V32 p], (GInl _ | GInr _) =>
      ((0 <= p < 2 ^ 32)%Z /\ sumb (rY a b m lim ta) (rY a b m lim tb) m lim (Z.to_N p) v) /\ outs a b (Z.to_N p) 4
  | YL te, [V32 p], GL l =>
      ((0 <= p < 2 ^ 32)%Z /\ cells (rY a b m lim te) m lim (Z.to_N p) l) /\ cellsO (fun _ _ => True) a b m (Z.to_N p) l
  | YA te, [V32 p; V32 c], (GA l | GRef _ l) =>
      (0 <= p < 2 ^ 32)%Z /\ (0 <= c < 2 ^ 32)%Z /\ arr (rY a b m lim te) (msize te) lim (Z.to_N p) c l
  | YV te, [V32 p; V32 c], GL l =>
      (0 <= p < 2 ^ 32)%Z /\ (0 <= c < 2 ^ 32)%Z /\ arr (rY a b m lim te) (msize te) lim (Z.to_N p) c l
  | YRef te, [V32 p], GRef _ _ => (0 <= p < 2 ^ 32)%Z /\ hdr (rY a b m lim te) (msize te) m lim (Z.to_N p) v
  | _, _, _ => False
  end.

(** No table inside. *)
Fixpoint yfree (t : gty) : bool :=
  match t with
  | YRef _ => false
  | YT ts => forallb yfree ts
  | YSum x y => yfree x && yfree y
  | YL x | YA x | YV x => yfree x
  | _ => true
  end.

(** The environment's entries are [fsY]. *)
Definition fenv (a b : N) (m : N -> byte) (lim : N) (ls : list val) (Es : list (gty * nat)) (vs : list gv) : Prop :=
  Forall2 (fun e v => fsY a b m lim (fst e) (lslice ls (snd e) (nflat (fst e))) v) Es vs.

(** The companion of [sim]: from [minv], a region [[a, b)] below the top
    that the static data avoids, and an environment of [fsY] entries, the
    run's result (the one [sim] describes: [grown] fixes [hp'], the stack
    fixes [ws]) is [fsY]. Stated apart from [sim] (which is unchanged) and
    combined with it by [wp_and]: [wp] describes one deterministic run. The
    data hypothesis is the one addition to the note's statement: constants
    live in the data segment, so their bytes must be outside [[a, b)] (in
    the tick, data starts at [heap_base nt], above the headers and below
    the gap). *)
Definition simF (L : prim_lib) (db : N) (Gs Rs : list (gty * nat)) (e : ge) (c : cst) (t : gty) (code : list instr)
    (c' : cst) : Prop :=
  forall M F G rho s st hp cE a b, ext c' cE -> minv L db M cE Gs Rs G rho (length (c_locals c)) hp s ->
    b <= hp -> outs a b db (N.of_nat (length (c_data cE))) ->
    fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Gs G -> fenv a b (mem_bytes (s_mem s)) hp (s_locals s) Rs rho ->
    wp M (exec F M) code s st (fun s' st' => forall hp' v ws,
      grown (length (c_locals c)) hp s hp' s' -> st' = rev ws ++ st -> geval G rho e = Some v ->
      rflat (mem_bytes (s_mem s')) hp' t ws v -> fsY a b (mem_bytes (s_mem s')) hp' t ws v).

Definition sime_f (L : prim_lib) (db : N) (e : ge) : Prop :=
  sime L db e /\
  forall Gs Rs c t code c', cexp L db Gs Rs e c = Some (t, code, c') -> simF L db Gs Rs e c t code c'.

(** [wp] is a statement about one run: two of them conjoin. *)
Lemma wp_and : forall M run code s st (P Q : state -> list val -> Prop),
  wp M run code s st P -> wp M run code s st Q -> wp M run code s st (fun s' st' => P s' st' /\ Q s' st').
Proof.
  intros M run code s st P Q HP HQ. unfold wp in *.
  destruct (seq (step M run) code s st); auto; contradiction.
Qed.

(** ** The frame lemmas of [fsY] *)

Lemma mono_ldN : forall m m' lim lim' p, mono m m' lim lim' -> p + 4 <= lim -> ldN m' p = ldN m p.
Proof. intros m m' lim lim' p Hm H. unfold ldN. rewrite (mono_ld m m' lim lim' p 4 Hm) by (cbn; lia). reflexivity. Qed.

Lemma outs_below : forall a b p k lim, inb lim p k -> lim <= a -> outs a b p k.
Proof. unfold inb, outs. intros. left. lia. Qed.

Lemma outs_above : forall a b p k, b <= p -> outs a b p k.
Proof. unfold outs. intros. right. lia. Qed.

Lemma outs_sub : forall a b p k p' k', p <= p' -> p' + k' <= p + k -> outs a b p k -> outs a b p' k'.
Proof. unfold outs. intros a b p k p' k' L1 L2 H x H1 H2. apply H; lia. Qed.

Lemma cellsO_mono : forall (R R' : N -> gv -> Prop) a b m m' lim lim', mono m m' lim lim' ->
  (forall q x, R q x -> R' q x) ->
  forall (Rc : N -> gv -> Prop) l p, cells Rc m lim p l -> cellsO R a b m p l -> cellsO R' a b m' p l.
Proof.
  intros R R' a b m m' lim lim' Hm HR Rc l. induction l as [|x r IH]; intros p Hc H; cbn [cells cellsO] in *; [exact I |].
  destruct H as [Ho [Hx Hr]]. destruct Hc as [_ [Hb [_ Hc]]]. split; [exact Ho |]. split; [apply HR, Hx |].
  rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb, payload in *; lia).
  eapply IH; eauto.
Qed.

Lemma rtyO_mono : forall t a b m m' lim lim' p v, mono m m' lim lim' -> rmem_ty m lim t p v ->
  rtyO a b m t p v -> rtyO a b m' t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros a b m m' lim lim' p v Hm Hr H;
    destruct v; cbn [rtyO rmem_ty] in *; try contradiction; try exact I; try exact H.
  - destruct Hr as [Hb _]. destruct H as [H1 H2]. split; [exact H1 |].
    rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia). exact H2.
  - destruct l as [|x [|y [|z l]]]; try contradiction; try exact I. destruct Hr as [Hx Hy]. destruct H as [H1 H2].
    split; [eapply IHa | eapply IHb]; eauto.
  - destruct Hr as [Hb [Hi Hs]]. destruct H as [H1 [H2 H3]].
    rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [exact H1 |]. split; [exact H2 |]. destruct Hs as [E Hx]. eapply IHa; eauto.
  - destruct Hr as [Hb [Hi Hs]]. destruct H as [H1 [H2 H3]].
    rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [exact H1 |]. split; [exact H2 |]. destruct Hs as [E Hx]. eapply IHb; eauto.
  - destruct Hr as [Hb Hc]. destruct H as [H1 H2]. split; [exact H1 |].
    rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    revert Hc H2. generalize (ldN m p). induction l as [|x r IHl]; intros q Hc H2; [exact I |].
    destruct Hc as [_ [Hb' [Hx Hc]]]. destruct H2 as [O1 [O2 O3]]. split; [exact O1 |].
    split; [eapply IHe; eauto |]. rewrite (mono_ldN m m' lim lim' q Hm) by (unfold inb, payload in *; lia).
    apply IHl; assumption.
Qed.

Lemma fldstyO_mono : forall tys a b m m' lim lim' base off l, mono m m' lim lim' -> flds_ty m lim tys base off l ->
  fldstyO a b m tys base off l -> fldstyO a b m' tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b m m' lim lim' base off l Hm Hf H; destruct l as [|x l];
    cbn [fldstyO flds_ty] in *; auto.
  destruct Hf as [Hx Hl]. destruct H as [H1 H2]. split; [eapply rtyO_mono; eauto | eapply IH; eauto].
Qed.

Lemma rY_rmem : forall t a b m lim p v, rY a b m lim t p v -> rmem m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v H; destruct v; cbn [rY rmem] in *; try contradiction; try exact I.
  - destruct H as [H _]; exact H.
  - destruct H as [H _]; exact H.
  - destruct H as [H _]; exact H.
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x Hx. exact (Ht _ _ _ _ _ _ Hx).
  - destruct H as [[Hb Hs] _]. split; [exact Hb |].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hs] _]. split; [exact Hb |].
    eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [[Hb Hc] _]. split; [exact Hb |]. eapply hdr_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc].
  - destruct H as [gs [Hr [Hf _]]]. exists gs. split; assumption.
Qed.

Lemma fsY_rflat : forall a b m lim t ws v, fsY a b m lim t ws v -> rflat m lim t ws v.
Proof.
  intros a b m lim t ws v H. destruct t; cbn [fsY rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [H _]; exact H.
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply flds_mono; [| exact Hf].
    apply Forall_forall. intros t _ p' x Hx. exact (rY_rmem _ _ _ _ _ _ _ Hx).
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply sumb_mono; [apply mono_refl | intros; eapply rY_rmem; eauto | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply sumb_mono; [apply mono_refl | intros; eapply rY_rmem; eauto | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [[Hp Hs] _]. split; [exact Hp |].
    eapply cells_mono; [apply mono_refl | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [apply mono_refl | intros; eapply rY_rmem; eauto | exact Hs].
  - destruct H as [Hp [gs [Hr [Hf _]]]]. split; [exact Hp |]. exists gs. split; assumption.
Qed.

Lemma rY_mono : forall t a b m m' lim lim' p v, mono m m' lim lim' -> rY a b m lim t p v -> rY a b m' lim' t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m m' lim lim' p v Hm H; destruct v; cbn [rY] in *; try contradiction; try exact I.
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
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hc]].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hc]].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    rewrite (mono_ld m m' lim lim' (p + 4) 4 Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply arr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hc]].
  - destruct H as [[Hb Hc] O]. rewrite (mono_ldN m m' lim lim' p Hm) by (unfold inb in *; lia).
    split; [| exact O]. split; [eapply mono_inb; eauto | eapply hdr_mono; [exact Hm | intros; eapply IHe; eauto | exact Hc]].
  - destruct H as [gs [Hr [Hf Ho]]]. exists gs. split; [exact Hr |].
    split; [eapply flds_ty_mono; eauto | eapply fldstyO_mono; eauto].
Qed.

Lemma fsY_mono : forall a b m m' lim lim' t ws v, mono m m' lim lim' -> fsY a b m lim t ws v -> fsY a b m' lim' t ws v.
Proof.
  intros a b m m' lim lim' t ws v Hm H. pose proof (fsY_rflat _ _ _ _ _ _ _ H) as Hr.
  destruct t; cbn [fsY rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - destruct H as [[Hp [Hn Hs]] O]. split; [| exact O]. split; [exact Hp |]. split; [exact Hn | eapply str_at_mono; eauto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply flds_mono; [| exact Hf].
    apply Forall_forall. intros t _ p' x. apply rY_mono. exact Hm.
  - destruct H as [[Hp Hs] O]. split; [| exact O]. split; [exact Hp |].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [| exact O]. split; [exact Hp |].
    eapply sumb_mono; [exact Hm | intros; eapply rY_mono; eauto | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [[Hp Hs] O]. split; [split; [exact Hp |] |].
    + eapply cells_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hs].
    + eapply cellsO_mono; [exact Hm | | exact Hs | exact O]. intros; exact I.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply arr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [exact Hm | intros; eapply rY_mono; eauto | exact Hs].
  - destruct H as [Hp [gs [Hr' [Hf Ho]]]]. split; [exact Hp |]. exists gs. split; [exact Hr' |].
    split; [eapply flds_ty_mono; eauto | eapply fldstyO_mono; eauto].
Qed.

Lemma fenv_mono : forall a b m m' lim lim' ls Es vs, mono m m' lim lim' ->
  fenv a b m lim ls Es vs -> fenv a b m' lim' ls Es vs.
Proof.
  intros a b m m' lim lim' ls Es vs Hm H. eapply Forall2_impl; [| exact H]. intros e v He. eapply fsY_mono; eauto.
Qed.

(** ** A value laid out below [a] reads nothing of [[a, b)] *)

Ltac ob := match goal with Lh : (?lim <= ?a)%N |- outs ?a _ ?p ?k =>
  apply (outs_below _ _ p k lim); [unfold inb, payload in *; lia | exact Lh] end.

Lemma cellsO_below : forall (R : N -> gv -> Prop) a b m lim l p, lim <= a -> cells R m lim p l ->
  cellsO (fun _ _ => True) a b m p l.
Proof.
  intros R a b m lim l. induction l as [|x r IH]; intros p L H; cbn [cells cellsO] in *; [exact I |].
  destruct H as [_ [Hb [_ Hc]]]. split; [ob |]. split; [exact I | eapply IH; eauto].
Qed.

Lemma rtyO_below : forall t a b m lim p v, lim <= a -> rmem_ty m lim t p v -> rtyO a b m t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros a b m lim p v L H;
    destruct v; cbn [rtyO rmem_ty] in *; try contradiction; try exact I.
  - destruct H as [Hb _]. ob.
  - destruct H as [_ [Hb _]]. ob.
  - destruct H as [Hb [[Hs _] _]]. split; ob.
  - destruct l as [|x [|y [|z l]]]; try contradiction; try exact I. destruct H as [Hx Hy]. split; eauto.
  - destruct H as [Hb [Hi [_ Hx]]]. split; [ob |]. split; [ob | eauto].
  - destruct H as [Hb [Hi [_ Hx]]]. split; [ob |]. split; [ob | eauto].
  - destruct H as [Hb Hc]. split; [ob |]. revert Hc. generalize (ldN m p). induction l as [|x r IHl]; intros q Hc; [exact I |].
    destruct Hc as [_ [Hq [Hx Hc]]]. split; [ob |]. split; [eauto | apply IHl; exact Hc].
Qed.

Lemma fldstyO_below : forall tys a b m lim base off l, lim <= a -> flds_ty m lim tys base off l -> fldstyO a b m tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b m lim base off l L H; destruct l as [|x l]; cbn [fldstyO flds_ty] in *; auto.
  destruct H as [Hx Hl]. split; [eapply rtyO_below; eauto | eapply IH; eauto].
Qed.

Lemma rmem_rY_below : forall t a b m lim p v, lim <= a -> rmem m lim t p v -> rY a b m lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b m lim p v L H; destruct v; cbn [rY rmem] in *; try contradiction; try exact I.
  - split; [exact H | destruct H as [Hb _]; ob].
  - split; [exact H | destruct H as [_ [Hb _]]; ob].
  - split; [exact H |]. destruct H as [Hb [[Hs _] _]]. split; ob.
  - eapply flds_mono; [| exact H]. eapply Forall_impl; [| exact IHts]. intros t Ht p' x. apply Ht. exact L.
  - destruct H as [Hb Hs]. split; [split; [exact Hb |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
    + destruct Hs as [Hi _]. split; ob.
  - destruct H as [Hb Hs]. split; [split; [exact Hb |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply IHa; eauto | intros; eapply IHb; eauto | exact Hs].
    + destruct Hs as [Hi _]. split; ob.
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply cells_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] |].
    split; [ob | eapply cellsO_below; eauto].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] | ob].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] | ob].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] | ob].
  - destruct H as [Hb Hc]. split; [split; [exact Hb | eapply hdr_mono; [apply mono_refl | intros; eapply IHe; eauto | exact Hc]] | ob].
  - destruct H as [gs [Hr Hf]]. exists gs. split; [exact Hr |]. split; [exact Hf | eapply fldstyO_below; eauto].
Qed.

Lemma fsY_below : forall a b m lim t ws v, lim <= a -> rflat m lim t ws v -> fsY a b m lim t ws v.
Proof.
  intros a b m lim t ws v L H. destruct t; cbn [fsY rflat] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto.
  - split; [exact H |]. destruct H as [_ [_ [Hb _]]]. ob.
  - destruct H as [Hp Hf]. split; [exact Hp |]. eapply flds_mono; [| exact Hf].
    apply Forall_forall. intros t _ p' x. apply rmem_rY_below. exact L.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply rmem_rY_below; eauto | intros; eapply rmem_rY_below; eauto | exact Hs].
    + destruct Hs as [Hi _]. ob.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply sumb_mono; [apply mono_refl | intros; eapply rmem_rY_below; eauto | intros; eapply rmem_rY_below; eauto | exact Hs].
    + destruct Hs as [Hi _]. ob.
  - destruct H as [Hp Hs]. split; [split; [exact Hp |] |].
    + eapply cells_mono; [apply mono_refl | intros; eapply rmem_rY_below; eauto | exact Hs].
    + eapply cellsO_below; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rmem_rY_below; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rmem_rY_below; eauto | exact Hs].
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | intros; eapply rmem_rY_below; eauto | exact Hs].
  - destruct H as [Hp Hs]. split; [exact Hp |].
    eapply hdr_mono; [apply mono_refl | intros; eapply rmem_rY_below; eauto | exact Hs].
  - destruct H as [Hp [gs [Hr Hf]]]. split; [exact Hp |]. exists gs. split; [exact Hr |].
    split; [exact Hf | eapply fldstyO_below; eauto].
Qed.

(** ** A table-free value survives writes inside [[a, b)] ([fsY_write])
    and is [fsafe] ([fsY_fsafe]) *)

Lemma ld_agree : forall a b lim m m2 p k, agree_out a b lim m m2 -> p + N.of_nat k <= lim ->
  outs a b p (N.of_nat k) -> ld m2 p k = ld m p k.
Proof.
  intros a b lim m m2 p k Ag L O. apply ld_ext. intros i Hi. apply Ag; [lia | apply O; lia].
Qed.

Lemma str_at_agree : forall a b lim m m2 q s, agree_out a b lim m m2 -> outs a b q (N.of_nat (String.length s)) ->
  str_at m lim q s -> str_at m2 lim q s.
Proof.
  intros a b lim m m2 q s Ag O [Hb Hr]. split; [exact Hb |]. rewrite <- Hr. apply read_bytes_ext.
  intros i Hi. apply Ag; [unfold inb in Hb; lia | apply O; lia].
Qed.

Ltac outs_by := match goal with O : outs ?a ?b ?q ?k |- outs ?a ?b ?p ?j =>
  apply (outs_sub a b q k p j); [lia | lia | exact O] end.

Ltac agr := unfold ldN; repeat match goal with Ag : agree_out ?a ?b ?lim ?m ?m2 |- context [ld ?m2 ?p ?k] =>
  rewrite (ld_agree a b lim m m2 p k Ag) by (unfold inb, ldN, payload in *; first [lia | outs_by]) end.

Lemma rty_agree : forall t a b lim m m2 p v, agree_out a b lim m m2 -> rmem_ty m lim t p v -> rtyO a b m t p v ->
  rmem_ty m2 lim t p v /\ rtyO a b m2 t p v.
Proof.
  induction t as [| | | | ta IHa tb IHb | ta IHa tb IHb | te IHe]; intros a b lim m m2 p v Ag H O;
    destruct v; cbn [rmem_ty rtyO] in *; try contradiction; try (split; exact I).
  - destruct H as [Hb E]. split; [| exact O]. split; [exact Hb |]. agr. exact E.
  - destruct H as [Hr [Hb E]]. split; [| exact O]. split; [exact Hr |]. split; [exact Hb |]. agr. exact E.
  - destruct H as [Hb [Hs E]]. destruct O as [O1 O2]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]].
    split; [eapply str_at_agree; eauto | exact E].
  - destruct l as [|x [|y [|z l]]]; try contradiction; try (split; exact I). destruct H as [Hx Hy]. destruct O as [O1 O2].
    destruct (IHa _ _ _ _ _ _ _ Ag Hx O1). destruct (IHb _ _ _ _ _ _ _ Ag Hy O2). auto.
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. unfold ldN in *. agr.
    destruct (IHa _ _ _ _ _ _ _ Ag Hx O3). split; [split; [exact Hb |] | auto].
    split; [exact Hi |]. split; [agr; exact E | auto].
  - destruct H as [Hb [Hi [E Hx]]]. destruct O as [O1 [O2 O3]]. unfold ldN in *. agr.
    destruct (IHb _ _ _ _ _ _ _ Ag Hx O3). split; [split; [exact Hb |] | auto].
    split; [exact Hi |]. split; [agr; exact E | auto].
  - destruct H as [Hb Hc]. destruct O as [O1 O2]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 |]]; revert Hc O2; generalize (Z.to_N (ld m p 4)); induction l as [|x r IHl];
      intros q Hc O2; cbn [cells cellsO] in *; try exact I; try exact Hc;
      destruct Hc as [Hn [Hq [Hx Hr]]]; destruct O2 as [P1 [P2 P3]];
      destruct (IHe _ _ _ _ _ _ _ Ag Hx P2) as [Hx' P2'].
    + split; [exact Hn |]. split; [exact Hq |]. split; [exact Hx' |]. unfold ldN. agr. apply (IHl _ Hr P3).
    + split; [exact P1 |]. split; [exact P2' |]. unfold ldN. agr. apply (IHl _ Hr P3).
Qed.

Lemma fldsty_agree : forall tys a b lim m m2 base off l, agree_out a b lim m m2 -> flds_ty m lim tys base off l ->
  fldstyO a b m tys base off l -> flds_ty m2 lim tys base off l /\ fldstyO a b m2 tys base off l.
Proof.
  induction tys as [|t tys IH]; intros a b lim m m2 base off l Ag H O; destruct l as [|x l]; cbn [flds_ty fldstyO] in *;
    try contradiction; try (split; auto; fail).
  destruct H as [Hx Hl]. destruct O as [O1 O2]. destruct (rty_agree _ _ _ _ _ _ _ _ Ag Hx O1).
  destruct (IH _ _ _ _ _ _ _ _ Ag Hl O2). auto.
Qed.

Lemma rY_write : forall t a b lim m m2 p v, yfree t = true -> agree_out a b lim m m2 -> rY a b m lim t p v ->
  rY a b m2 lim t p v.
Proof.
  intros t. induction t as [| | | | | ts IHts | ta tb IHa IHb | te IHe | te IHe | te IHe | te IHe | tys] using gty_ind';
    intros a b lim m m2 p v Yf Ag H; destruct v; cbn [rY yfree] in *; try contradiction; try exact I; try discriminate.
  - destruct H as [[Hb E] O]. split; [| exact O]. split; [exact Hb |]. agr. exact E.
  - destruct H as [[Hr [Hb E]] O]. split; [| exact O]. split; [exact Hr |]. split; [exact Hb |]. agr. exact E.
  - destruct H as [[Hb [Hs E]] [O1 O2]]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]]. split; [eapply str_at_agree; eauto | exact E].
  - revert H Yf. generalize 0. revert l. induction IHts as [|t ts Ht Hts IH]; intros l off H Yf;
      destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl].
    split; [eapply Ht; [exact Y1 | exact Ag | exact Hx] | apply IH; [exact Hl | exact Y2]].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]]. split; [exact Hi |]. split; [agr; exact E | eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hb [Hi [E Hx]]] [O1 O2]]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 | exact O2]]. split; [exact Hi |]. split; [agr; exact E | eauto].
  - destruct H as [[Hb Hc] [O1 O2]]. unfold ldN in *. agr.
    split; [split; [exact Hb |] | split; [exact O1 |]]; revert Hc O2; generalize (Z.to_N (ld m p 4)); induction l as [|x r IHl];
      intros q Hc O2; cbn [cells cellsO] in *; try exact I; try exact Hc;
      destruct Hc as [Hn [Hq [Hx Hr]]]; destruct O2 as [P1 [P2 P3]].
    + split; [exact Hn |]. split; [exact Hq |]. split; [eauto |]. unfold ldN. agr. apply (IHl _ Hr P3).
    + split; [exact P1 |]. split; [exact I |]. unfold ldN. agr. apply (IHl _ Hr P3).
  - destruct H as [[Hb Hc] O]. unfold ldN in *. agr. split; [| exact O]. split; [exact Hb |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]; intros; eauto.
  - destruct H as [[Hb Hc] O]. unfold ldN in *. agr. split; [| exact O]. split; [exact Hb |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]; intros; eauto.
  - destruct H as [[Hb Hc] O]. unfold ldN in *. agr. split; [| exact O]. split; [exact Hb |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hc]; intros; eauto.
  - destruct H as [gs [Hr [Hf Ho]]]. destruct (fldsty_agree _ _ _ _ _ _ _ _ _ Ag Hf Ho). exists gs. auto.
Qed.

Lemma fsY_write : forall a b m m2 lim t ws v, yfree t = true -> agree_out a b lim m m2 ->
  fsY a b m lim t ws v -> fsY a b m2 lim t ws v.
Proof.
  intros a b m m2 lim t ws v Yf Ag H. destruct t; cbn [fsY yfree] in *;
    repeat match goal with
    | H : match ?x with _ => _ end |- _ => destruct x; try contradiction
    end; auto; try discriminate.
  - destruct H as [[Hp [Hn Hs]] O]. split; [| exact O]. split; [exact Hp |]. split; [exact Hn | eapply str_at_agree; eauto].
  - destruct H as [Hp Hf]. split; [exact Hp |]. revert Hf Yf. generalize 0%N. revert l.
    induction ts as [|t ts IH]; intros l off H Yf; destruct l as [|x l]; cbn [flds forallb] in *; auto.
    apply andb_true_iff in Yf as [Y1 Y2]. destruct H as [Hx Hl].
    split; [eapply rY_write; [exact Y1 | exact Ag | exact Hx] | apply IH; [exact Hl | exact Y2]].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O].
    split; [| exact O]. split; [exact Hp |]. split; [exact Hi |]. split; [agr; exact E | eapply rY_write; eauto].
  - apply andb_true_iff in Yf as [Ya Yb]. destruct H as [[Hp [Hi [E Hx]]] O].
    split; [| exact O]. split; [exact Hp |]. split; [exact Hi |]. split; [agr; exact E | eapply rY_write; eauto].
  - destruct H as [[Hp Hc] O2]. split; [split; [exact Hp |] |]; revert Hc O2;
      match goal with |- cells _ _ _ ?q _ -> _ => generalize q end; induction l as [|x r IHl];
      intros q Hc O2; cbn [cells cellsO] in *; try exact I; try exact Hc;
      destruct Hc as [Hn [Hq [Hx Hr]]]; destruct O2 as [P1 [P2 P3]].
    + split; [exact Hn |]. split; [exact Hq |]. split; [eapply rY_write; eauto |]. unfold ldN. agr. apply (IHl _ Hr P3).
    + split; [exact P1 |]. split; [exact I |]. unfold ldN. agr. apply (IHl _ Hr P3).
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]; intros; eapply rY_write; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]; intros; eapply rY_write; eauto.
  - destruct H as [Hp [Hc Hs]]. split; [exact Hp |]. split; [exact Hc |].
    eapply (arr_mono _ _ m m); [apply mono_refl | | exact Hs]; intros; eapply rY_write; eauto.
  - destruct H as [Hp [gs [Hr [Hf Ho]]]]. destruct (fldsty_agree _ _ _ _ _ _ _ _ _ Ag Hf Ho).
    split; [exact Hp |]. exists gs. auto.
Qed.

Lemma fsY_fsafe : forall a b m lim t ws v, yfree t = true -> fsY a b m lim t ws v -> fsafe a b m lim t ws v.
Proof.
  intros a b m lim t ws v Yf H m' Ag. eapply fsY_rflat. eapply fsY_write; eauto.
Qed.

Print Assumptions fsY_mono.
Print Assumptions fsY_below.
Print Assumptions fsY_write.
Print Assumptions fsY_fsafe.
