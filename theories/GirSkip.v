(** * Generated code that skips strata whose inputs did not change (M6)

    [genc]'s step computes every stratum on every tick. [genm]'s step also
    carries, from the tick before, every stratum head's table, and a flag
    per declared relation saying whether its facts in this tick's database
    may differ from the last tick's (apart from this tick's inputs). A
    stratum whose relations (the ones its rules read, and its heads) are all
    unchanged keeps the heads' tables from the tick before; the others run
    as in [genc]. So a tick costs the strata its inputs and the state's last
    changes reach, like [IncrState.ist_tick]'s.

    Carried values ([nc] of them): the [k] state tables, then the [m] head
    tables of the strata ([skip_heads]), then [n] flags (one per declared
    relation, [GB]), then whether the head tables are from a tick ([GB];
    false after a load, when every stratum runs).

    Flags. A relation's flag at the start of a tick ([base_flag]): the
    carried flag, or the relation has input facts this tick, or no tick
    came before. A stratum runs when one of its relations' flags is set
    ([dirty_code]); each head's flag after it is whether it ran. The
    carried flag a tick leaves for the next ([out_flag]): the relation had
    input facts, or (a state relation) it gained or lost facts. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirInPlace.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** The generator *)

(** Definitions as global lets around [b]: [run_defs] inside an expression. *)
Fixpoint glets (ds : list ge) (b : ge) : ge :=
  match ds with [] => b | d :: ds' => XGLet d (glets ds' b) end.

Definition gtrue : ge := XConst (GB true).
Definition gfalse : ge := XConst (GB false).

(** [a || b], strictly ([b] is a global's value or a constant: no effect). *)
Definition gor (a b : ge) : ge := XIf a gtrue b.

(** Whether a raw input list (global [i]) has rows. *)
Definition nonempty_in (i : nat) : ge := XMatchL (XGlob i) gfalse gtrue.

(** The flag of a relation, from a map to the globals holding them; a
    relation with no flag counts as changed. *)
Definition flag_of (F : list (rel * nat)) (x : rel) : ge :=
  match lookup F x with Some f => XGlob f | None => gtrue end.

(** Whether any of [xs] may have changed. *)
Definition any_flag (F : list (rel * nat)) (xs : list rel) : ge :=
  fold_right (fun x acc => gor (flag_of F x) acc) gfalse xs.

(** The relations a stratum depends on: what its rules read, and its heads
    ([IncrProof.rs_rels]). *)
Definition stratum_rels (rs : list rule) : list rel :=
  dedup_rels (flat_map (fun r => body_rels (body r)) rs ++ heads rs).

(** The tables of [hs], as a tuple. *)
Definition head_tup (C : cctx) (hs : list rel) : option ge :=
  do Ts <- all_some (map (tabof C) hs); Some (XTup (map XGlob Ts)).

(** The generator's state, with each relation's flag and each head's carried
    table. *)
Record mstate : Type := mk_mstate {
  ms_g : gstate;
  ms_flags : list (rel * nat);   (* each relation's flag, as a global *)
  ms_cache : list (rel * nat);   (* each head's carried table, as a global *)
  ms_valid : nat                 (* whether the carried tables are from a tick *)
}.

(** A head's flag after its stratum: whether its table differs from the
    carried one (always, when that is not from a tick). *)
Definition head_flag (gvalid T C : nat) (ts : list ty) : ge :=
  XIf (XGlob gvalid) (XIf (XPrim (PTabEq ts) [XGlob T; XGlob C]) gfalse gtrue) gtrue.

(** [n] projections of the [n]-tuple at global [g], as definitions. *)
Definition proj_defs (n g : nat) : list ge := map (fun j => XProj n j (XGlob g)) (seq 0 n).

(** One stratum: its dirty flag (global [gd]), then the stratum's own code
    as one expression (its definitions as global lets, giving its heads'
    tables) or the carried tables (global [gd + 1]), then each head's table
    projected from it, then each head's flag. *)
Definition skip_stratum (fuel : nat) (ms : mstate) (rs : list rule) : option mstate :=
  let s := ms_g ms in
  let hs := dedup_rels (map head rs) in
  let nh := length hs in
  let gd := gs_ng s in
  let s1 := add_def s (XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels rs)) gtrue) in
  do s2 <- cg_stratum fuel s1 rs;
  do run <- head_tup (gs_ctx s2) hs;
  do Cs <- all_some (map (lookup (ms_cache ms)) hs);
  do tss <- all_some (map (tyof (gs_ctx s)) hs);
  let ds := skipn (length (gs_defs s1)) (gs_defs s2) in
  let gb := gs_ng s1 in
  let s3 := add_def s1 (XIf (XGlob gd) (glets ds run) (XTup (map XGlob Cs))) in
  let gh := gs_ng s3 in
  let s4 := mk_gstate (gs_defs s3 ++ proj_defs nh gb) (gh + nh)
                      (fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq gh nh)) (gs_ctx s3)) in
  let gf := gs_ng s4 in
  let fl := map (fun j => head_flag (ms_valid ms) (gh + j) (nth j Cs 0) (nth j tss [])) (seq 0 nh) in
  let s5 := mk_gstate (gs_defs s4 ++ fl) (gf + nh) (gs_ctx s4) in
  Some (mk_mstate s5 (combine hs (seq gf nh) ++ ms_flags ms) (ms_cache ms) (ms_valid ms)).

Fixpoint skip_strata (fuel : nat) (ms : mstate) (ss : list (list rule)) : option mstate :=
  match ss with
  | [] => Some ms
  | rs :: ss' => do ms' <- skip_stratum fuel ms rs; skip_strata fuel ms' ss'
  end.

(** The heads of the strata, in order. *)
Definition skip_heads (p : prog) : list rel := flat_map (fun rs => dedup_rels (map head rs)) (strata p).

(** The relations a state relation's next rules read. *)
Definition next_reads (rs : list rule) (h : rel) : list rel :=
  dedup_rels (flat_map (fun r => body_rels (body r)) (rules_of rs h)).

(** A state relation's keep rules ([Incr.keep_of]). *)
Definition keep_rules (rs : list rule) (h : rel) : list rule :=
  filter (fun r => match keep_of r with Some _ => true | None => false end) (rules_of rs h).

(** A state relation with keep rules, each of arity [n] and none of whose
    other literals reads the relation itself. *)
Definition anti_ok (h : rel) (n : nat) (ks : list (list string * list literal)) : bool :=
  match ks with [] => false | _ => true end &&
  forallb (fun k => Nat.eqb (length (fst k)) n &&
     forallb (fun l => match l with LPos y _ | LNeg y _ => negb (String.eqb y h) | _ => true end) (snd k)) ks.

(** One state relation's next table and its added and removed rows. When
    some keep rule has only negated literals ([KAnti cs], the facts it may
    stop keeping are those [cs] finds), as [Incr.rel_delta]:
    - [G]: the rows of the relation's other next rules;
    - [C]: the rows of [cs], each a row of the relation;
    - [K]: those of [C] that a keep rule keeps (the keep rules run with [C]
      as the relation's table, which they read only in their first literal);
    - the removed rows [R = (C \ K) \ G], and the added rows [A = G \ T].
    The next table is the relation's table [T] when [R] and [A] are empty,
    else [(T \ R) ∪ G]; with no input facts of the relation this tick, the
    deltas are [A] and [R]. Otherwise [GirGen.cgc_next]'s code. *)
Definition cgk_one (C : cctx) (rs : list rule) (h : rel) (c i : nat) (s : gstate)
    : option (gstate * list (nat * (ge * ge))) :=
  let np := nplan_of rs h in
  match np_mode np, tyof C h with
  | KAnti cs, Some ts =>
      if anti_ok h (length ts) (np_keeps np) then
        do T <- tabof C h;
        do eG <- cg_merge (fun _ => C) ts (np_gens np) XNil;
        do eC <- cg_merge (fun _ => C) ts cs XNil;
        do eK <- cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil;
        let gG := gs_ng s in let gC := S gG in let gK := S (S (S gG)) in
        let gR := S gK in let gA := S gR in let gN := S gA in
        let full := XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob T]; XGlob gR]; XGlob gG]] in
        let ds := [eG; eC; XPrim PArr [XGlob gC]; eK;
                   XPrim (PMinusRows ts) [XPrim (PMinusRows ts) [XGlob gC; XGlob gK]; XGlob gG];
                   not_in T ts (XGlob gG);
                   XMatchL (XGlob gR) (XMatchL (XGlob gA) (XGlob T) full) full] in
        let fa := dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts in
        let fd := dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts in
        Some (mk_gstate (gs_defs s ++ ds) (gs_ng s + 7) (gs_ctx s),
              [(gN, (XMatchL (XGlob i) (dec_rows (XGlob gA) ts) fa, XMatchL (XGlob i) (dec_rows (XGlob gR) ts) fd))])
      else cgc_next C rs [(h, (c, i))] s []
  | _, _ => cgc_next C rs [(h, (c, i))] s []
  end.

(** Each state relation's next table and its added and removed rows, as
    globals: [cgk_one]'s code for the relation, run only when a relation
    its next rules read may have changed; else the carried table, and
    nothing added or removed. [hs]: each state relation with its carried
    table's global and its row input's global. *)
Fixpoint skip_next (C : cctx) (gvalid : nat) (F : list (rel * nat)) (rs : list rule) (hs : list (rel * (nat * nat))) (s : gstate)
    (acc : list (nat * nat * nat)) : option (gstate * list (nat * nat * nat)) :=
  match hs with
  | [] => Some (s, acc)
  | (h, (c, i)) :: hs' =>
      let gd := gs_ng s in
      let s1 := add_def s (XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in
      do r <- cgk_one C rs h c i s1;
      match r with
      | (s2, [(gN, (ad, dl))]) =>
          let ds := skipn (length (gs_defs s1)) (gs_defs s2) in
          let gb := gs_ng s1 in
          let s3 := add_def s1 (XIf (XGlob gd) (glets ds (XTup [XGlob gN; ad; dl])) (XTup [XGlob c; XNil; XNil])) in
          let s4 := mk_gstate (gs_defs s3 ++ proj_defs 3 gb) (gs_ng s3 + 3) (gs_ctx s3) in
          skip_next C gvalid F rs hs' s4 (acc ++ [(gs_ng s3, S (gs_ng s3), S (S (gs_ng s3)))])
      | _ => None
      end
  end.

Definition genm (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel && strata_sep (strata p) []) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  let H := skip_heads p in
  let m := length H in
  let nc := k + m + n + 1 in
  do stys <- all_some (map (lookup tys) states);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let gvalid := n + k + m + n in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts =>
                                 match lookup cidx (fst ir) with
                                 | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                               (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                 | None => XPrim PArr [enc_rows (snd ir) ts]
                                 end
                             | None => XBail
                             end) ridx in
  (* each relation's flag at the start: the carried flag, or input facts now, or no tick before *)
  let bflags := map (fun q => XIf (XGlob gvalid) (gor (XGlob (n + k + m + q)) (nonempty_in q)) gtrue) (seq 0 n) in
  let C0 := mk_cctx (combine R (seq (n + nc) n)) tys in
  let s0 := mk_gstate (encs ++ bflags) (n + nc + n + n) C0 in
  let ms0 := mk_mstate s0 (combine R (seq (n + nc + n) n)) (combine H (seq (n + k) m)) gvalid in
  do ms1 <- skip_strata fuel ms0 (strata p);
  let s1 := ms_g ms1 in
  do s2n <- skip_next (gs_ctx s1) gvalid (ms_flags ms1) (next_rules p) (combine states (combine (seq n k) sins)) s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  do hT <- all_some (map (tabof (gs_ctx s2)) H);
  let sidx := combine states nexts in
  let oflags := map (fun ir => match lookup sidx (fst ir) with
                               | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                       (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                               | None => nonempty_in (snd ir)
                               end) ridx in
  let step := mk_gprog (gs_defs s2)
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ map (fun x => XGlob (snd (fst x))) nexts ++ map (fun x => XGlob (snd x)) nexts
                       ++ map (fun x => XGlob (fst (fst x))) nexts
                       ++ map XGlob hT ++ oflags ++ [gtrue])) in
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys))
                       (XTup (map XGlob (seq k k) ++ map (fun _ => XPrim PArr [XNil]) H
                              ++ map (fun _ => gtrue) R ++ [gfalse])) in
  let dump := mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys))) in
  Some (mk_gcodec step load dump R outs states).

(** ** What the carried values stand for *)

(** The state tables stand for the state; and when the head tables are from
    a tick, there is a database [d0p] (that tick's) whose strata reach
    [dfp] (of the declared arities), whose heads the head tables stand for,
    which has the state's facts of every relation whose flag is clear, and
    whose next state is the state. *)
Definition crepm (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  let k := length (states_of p) in
  let H := skip_heads p in
  let m := length H in
  let R := rsort (map rname (decls p)) in
  let n := length R in
  length t = k + m + n + 1 /\ crep p (firstn k t) s /\
  (forall q, q < n -> exists b, nth_error t (k + m + q) = Some (GB b)) /\
  exists vb, nth_error t (k + m + n) = Some (GB vb) /\
  (vb = true -> exists d0p dfp, StronglySorted flt d0p /\ run_strata fuel (strata p) d0p = Some dfp /\
     (forall r ts f, cols (decls p) r = Some ts -> In f (slice dfp r) -> length (snd f) = length ts) /\
     (forall i h, nth_error H i = Some h -> exists g, nth_error t (k + i) = Some g /\ trep dfp h g) /\
     (forall q x, nth_error R q = Some x -> nth_error t (k + m + q) = Some (GB false) -> same_on (fun y => y = x) d0p s) /\
     (forall f, In f s <-> In f (fst (apply_all dfp (next_rules p) [])))).

Lemma crepm_sorted : forall fuel p t s, crepm fuel p t s -> StronglySorted flt s.
Proof. intros fuel p t s [_ [[_ [S _]] _]]. exact S. Qed.

(** ** Proofs: helpers *)

Lemma geval_glet : forall G rho a b, geval G rho (XGLet a b) =
  match geval G rho a with Some v => geval (G ++ [v]) rho b | None => None end.
Proof. reflexivity. Qed.

Lemma glets_ok : forall ds G b, geval G [] (glets ds b) =
  match run_defs G ds with Some G' => geval G' [] b | None => None end.
Proof.
  induction ds as [|d ds IH]; intros G b; [reflexivity |]. cbn [glets]. rewrite geval_glet, run_defs_cons.
  destruct (geval G [] d); [apply IH | reflexivity].
Qed.

(** Every flag is a boolean; all are set; the clear ones are relations with
    the same facts in [d] and [dp]; the carried head tables stand for [dfp]. *)
Definition flags_ok (G : list gv) (F : list (rel * nat)) : Prop :=
  forall x f, lookup F x = Some f -> exists b, nth_error G f = Some (GB b).
Definition all_true (G : list gv) (F : list (rel * nat)) : Prop :=
  forall x f, lookup F x = Some f -> nth_error G f = Some (GB true).
Definition synced (G : list gv) (F : list (rel * nat)) (d dp : db) : Prop :=
  forall x f, lookup F x = Some f -> nth_error G f = Some (GB false) -> same_on (fun y => y = x) d dp.
Definition cached (G : list gv) (Cc : list (rel * nat)) (dfp : db) : Prop :=
  forall h c, lookup Cc h = Some c -> exists g, nth_error G c = Some g /\ trep dfp h g.

Lemma geval_gor : forall G rho a b, geval G rho (gor a b) =
  match geval G rho a with Some (GB true) => Some (GB true) | Some (GB false) => geval G rho b | _ => None end.
Proof. reflexivity. Qed.

Lemma flag_of_ok : forall G rho F x, flags_ok G F ->
  exists b, geval G rho (flag_of F x) = Some (GB b) /\
    (b = false -> exists f, lookup F x = Some f /\ nth_error G f = Some (GB false)) /\ (all_true G F -> b = true).
Proof.
  intros G rho F x HF. unfold flag_of. destruct (lookup F x) as [f|] eqn:E.
  - destruct (HF x f E) as [b Hb]. exists b. cbn [geval]. rewrite Hb. split; [reflexivity |].
    split; [intros ->; eauto |]. intros A. rewrite (A x f E) in Hb. injection Hb as <-. reflexivity.
  - exists true. split; [reflexivity |]. split; [discriminate | auto].
Qed.

Lemma any_flag_ok : forall G rho F xs, flags_ok G F ->
  exists b, geval G rho (any_flag F xs) = Some (GB b) /\
    (b = false -> forall x, In x xs -> exists f, lookup F x = Some f /\ nth_error G f = Some (GB false)) /\
    (xs <> [] -> all_true G F -> b = true).
Proof.
  intros G rho F xs HF. unfold any_flag. induction xs as [|x xs IH].
  - exists false. split; [reflexivity |]. split; [intros _ x [] | intros N; congruence].
  - destruct IH as [b' [E' [F' T']]]. destruct (flag_of_ok G rho F x HF) as [b0 [E0 [F0 T0]]].
    cbn [fold_right]. rewrite geval_gor, E0. destruct b0.
    + exists true. split; [reflexivity |]. split; [discriminate | auto].
    + exists b'. rewrite E'. split; [reflexivity |]. split.
      * intros Hb y [<- | Hy]; [exact (F0 eq_refl) | exact (F' Hb y Hy)].
      * intros _ A. specialize (T0 A). discriminate.
Qed.

Lemma proj_run_gen : forall n g l m j G, nth_error G g = Some (GT l) -> length l = n -> j + m <= n ->
  run_defs G (map (fun i => XProj n i (XGlob g)) (seq j m)) = Some (G ++ firstn m (skipn j l)).
Proof.
  intros n g l m. induction m as [|m IH]; intros j G Hg Hl Hjm.
  - cbn. rewrite app_nil_r. reflexivity.
  - cbn [seq map]. rewrite run_defs_cons, geval_proj. cbn [geval]. rewrite Hg, Hl, PeanoNat.Nat.eqb_refl.
    rewrite (nth_error_nth' l GU (n := j)) by lia.
    rewrite (IH (S j) (G ++ [nth j l GU]) (nth_error_app_l _ _ _ _ Hg) Hl ltac:(lia)).
    rewrite <- app_assoc. f_equal. f_equal. rewrite (skipn_nth l j) by lia. reflexivity.
Qed.

Lemma proj_defs_ok : forall n g l G, nth_error G g = Some (GT l) -> length l = n ->
  run_defs G (proj_defs n g) = Some (G ++ l).
Proof.
  intros n g l G Hg Hl. unfold proj_defs. rewrite (proj_run_gen n g l n 0 G Hg Hl ltac:(lia)).
  rewrite skipn_O, <- Hl, firstn_all. reflexivity.
Qed.

Lemma set_tabs_ok : forall hs a C, NoDup hs ->
  let C' := fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq a (length hs))) C in
  cc_ty C' = cc_ty C /\ (forall i x, nth_error hs i = Some x -> tabof C' x = Some (a + i)) /\
  (forall x, ~ In x hs -> tabof C' x = tabof C x).
Proof.
  induction hs as [|h hs IH]; intros a C Nd C'; subst C'.
  - cbn. split; [reflexivity |]. split; [intros i x Hi; destruct i; discriminate | auto].
  - inversion Nd as [| ? ? Hh Nd']; subst. cbn [length seq combine fold_left fst snd].
    destruct (IH (S a) (set_tab C h a) Nd') as [T [I1 I2]].
    split; [rewrite T; reflexivity |]. split.
    + intros [|i] x Hi; cbn in Hi.
      * injection Hi as <-. rewrite (I2 h Hh), tabof_set_tab, String.eqb_refl. f_equal. lia.
      * rewrite (I1 i x Hi). f_equal. lia.
    + intros x Hx. rewrite (I2 x ltac:(intros H; apply Hx; right; exact H)), tabof_set_tab.
      destruct (String.eqb x h) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity | reflexivity].
Qed.

(** Two tables of decoded rows that [tabs_eqb] finds equal hold the same rows. *)
Lemma tabs_eqb_rows : forall x y vx vy, all_some (map row_args x) = Some vx -> all_some (map row_args y) = Some vy ->
  tabs_eqb x y = true -> vx = vy.
Proof.
  induction x as [|a x IH]; intros [|b y] vx vy Hx Hy E; cbn in E; try discriminate.
  - cbn in Hx, Hy. injection Hx as <-. injection Hy as <-. reflexivity.
  - cbn in Hx, Hy. destruct (row_args a) as [va|] eqn:Ea; [| discriminate].
    destruct (all_some (map row_args x)) as [vx'|] eqn:Ex; [| discriminate]. injection Hx as <-.
    destruct (row_args b) as [vb|] eqn:Eb; [| discriminate].
    destruct (all_some (map row_args y)) as [vy'|] eqn:Ey; [| discriminate]. injection Hy as <-.
    destruct a as [| | | | la | | | | | |]; try discriminate. destruct b as [| | | | lb | | | | | |]; try discriminate.
    cbn [row_args] in Ea, Eb. rewrite (row_cmp_dec _ _ _ _ Ea Eb) in E.
    destruct (vals_cmp va vb) eqn:Ec; try discriminate.
    apply vals_cmp_eq in Ec. subst vb. f_equal. exact (IH y vx' vy' eq_refl Ey E).
Qed.

Lemma tabs_eqb_refl : forall x, tabs_eqb x x = true.
Proof.
  induction x as [|a x IH]; [reflexivity |]. cbn. unfold row_cmp.
  destruct a; try exact IH. destruct (decs l) as [u|]; [rewrite vals_cmp_refl |]; exact IH.
Qed.


(** ** Facts of relations, between databases *)

Lemma same_rows : forall x a b, same_on (fun y => y = x) a b -> StronglySorted flt a -> StronglySorted flt b ->
  map snd (slice a x) = map snd (slice b x).
Proof.
  intros x a b H Sa Sb. apply rlt_unique; [apply slice_sorted, Sa | apply slice_sorted, Sb |].
  intros vs. rewrite !in_slice. apply H. reflexivity.
Qed.

Lemma rows_same : forall x a b, map snd (slice a x) = map snd (slice b x) -> same_on (fun y => y = x) a b.
Proof. intros x a b E y vs ->. rewrite <- !in_slice, E. tauto. Qed.

Lemma same_trans : forall P a b c, same_on P a b -> same_on P b c -> same_on P a c.
Proof. intros P a b c H1 H2 x vs Hx. rewrite (H1 x vs Hx). apply H2, Hx. Qed.

Lemma same_sym : forall P a b, same_on P a b -> same_on P b a.
Proof. intros P a b H x vs Hx. symmetry. apply H, Hx. Qed.

Lemma trep_same : forall x a b g, same_on (fun y => y = x) a b -> StronglySorted flt a -> StronglySorted flt b ->
  trep a x g -> trep b x g.
Proof. intros x a b g H Sa Sb [gs [-> Hg]]. exists gs. split; [reflexivity |]. rewrite Hg. f_equal. apply same_rows; assumption. Qed.

(** A stratum keeps the facts of every other relation. *)
Lemma saturate_other : forall fuel rs d d', saturate fuel rs d = Some d' -> forall x, ~ In x (heads rs) ->
  same_on (fun y => y = x) d d'.
Proof.
  intros fuel rs d d' H x Hx y vs Ey. subst y. rewrite (saturate_parts fuel rs d d' H (x, vs)). cbn [fst]. tauto.
Qed.

Lemma arity_ty : forall C C' d, cc_ty C = cc_ty C' -> arity_ok C d -> arity_ok C' d.
Proof. intros C C' d E A r ts f Hts Hf. apply (A r ts f); [unfold tyof in *; rewrite E; exact Hts | exact Hf]. Qed.

Lemma stratum_rels_in : forall rs x, In x (stratum_rels rs) <-> rs_rels rs x.
Proof. intros rs x. unfold stratum_rels, rs_rels. apply dedup_rels_in. Qed.

Lemma hs_heads : forall rs x, In x (dedup_rels (map head rs)) <-> In x (heads rs).
Proof. intros rs x. rewrite dedup_rels_in. reflexivity. Qed.

(** Running definitions, each of which reads only earlier globals. *)
Lemma run_defs_map : forall (f : nat -> ge) (v : nat -> gv) l G,
  (forall j G', In j l -> geval (G ++ G') [] (f j) = Some (v j)) -> run_defs G (map f l) = Some (G ++ map v l).
Proof.
  intros f v l. induction l as [|a l IH]; intros G H.
  - cbn. rewrite app_nil_r. reflexivity.
  - cbn [map]. rewrite run_defs_cons. pose proof (H a [] ltac:(left; reflexivity)) as Ha. rewrite app_nil_r in Ha.
    rewrite Ha. rewrite (IH (G ++ [v a])); [rewrite <- app_assoc; reflexivity |].
    intros j G' Hj. rewrite <- app_assoc. apply H. right. exact Hj.
Qed.

Lemma gevals_globs : forall G rho Ts, (forall T, In T Ts -> nth_error G T <> None) ->
  exists vs, gevals G rho (map XGlob Ts) = Some vs /\ length vs = length Ts /\
    forall i T, nth_error Ts i = Some T -> nth_error vs i = nth_error G T.
Proof.
  intros G rho Ts H. induction Ts as [|T Ts IH].
  - exists []. split; [reflexivity |]. split; [reflexivity |]. intros i T Hi. destruct i; discriminate.
  - destruct IH as [vs [E [L N]]]; [intros T' HT'; apply H; right; exact HT' |].
    destruct (nth_error G T) as [v|] eqn:Ev; [| exfalso; apply (H T); [left; reflexivity | exact Ev]].
    exists (v :: vs). cbn [map gevals geval]. rewrite Ev, E. split; [reflexivity |]. split; [cbn; rewrite L; reflexivity |].
    intros [|i] T' Hi; cbn in Hi |- *; [injection Hi as <-; symmetry; exact Ev | exact (N i T' Hi)].
Qed.

Lemma nth_of_error : forall {A} (l : list A) n x d, nth_error l n = Some x -> nth n l d = x.
Proof. intros A l n x d H. apply List.nth_error_nth. exact H. Qed.

Lemma skipn_defs : forall (l r : list ge), skipn (length l) (l ++ r) = r.
Proof. intros l r. rewrite skipn_app, skipn_all, PeanoNat.Nat.sub_diag. reflexivity. Qed.

(** ** One stratum *)

Theorem skip_stratum_ok : forall fuel ms rs ms', 0 < fuel -> skip_stratum fuel ms rs = Some ms' ->
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\
    (forall x, tabof (gs_ctx (ms_g ms)) x <> None -> tabof (gs_ctx (ms_g ms')) x <> None) /\
    ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) ->
      (vb = true -> exists ss dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel (rs :: ss) dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         (forall h, In h (heads rs) -> ~ In h (flat_map heads ss))) ->
      forall G', run_defs G ds = Some G' ->
      exists d', saturate fuel rs d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\
        (vb = true -> forall ss dfp dp, cached G (ms_cache ms) dfp -> StronglySorted flt dp ->
           run_strata fuel (rs :: ss) dp = Some dfp -> synced G (ms_flags ms) d dp ->
           (forall h, In h (heads rs) -> ~ In h (flat_map heads ss)) ->
           exists dp', saturate fuel rs dp = Some dp' /\ run_strata fuel ss dp' = Some dfp /\
             StronglySorted flt dp' /\ synced G' (ms_flags ms') d' dp').
Proof.
  intros fuel [s F Cc gv] rs ms' Hfu Hs. unfold skip_stratum in Hs. cbn [ms_g ms_flags ms_cache ms_valid] in *.
  cbv zeta in Hs.
  set (hs := dedup_rels (map head rs)) in *.
  set (nh := length hs) in *.
  set (gd := gs_ng s) in *.
  set (anyf := XIf (XGlob gv) (any_flag F (stratum_rels rs)) gtrue) in *.
  set (s1 := add_def s anyf) in *.
  destruct (cg_stratum fuel s1 rs) as [s2|] eqn:Hs2; [| discriminate]. cbn [obind] in Hs.
  destruct (head_tup (gs_ctx s2) hs) as [run|] eqn:Hrun; [| discriminate]. cbn [obind] in Hs.
  destruct (all_some (map (lookup Cc) hs)) as [Cs|] eqn:HCs; [| discriminate]. cbn [obind] in Hs.
  destruct (all_some (map (tyof (gs_ctx s)) hs)) as [tss|] eqn:Htss; [| discriminate]. cbn [obind] in Hs.
  injection Hs as <-. cbn [ms_g ms_flags ms_cache ms_valid add_def gs_defs gs_ng gs_ctx s1]. change (gs_ng s) with gd.
  assert (Nd : NoDup hs) by apply dedup_rels_nodup.
  assert (LCs : length Cs = nh) by (rewrite (all_some_length' _ _ _ HCs); reflexivity).
  set (ds := skipn (length (gs_defs s1)) (gs_defs s2)) in *.
  set (blk := XIf (XGlob gd) (glets ds run) (XTup (map XGlob Cs))) in *.
  set (C' := fold_left (fun C hj => set_tab C (fst hj) (snd hj)) (combine hs (seq (S (S gd)) nh)) (gs_ctx s)) in *.
  set (fl := map (fun j => head_flag gv (S (S gd) + j) (nth j Cs 0) (nth j tss [])) (seq 0 nh)) in *.
  destruct (set_tabs_ok hs (S (S gd)) (gs_ctx s) Nd) as [CT [CI CO]]. fold nh C' in CT, CI, CO.
  exists ([anyf; blk] ++ proj_defs nh (S gd) ++ fl).
  split; [rewrite <- !app_assoc; reflexivity |].
  split; [unfold proj_defs, fl; rewrite !length_app, !length_map, !length_seq; cbn [length]; lia |].
  split; [exact CT |].
  split.
  { intros x Hx. destruct (in_dec string_dec x hs) as [Hin | Hin].
    - destruct (In_nth_error hs x Hin) as [i Hi]. rewrite (CI i x Hi). discriminate.
    - rewrite (CO x Hin). exact Hx. }
  split; [reflexivity |]. split; [reflexivity |].
  intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'.
  rewrite run_defs_app in HG'. cbn [run_defs] in HG'.
  (* the dirty flag *)
  destruct (any_flag_ok G [] F (stratum_rels rs) Hfl) as [b0 [Eb0 [Fb0 _]]].
  set (bd := if vb then b0 else true).
  assert (Ea : geval G [] anyf = Some (GB bd)).
  { unfold anyf. rewrite geval_if. cbn [geval]. rewrite Hvb. unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
  rewrite Ea in HG'.
  set (G1 := G ++ [GB bd]) in *.
  assert (LG1 : length G1 = S gd) by (unfold G1; rewrite length_app, HG; cbn; lia).
  assert (HG1 : nth_error G1 gd = Some (GB bd)) by (unfold G1; rewrite nth_error_app2, HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
  (* the heads' tables: computed, or carried *)
  assert (Hblk : exists vals d', geval G1 [] blk = Some (GT vals) /\ length vals = nh /\
            saturate fuel rs d = Some d' /\ StronglySorted flt d' /\
            forall j h, nth_error hs j = Some h -> exists l, nth_error vals j = Some (GA l) /\ trep d' h (GA l) /\
              (forall ts f, tyof (gs_ctx s) h = Some ts -> In f (slice d' h) -> length (snd f) = length ts)).
  { unfold blk. rewrite geval_if. replace (geval G1 [] (XGlob gd)) with (Some (GB bd)) by (symmetry; exact HG1). destruct bd eqn:Ebd.
    - (* run the stratum *)
      destruct (cg_stratum_ok fuel s1 rs s2 Hfu Hs2) as [ds' [Hds' [Hng' [Hty' [Hdom' Hsem']]]]].
      assert (Eds : ds = ds') by (unfold ds; rewrite Hds'; apply skipn_defs). rewrite Eds.
      rewrite glets_ok.
      destruct (run_defs G1 ds') as [G1'|] eqn:HG1'.
      2: { exfalso. unfold blk in HG'. rewrite geval_if in HG'. cbn [geval] in HG'.
           rewrite HG1, glets_ok, Eds, HG1' in HG'. discriminate. }
      destruct (Hsem' G1 d ltac:(rewrite LG1; reflexivity) (tabs_ok_app G _ (gs_ctx s) d Ht) Ha Sd G1' HG1')
        as [d' [Hsat [Sd' [LG1' [Ht' Ha']]]]].
      unfold head_tup in Hrun. destruct (all_some (map (tabof (gs_ctx s2)) hs)) as [Ts|] eqn:HTs; [| discriminate].
      cbn [obind] in Hrun. injection Hrun as <-.
      destruct (gevals_globs G1' [] Ts) as [vals [Ev [Lv Nv]]].
      { intros T HT. apply In_nth_error in HT as [i Hi].
        assert (Li : i < length hs) by (rewrite <- (all_some_length' _ _ _ HTs); eapply nth_error_Some_length'; eauto).
        destruct (nth_error hs i) as [h|] eqn:Hh; [| apply nth_error_None in Hh; lia].
        destruct (all_some_nth _ hs Ts i h HTs Hh) as [T' [ET' Ni]]. rewrite Hi in Ni. injection Ni as ->.
        destruct (Ht' h T' ET') as [g [Hg _]]. congruence. }
      rewrite geval_tup, Ev. exists vals, d'. split; [reflexivity |].
      split; [rewrite Lv, (all_some_length' _ _ _ HTs); reflexivity |].
      split; [exact Hsat |]. split; [exact Sd' |].
      intros j h Hj. destruct (all_some_nth _ hs Ts j h HTs Hj) as [T [ET NT]].
      destruct (Ht' h T ET) as [g [Hg Hrep]]. destruct Hrep as [l [-> Hl]].
      exists l. split; [rewrite (Nv j T NT); exact Hg |]. split; [exists l; split; [reflexivity | exact Hl] |].
      intros ts f Hts Hf. apply (Ha' h ts f); [unfold tyof in *; rewrite Hty'; cbn [gs_ctx s1 add_def]; exact Hts | exact Hf].
    - (* carried: the stratum's relations kept their facts *)
      assert (Evb : vb = true) by (unfold bd in Ebd; destruct vb; [reflexivity | discriminate]).
      assert (Eb0' : b0 = false) by (unfold bd in Ebd; rewrite Evb in Ebd; exact Ebd).
      destruct (Hpre Evb) as [ss [dfp [dp [Hca [Hadp [Sdp [Hrs [Hsy Hsep]]]]]]]].
      cbn [run_strata] in Hrs. destruct (saturate fuel rs dp) as [dp1|] eqn:Hsat1; [| discriminate].
      assert (Hsame : same_on (rs_rels rs) d dp).
      { intros x vs Hx. rewrite <- stratum_rels_in in Hx.
        destruct (Fb0 Eb0' x Hx) as [f [Hf Gf]]. exact (Hsy x f Hf Gf x vs eq_refl). }
      pose proof (saturate_ref_frame fuel rs d dp Sd Sdp Hsame) as Hfr.
      rewrite <- !saturate_eq, Hsat1 in Hfr.
      destruct (saturate fuel rs d) as [d1|] eqn:Hsat; [| contradiction].
      assert (Sd1 : StronglySorted flt d1) by exact (saturate_sorted' _ _ _ _ Sd Hsat).
      assert (Sdp1 : StronglySorted flt dp1) by exact (saturate_sorted' _ _ _ _ Sdp Hsat1).
      assert (Sdfp : StronglySorted flt dfp) by exact (run_strata_sorted _ _ _ _ Sdp1 Hrs).
      destruct (run_strata_frozen fuel ss dp1 dfp Hrs) as [_ Hfz].
      assert (Hhead : forall h, In h hs -> same_on (fun y => y = h) d1 dfp).
      { intros h Hh x vs ->. rewrite (Hfr h vs ltac:(unfold rs_rels; apply in_app_iff; right; apply hs_heads; exact Hh)).
        apply Hfz. apply Hsep. apply hs_heads. exact Hh. }
      destruct (gevals_globs G1 [] Cs) as [vals [Ev [Lv Nv]]].
      { intros c Hc. apply In_nth_error in Hc as [i Hi].
        assert (Li : i < length hs) by (apply nth_error_Some_length' in Hi; rewrite LCs in Hi; exact Hi).
        destruct (nth_error hs i) as [h|] eqn:Hh; [| apply nth_error_None in Hh; lia].
        destruct (all_some_nth _ hs Cs i h HCs Hh) as [c' [Ec Ni]]. rewrite Hi in Ni. injection Ni as ->.
        destruct (Hca h c' Ec) as [g [Hg _]]. unfold G1. rewrite (nth_error_app_l _ _ _ _ Hg). discriminate. }
      rewrite geval_tup, Ev. exists vals, d1. split; [reflexivity |]. split; [rewrite Lv; exact LCs |].
      split; [reflexivity |]. split; [exact Sd1 |].
      intros j h Hj. destruct (all_some_nth _ hs Cs j h HCs Hj) as [c [Ec Nc]].
      destruct (Hca h c Ec) as [g [Hg Hrep]].
      assert (Hj' : In h hs) by exact (nth_error_In _ _ Hj).
      pose proof (trep_same h dfp d1 g (same_sym _ _ _ (Hhead h Hj')) Sdfp Sd1 Hrep) as Hrep1.
      destruct Hrep1 as [l [-> Hl]]. exists l.
      split; [rewrite (Nv j c Nc); unfold G1; apply nth_error_app_l, Hg |].
      split; [exists l; split; [reflexivity | exact Hl] |].
      intros ts f Hts Hf. apply (Hadp h ts f Hts).
      destruct f as [x vs]. apply filter_In in Hf as [Hf Ex]. cbn in Ex. apply String.eqb_eq in Ex. subst x.
      apply filter_In. split; [apply (Hhead h Hj' h vs eq_refl), Hf | cbn; apply String.eqb_refl]. }
  destruct Hblk as [vals [d' [Eblk [Lvals [Hsat [Sd' Hvals]]]]]].
  rewrite Eblk in HG'. cbv beta iota in HG'.
  set (G2 := G1 ++ [GT vals]) in *.
  assert (LG2 : length G2 = S (S gd)) by (unfold G2; rewrite length_app, LG1; cbn; lia).
  rewrite run_defs_app, (proj_defs_ok nh (S gd) vals G2 ltac:(unfold G2; rewrite nth_error_app2, LG1, PeanoNat.Nat.sub_diag by lia; reflexivity) Lvals) in HG'.
  (* the heads' flags *)
  set (v := fun j => match vb with
                     | false => GB true
                     | true => match nth_error vals j, nth_error G (nth j Cs 0) with
                               | Some (GA x), Some (GA y) => GB (negb (tabs_eqb x y))
                               | _, _ => GU
                               end
                     end).
  assert (Hfl' : run_defs (G2 ++ vals) fl = Some ((G2 ++ vals) ++ map v (seq 0 nh))).
  { apply run_defs_map. intros j G'' Hj. apply in_seq in Hj as [_ Hj]. cbn [plus] in Hj.
    unfold head_flag. rewrite geval_if.
    assert (Hgv : nth_error ((G2 ++ vals) ++ G'') gv = Some (GB vb)).
    { apply nth_error_app_l, nth_error_app_l. unfold G2, G1. apply nth_error_app_l, nth_error_app_l, Hvb. }
    replace (geval ((G2 ++ vals) ++ G'') [] (XGlob gv)) with (Some (GB vb)) by (symmetry; exact Hgv).
    destruct vb; [| reflexivity].
    rewrite geval_if, geval_prim. cbn [gevals geval].
    rewrite (nth_error_app_l (G2 ++ vals) G'' (S (S gd) + j) (nth j vals GU)).
    2: { rewrite nth_error_app2, LG2 by lia. replace (S (S gd) + j - S (S gd)) with j by lia.
         apply nth_error_nth'. lia. }
    destruct (nth_error hs j) as [h|] eqn:Hh; [| apply nth_error_None in Hh; lia].
    destruct (Hvals j h Hh) as [l [Nl _]].
    destruct (all_some_nth _ hs Cs j h HCs Hh) as [c [Ec Nc]].
    rewrite (nth_of_error _ _ _ _ Nc).
    destruct (Hpre eq_refl) as [ss [dfp [dp [Hca _]]]].
    destruct (Hca h c Ec) as [g [Hg [ly [-> _]]]].
    assert (Hc2 : nth_error ((G2 ++ vals) ++ G'') c = Some (GA ly)).
    { apply nth_error_app_l, nth_error_app_l. unfold G2, G1. apply nth_error_app_l, nth_error_app_l, Hg. }
    rewrite Hc2. rewrite (nth_of_error _ _ _ _ Nl). unfold v. rewrite Nl, (nth_of_error _ _ _ _ Nc), Hg.
    cbn [prim_sem tab_rows]. destruct (tabs_eqb l ly); reflexivity. }
  rewrite Hfl' in HG'. injection HG' as <-.
  set (Gf := (G2 ++ vals) ++ map v (seq 0 nh)).
  assert (Hpref : forall x g, nth_error G x = Some g -> nth_error Gf x = Some g).
  { intros x g Hx. unfold Gf, G2, G1. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (Hval : forall j g, nth_error vals j = Some g -> nth_error Gf (S (S gd) + j) = Some g).
  { intros j g Hj. unfold Gf. apply nth_error_app_l. rewrite nth_error_app2, LG2 by lia.
    replace (S (S gd) + j - S (S gd)) with j by lia. exact Hj. }
  assert (Hflag : forall j, j < nh -> nth_error Gf (S (S (gd + nh)) + j) = Some (v j)).
  { intros j Hj. unfold Gf. rewrite nth_error_app2 by (rewrite length_app, LG2, Lvals; lia).
    rewrite length_app, LG2, Lvals. match goal with |- nth_error _ ?k = _ => replace k with j by lia end.
    rewrite nth_error_map, nth_error_seq' by exact Hj. reflexivity. }
  assert (Hnh : forall x, ~ In x hs -> ~ In x (heads rs)) by (intros x Hx H; apply Hx, hs_heads, H).
  exists d'. split; [exact Hsat |]. split; [exact Sd' |].
  split; [unfold Gf; rewrite !length_app, LG2, Lvals, length_map, length_seq; lia |].
  split.
  { (* the tables *)
    intros r T ET. destruct (in_dec string_dec r hs) as [Hin | Hin].
    - destruct (In_nth_error hs r Hin) as [j Hj]. rewrite (CI j r Hj) in ET. injection ET as <-.
      destruct (Hvals j r Hj) as [l [Nl [Hrep _]]]. exists (GA l). split; [exact (Hval j _ Nl) | exact Hrep].
    - rewrite (CO r Hin) in ET. destruct (Ht r T ET) as [g [Hg Hrep]]. exists g. split; [exact (Hpref T g Hg) |].
      exact (trep_same r d d' g (saturate_other fuel rs d d' Hsat r (Hnh r Hin)) Sd Sd' Hrep). }
  split.
  { (* arities *)
    intros r ts f Hts Hf. unfold tyof in Hts. rewrite CT in Hts. fold (tyof (gs_ctx s) r) in Hts.
    destruct (in_dec string_dec r hs) as [Hin | Hin].
    - destruct (In_nth_error hs r Hin) as [j Hj]. destruct (Hvals j r Hj) as [l [_ [_ Har]]]. exact (Har ts f Hts Hf).
    - apply (Ha r ts f Hts). destruct f as [x vs]. apply filter_In in Hf as [Hf Ex]. cbn in Ex.
      apply String.eqb_eq in Ex. subst x. apply filter_In. split; [| cbn; apply String.eqb_refl].
      apply (saturate_other fuel rs d d' Hsat r (Hnh r Hin) r vs eq_refl), Hf. }
  split.
  { (* the flags *)
    intros x f Hf. rewrite lookup_app in Hf. destruct (lookup (combine hs (seq (S (S (gd + nh))) nh)) x) as [f'|] eqn:Ex.
    - injection Hf as <-. apply (lookup_combine_seq hs (S (S (gd + nh))) x Nd f') in Ex as [j [Hj ->]].
      rewrite (Hflag j ltac:(apply nth_error_Some_length' in Hj; exact Hj)). unfold v.
      destruct vb; [| eauto].
      destruct (Hvals j x Hj) as [l [Nl _]]. rewrite Nl.
      destruct (all_some_nth _ hs Cs j x HCs Hj) as [c [Ec Nc]]. rewrite (nth_of_error _ _ _ _ Nc).
      destruct (Hpre eq_refl) as [ss [dfp [dp [Hca _]]]]. destruct (Hca x c Ec) as [g [Hg [ly [-> _]]]]. rewrite Hg. eauto.
    - destruct (Hfl x f Hf) as [b Hb]. exists b. exact (Hpref f _ Hb). }
  (* the facts that stayed the same *)
  intros Evb ss dfp dp Hca Sdp Hrs2 Hsy Hsep. cbn [run_strata] in Hrs2.
  destruct (saturate fuel rs dp) as [dp'|] eqn:Hsat'; [| discriminate].
  assert (Sdp' : StronglySorted flt dp') by exact (saturate_sorted' _ _ _ _ Sdp Hsat').
  assert (Sdfp : StronglySorted flt dfp) by exact (run_strata_sorted _ _ _ _ Sdp' Hrs2).
  destruct (run_strata_frozen fuel ss dp' dfp Hrs2) as [_ Hfz].
  exists dp'. split; [reflexivity |]. split; [exact Hrs2 |]. split; [exact Sdp' |].
  intros x f Hf Hff. rewrite lookup_app in Hf. destruct (lookup (combine hs (seq (S (S (gd + nh))) nh)) x) as [f'|] eqn:Ex.
  - injection Hf as <-. apply (lookup_combine_seq hs (S (S (gd + nh))) x Nd f') in Ex as [j [Hj ->]].
    rewrite (Hflag j ltac:(apply nth_error_Some_length' in Hj; exact Hj)) in Hff. injection Hff as Hv.
    unfold v in Hv. rewrite Evb in Hv.
    destruct (Hvals j x Hj) as [l [Nl [Hrep _]]]. rewrite Nl in Hv.
    destruct (all_some_nth _ hs Cs j x HCs Hj) as [c [Ec Nc]]. rewrite (nth_of_error _ _ _ _ Nc) in Hv.
    destruct (Hca x c Ec) as [g [Hg Hrc]]. rewrite Hg in Hv. destruct Hrc as [ly [-> Hly]].
    destruct (tabs_eqb l ly) eqn:Eq; [| discriminate].
    destruct Hrep as [l' [El Hl']]. injection El as <-.
    pose proof (tabs_eqb_rows _ _ _ _ Hl' Hly Eq) as Erows.
    apply (same_trans _ d' dfp dp'); [apply rows_same, Erows |].
    intros y vs ->. symmetry. apply Hfz. apply Hsep. apply hs_heads. exact (nth_error_In _ _ Hj).
  - destruct (in_dec string_dec x hs) as [Hin | Hin].
    + exfalso. destruct (In_nth_error hs x Hin) as [j Hj].
      assert (E : lookup (combine hs (seq (S (S (gd + nh))) nh)) x = Some (S (S (gd + nh)) + j))
        by (apply (lookup_combine_seq hs (S (S (gd + nh))) x Nd); eauto).
      congruence.
    + assert (Hff' : nth_error G f = Some (GB false)).
      { destruct (Hfl x f Hf) as [b Hb]. rewrite (Hpref f _ Hb) in Hff. injection Hff as ->. exact Hb. }
      apply (same_trans _ d' d dp'); [apply same_sym, (saturate_other fuel rs d d' Hsat x (Hnh x Hin)) |].
      apply (same_trans _ d dp dp'); [exact (Hsy x f Hf Hff') | exact (saturate_other fuel rs dp dp' Hsat' x (Hnh x Hin))].
Qed.


(** ** All strata *)

Lemma cached_app : forall G G' Cc dfp, cached G Cc dfp -> cached (G ++ G') Cc dfp.
Proof. intros G G' Cc dfp H h c Hc. destruct (H h c Hc) as [g [Hg Hr]]. exists g. split; [apply nth_error_app_l, Hg | exact Hr]. Qed.

Theorem skip_strata_ok : forall fuel ss ms ms', 0 < fuel -> skip_strata fuel ms ss = Some ms' ->
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\
    (forall x, tabof (gs_ctx (ms_g ms)) x <> None -> tabof (gs_ctx (ms_g ms')) x <> None) /\
    ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) ->
      (vb = true -> exists dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         strata_sep ss [] = true) ->
      forall G', run_defs G ds = Some G' ->
      exists d', run_strata fuel ss d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\
        (vb = true -> forall dfp dp, cached G (ms_cache ms) dfp -> arity_ok (gs_ctx (ms_g ms)) dfp ->
           StronglySorted flt dp -> run_strata fuel ss dp = Some dfp -> synced G (ms_flags ms) d dp ->
           strata_sep ss [] = true -> synced G' (ms_flags ms') d' dfp).
Proof.
  intros fuel ss. induction ss as [|rs ss IH]; intros ms ms' Hfu Hc; cbn [skip_strata] in Hc.
  - injection Hc as <-. exists []. rewrite app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'. cbn in HG'. injection HG' as <-. exists d. cbn [run_strata].
    split; [reflexivity |]. split; [exact Sd |]. split; [exact HG |]. split; [exact Ht |]. split; [exact Ha |].
    split; [exact Hfl |]. intros _ dfp0 dp0 _ _ _ Hr Hsy _. cbn in Hr. injection Hr as <-. exact Hsy.
  - destruct (skip_stratum fuel ms rs) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hc.
    destruct (skip_stratum_ok fuel ms rs ms1 Hfu Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 [Hca1 [Hva1 Hsem1]]]]]]].
    destruct (IH ms1 ms' Hfu Hc) as [ds2 [Hds2 [Hng2 [Hty2 [Hdom2 [Hca2 [Hva2 Hsem2]]]]]]].
    exists (ds1 ++ ds2). split; [rewrite Hds2, Hds1, app_assoc; reflexivity |].
    split; [rewrite Hng2, Hng1, length_app; lia |]. split; [rewrite Hty2, Hty1; reflexivity |].
    split; [auto |]. split; [rewrite Hca2, Hca1; reflexivity |]. split; [rewrite Hva2, Hva1; reflexivity |].
    intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'. rewrite run_defs_app in HG'.
    destruct (run_defs G ds1) as [G1|] eqn:HG1; [| discriminate].
    assert (Hpre1 : vb = true -> exists ss' dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
              StronglySorted flt dp /\ run_strata fuel (rs :: ss') dp = Some dfp /\ synced G (ms_flags ms) d dp /\
              (forall h, In h (heads rs) -> ~ In h (flat_map heads ss'))).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep]]]]]]].
      exists ss, dfp, dp. split; [exact Hca |]. split; [exact Had |]. split; [exact Sdp |]. split; [exact Hr |].
      split; [exact Hsy |]. intros h Hh. exact (proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)). }
    destruct (Hsem1 G d vb HG Ht Ha Sd Hfl Hvb Hpre1 G1 HG1) as [d1 [Hsat [Sd1 [LG1 [Ht1 [Ha1 [Hfl1 Hsy1]]]]]]].
    destruct (run_defs_prefix ds1 G G1 HG1) as [G0 EG1].
    assert (Hvb1 : nth_error G1 (ms_valid ms1) = Some (GB vb)) by (rewrite Hva1, EG1; apply nth_error_app_l, Hvb).
    assert (Hpre2 : vb = true -> exists dfp dp, cached G1 (ms_cache ms1) dfp /\ arity_ok (gs_ctx (ms_g ms1)) dfp /\
              StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G1 (ms_flags ms1) d1 dp /\
              strata_sep ss [] = true).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep]]]]]]].
      destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)))
        as [dp' [_ [Hr' [Sdp' Hsy']]]].
      exists dfp, dp'. split; [rewrite Hca1, EG1; apply cached_app, Hca |].
      split; [apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |].
      split; [exact Sdp' |]. split; [exact Hr' |]. split; [exact Hsy' |]. exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep))). }
    destruct (Hsem2 G1 d1 vb LG1 Ht1 Ha1 Sd1 Hfl1 Hvb1 Hpre2 G' HG') as [d2 [Hr2 [Sd2 [LG' [Ht2 [Ha2 [Hfl2 Hsy2]]]]]]].
    exists d2. cbn [run_strata]. rewrite Hsat. split; [exact Hr2 |]. split; [exact Sd2 |]. split; [exact LG' |].
    split; [exact Ht2 |]. split; [exact Ha2 |]. split; [exact Hfl2 |].
    intros Evb dfp dp Hca Had Sdp Hr Hsy Hsep. cbn [run_strata] in Hr.
    destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)))
      as [dp' [Hsat' [Hr' [Sdp' Hsy']]]].
    apply (Hsy2 Evb dfp dp'); [rewrite Hca1, EG1; apply cached_app, Hca | apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |
                              exact Sdp' | exact Hr' | exact Hsy' | exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep)))].
Qed.


(** ** The next state *)

(** A state relation's next table and deltas, as globals. *)
Definition skip_entry (rs : list rule) (d : db) (G' : list gv) (h : rel) (ts : list ty) (cvs : list (list value))
    (e : nat * nat * nat) : Prop :=
  let '(gN, ga, gl) := e in
  exists ol ovs, nth_error G' gN = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
    StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts) ovs /\
    (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
    (exists vr, nth_error G' ga = Some (raw_rows vr) /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs ovs /\ ~ In vs cvs) /\
    (exists vr, nth_error G' gl = Some (raw_rows vr) /\ StronglySorted rlt vr /\ forall vs, In vs vr <-> In vs cvs /\ ~ In vs ovs).

Lemma next_reads_in : forall rs h r x, In r (rules_of rs h) -> In x (body_rels (body r)) -> In x (next_reads rs h).
Proof. intros rs h r x Hr Hx. unfold next_reads. apply dedup_rels_in, in_flat_map. eauto. Qed.

(** ** A state relation's next rows from candidates ([cgk_one])

    As [IncrProof.rel_delta_spec]: the facts a keep rule with only negated
    literals may stop keeping are those its candidate rules find; the keep
    rules, which read the relation only in their first literal, are run over
    a database whose facts of the relation are the candidates ([repl]). *)

Lemma kanti_parts : forall rs h cs, np_mode (nplan_of rs h) = KAnti cs ->
  exists xs0 b0, In (xs0, b0) (np_keeps (nplan_of rs h)) /\ forallb is_neg b0 = true /\ cs = cand_rules h xs0 b0.
Proof.
  intros rs h cs H. change (mode_of h (np_keeps (nplan_of rs h)) = KAnti cs) in H. unfold mode_of in H.
  destruct (existsb (fun k => negb (nonempty (snd k))) (np_keeps (nplan_of rs h))); [discriminate |].
  destruct (find (fun k => forallb is_neg (snd k)) (np_keeps (nplan_of rs h))) as [[xs0 b0]|] eqn:Ef; [| discriminate].
  injection H as <-. apply find_some in Ef as [Hk Hn]. exists xs0, b0. auto.
Qed.

(** The facts a keep rule with only negated literals may stop keeping are
    found by its candidate rules. *)
Lemma cand_cover : forall d rs h xs0 b0, In (xs0, b0) (np_keeps (nplan_of rs h)) -> forallb is_neg b0 = true ->
  IncrProof.arity_ok d rs h ->
  forall f, In f d -> fst f = h -> ~ next_of d rs h f -> exists cr, In cr (cand_rules h xs0 b0) /\ In f (apply_rule d cr).
Proof.
  intros d rs h xs0 b0 Hk0 Hneg Ha f Hfd Hfx Hn.
  destruct (keep_match rs h (xs0, b0) f d Hk0 Ha Hfd Hfx) as [E HE]. cbn [fst] in HE.
  destruct (existsb (fun l => match l with LNeg y ps => existsb (matches E y ps) d | _ => false end) b0) eqn:Ew.
  - apply existsb_exists in Ew as [l [Hl Hw]]. destruct l as [| y ps | | |]; try discriminate.
    assert (Hd0 : distinct xs0 = true).
    { apply np_keeps_iff in Hk0 as [r [_ [_ Hr]]]. apply (keep_of_parts r xs0 b0 Hr). }
    exact (cand_complete d h xs0 b0 y ps f E Hd0 Hl Hfd Hfx HE Hw).
  - exfalso. apply Hn. apply next_of_split. left. split; [exact Hfd |]. split; [exact Hfx |].
    exists (xs0, b0). split; [exact Hk0 |]. exists E. split; [exact HE |].
    apply (neg_body_iff d b0 E Hneg). intros y ps Hl.
    destruct (existsb (matches E y ps) d) eqn:Em; [| reflexivity].
    assert (existsb (fun l => match l with LNeg y ps => existsb (matches E y ps) d | _ => false end) b0 = true)
      by (apply existsb_exists; exists (LNeg y ps); split; [exact Hl | exact Em]).
    congruence.
Qed.

Lemma cand_head : forall h xs b r, In r (cand_rules h xs b) -> head r = h.
Proof.
  intros h xs b r Hr. unfold cand_rules in Hr. apply in_flat_map in Hr as [l [_ Hl]].
  destruct l as [| y ps | | |]; try contradiction. destruct Hl as [<- | []]. reflexivity.
Qed.

Lemma next_rules_of : forall d rs h vs,
  (exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) <-> next_of d rs h (h, vs).
Proof.
  intros d rs h vs. unfold next_of, rules_of. split.
  - intros [r [Hr Hf]]. apply filter_In in Hr as [Hr E]. apply String.eqb_eq in E.
    exists r. split; [exact Hr |]. split; [exact E | apply rule_out_iff, Hf].
  - intros [r [Hr [E Hf]]]. exists r. split; [apply filter_In; split; [exact Hr | apply String.eqb_eq, E] |].
    apply rule_out_iff, Hf.
Qed.

(** The keep rules over a database whose facts of [h] are replaced. *)
Lemma keep_rules_iff : forall d' rs h vs,
  (exists r, In r (keep_rules rs h) /\ In (head r, vs) (rule_out d' r)) <->
  In (h, vs) d' /\ exists k, In k (np_keeps (nplan_of rs h)) /\ keep_sem d' (fst k) (snd k) (h, vs).
Proof.
  intros d' rs h vs. split.
  - intros [r [Hr Hf]]. unfold keep_rules, rules_of in Hr. apply filter_In in Hr as [Hr Hk].
    apply filter_In in Hr as [Hr E]. apply String.eqb_eq in E.
    destruct (keep_of r) as [[xs b]|] eqn:Ek; [| discriminate].
    apply rule_out_iff, (keep_rule_iff d' r xs b _ Ek) in Hf as [Hf [_ Hs]]. rewrite E in Hf, Hs.
    split; [exact Hf |]. exists (xs, b). split; [apply np_keeps_iff; eauto | exact Hs].
  - intros [Hf [[xs b] [Hk Hs]]]. apply np_keeps_iff in Hk as [r [Hr [E Ek]]].
    exists r. split.
    + unfold keep_rules, rules_of. apply filter_In. split; [apply filter_In; split; [exact Hr | apply String.eqb_eq, E] |].
      rewrite Ek. reflexivity.
    + rewrite E. apply rule_out_iff, (keep_rule_iff d' r xs b _ Ek). rewrite E. auto.
Qed.

Lemma keep_sem_frame : forall d1 d2 h xs b f,
  (forall l, In l b -> match l with LPos y _ | LNeg y _ => negb (String.eqb y h) | _ => true end = true) ->
  (forall x vs, x <> h -> (In (x, vs) d1 <-> In (x, vs) d2)) ->
  keep_sem d1 xs b f <-> keep_sem d2 xs b f.
Proof.
  intros d1 d2 h xs b f Hb Hd. unfold keep_sem.
  assert (He : forall E E', In E' (eval_body d1 b E) <-> In E' (eval_body d2 b E)).
  { intros E E'. apply eval_body_ext. intros x ps vs [Hl | Hl]; apply Hd; intros ->;
      specialize (Hb _ Hl); cbn in Hb; rewrite String.eqb_refl in Hb; discriminate. }
  split; intros [E [HE [E' H']]]; exists E; split; auto; exists E'; apply He; auto.
Qed.

Definition repl (d : db) (h : rel) (rows : list (list value)) : db :=
  norm (filter (fun f => negb (String.eqb (fst f) h)) d ++ map (fun vs => (h, vs)) rows).

Lemma repl_in : forall d h rows x vs, In (x, vs) (repl d h rows) <-> (x <> h /\ In (x, vs) d) \/ (x = h /\ In vs rows).
Proof.
  intros d h rows x vs. unfold repl. rewrite (proj1 (norm_spec _)), in_app_iff, filter_In, in_map_iff. cbn [fst]. split.
  - intros [[Hin E] | [ws [Eq Hw]]].
    + left. split; [| exact Hin]. intros ->. rewrite String.eqb_refl in E. discriminate.
    + right. injection Eq as -> ->. auto.
  - intros [[Hx Hin] | [-> Hw]].
    + left. split; [exact Hin |]. apply negb_true_iff, String.eqb_neq, Hx.
    + right. exists vs. auto.
Qed.

Lemma repl_sorted : forall d h rows, StronglySorted flt (repl d h rows).
Proof. intros. apply norm_spec. Qed.

(** The set reasoning of [Incr.rel_delta] with candidates. *)
Lemma kanti_sets : forall (Hs Gs Cs Ks Rs kp nx : list value -> Prop),
  (forall vs, nx vs <-> (Hs vs /\ kp vs) \/ Gs vs) ->
  (forall vs, Ks vs <-> Cs vs /\ kp vs) ->
  (forall vs, Cs vs -> Hs vs) ->
  (forall vs, Hs vs -> ~ nx vs -> Cs vs) ->
  (forall vs, Rs vs <-> (Cs vs /\ ~ Ks vs) /\ ~ Gs vs) ->
  (forall vs, nx vs \/ ~ nx vs) ->
  (forall vs, Rs vs <-> Hs vs /\ ~ nx vs) /\ (forall vs, nx vs <-> (Hs vs /\ ~ Rs vs) \/ Gs vs).
Proof.
  intros Hs Gs Cs Ks Rs kp nx N1 Kc Cs1 Cc Rd Dn.
  assert (R1 : forall vs, Rs vs <-> Hs vs /\ ~ nx vs).
  { intros vs. rewrite Rd. split.
    - intros [[Hc Hk] Hg]. split; [apply Cs1, Hc |]. intros Hn. apply N1 in Hn as [[_ Hp] | Hn]; [apply Hk, Kc; auto | auto].
    - intros [Hh Hn]. split; [split |].
      + apply Cc; auto.
      + intros Hk. apply Kc in Hk as [_ Hp]. apply Hn, N1. left. auto.
      + intros Hg. apply Hn, N1. right. exact Hg. }
  split; [exact R1 |]. intros vs. split.
  - intros Hn. destruct (proj1 (N1 vs) Hn) as [[Hh _] | Hg]; [left | right; exact Hg].
    split; [exact Hh |]. intros Hr. apply R1 in Hr as [_ Hr]. auto.
  - intros [[Hh Hr] | Hg]; [| apply N1; right; exact Hg].
    destruct (Dn vs) as [Hn | Hn]; [exact Hn |]. exfalso. apply Hr, R1. auto.
Qed.

Ltac nthk k := rewrite <- ?app_assoc; rewrite nth_error_app2 by lia;
  match goal with |- context [?a - ?b] => replace (a - b) with k by lia end; reflexivity.

Lemma cgk_one_ok : forall C rs h c i s s' nexts,
  cgk_one C rs h c i s = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = [] ++ tl /\ length tl = length [(h, (c, i))] /\
    forall G d, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d ->
    forall G', run_defs G ds = Some G' -> forall Gf, (exists x, Gf = G' ++ x) ->
    forall j h0 c0 i0 ts cs cvs ivs, nth_error [(h, (c, i))] j = Some (h0, (c0, i0)) -> tyof C h0 = Some ts ->
      nth_error G c0 = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
      nth_error G i0 = Some (raw_rows ivs) -> (forall vs, In (h0, vs) d <-> In vs cvs \/ In vs ivs) ->
      exists e, nth_error tl j = Some e /\ next_entry rs d G' h0 ts cvs Gf e.
Proof.
  intros C rs h c i s s' nexts Hc. unfold cgk_one in Hc.
  destruct (np_mode (nplan_of rs h)) as [| cs |] eqn:Hm; destruct (tyof C h) as [ts|] eqn:Hts;
    try exact (cgc_next_ok _ _ _ _ _ _ _ Hc).
  destruct (anti_ok h (length ts) (np_keeps (nplan_of rs h))) eqn:Hok; [| exact (cgc_next_ok _ _ _ _ _ _ _ Hc)].
  destruct (tabof C h) as [T|] eqn:HT; [| discriminate]. cbn [obind] in Hc.
  destruct (cg_merge (fun _ => C) ts (np_gens (nplan_of rs h)) XNil) as [eG|] eqn:HeG; [| discriminate]. cbn [obind] in Hc.
  destruct (cg_merge (fun _ => C) ts cs XNil) as [eC|] eqn:HeC; [| discriminate]. cbn [obind] in Hc.
  destruct (cg_merge (fun _ => set_tab C h (S (S (gs_ng s)))) ts (keep_rules rs h) XNil) as [eK|] eqn:HeK; [| discriminate].
  cbn [obind] in Hc. injection Hc as <- <-.
  set (n := gs_ng s) in *.
  eexists _, _. split; [reflexivity |]. split; [cbn [gs_ng length]; lia |]. split; [reflexivity |].
  split; [reflexivity |]. split; [reflexivity |].
  intros G d HG Ht Ha Sd G' HG' Gf HGf j h0 c0 i0 ts0 cs0 cvs ivs Hj Hts0 HGc Hcs Scvs HGi Hdh.
  destruct j as [|j]; [| destruct j; discriminate]. cbn in Hj. injection Hj as <- <- <-.
  rewrite Hts in Hts0. injection Hts0 as <-.
  eexists. split; [reflexivity |].
  (* what the keep rules are *)
  destruct (kanti_parts rs h cs Hm) as [xs0 [b0 [Hk0 [Hneg Ecs]]]].
  apply andb_true_iff in Hok as [_ Hok]. rewrite forallb_forall in Hok.
  assert (Hkl : forall k, In k (np_keeps (nplan_of rs h)) -> length (fst k) = length ts /\
                  forall l, In l (snd k) -> match l with LPos y _ | LNeg y _ => negb (String.eqb y h) | _ => true end = true).
  { intros k Hk. apply Hok, andb_true_iff in Hk as [E1 E2]. apply PeanoNat.Nat.eqb_eq in E1. rewrite forallb_forall in E2. auto. }
  assert (Har : IncrProof.arity_ok d rs h).
  { intros k f Hk Hf Hx. rewrite (proj1 (Hkl k Hk)). apply (Ha h ts f Hts). unfold slice. apply filter_In.
    split; [exact Hf | apply String.eqb_eq; exact Hx]. }
  (* the tick's table of h *)
  destruct (Ht h T HT) as [gT [HgT [gsT [-> HgsT]]]].
  set (Hrows := map snd (slice d h)) in *.
  assert (Sh : StronglySorted rlt Hrows) by apply (slice_sorted d h Sd).
  assert (Lh : Forall (fun vs => length vs = length ts) Hrows).
  { apply Forall_forall. intros vs Hvs. apply in_map_iff in Hvs as [[x ws] [<- Hf]]. exact (Ha h ts (x, ws) Hts Hf). }
  (* G *)
  rewrite run_defs_cons in HG'. destruct (geval G [] eG) as [vG|] eqn:GvG; [| discriminate].
  destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts _ XNil eG G [] [] [] HeG
              ltac:(intros r Hr; apply np_gens_iff in Hr as [_ [Hx _]]; rewrite Hx; auto) eq_refl eq_refl
              (SSorted_nil _) (Forall_nil _) vG GvG) as [olG [ovG [-> [HoG [SoG [LoG IoG]]]]]].
  (* C *)
  rewrite run_defs_cons in HG'. destruct (geval (G ++ [GL olG]) [] eC) as [vC|] eqn:GvC; [| discriminate].
  destruct (cg_merge_ok (fun _ => C) (fun _ => d) ts _ XNil eC (G ++ [GL olG]) [] [] [] HeC
              ltac:(intros r Hr; rewrite Ecs in Hr; rewrite (cand_head _ _ _ _ Hr); auto using tabs_ok_app) eq_refl eq_refl
              (SSorted_nil _) (Forall_nil _) vC GvC) as [olC [ovC [-> [HoC [SoC [LoC IoC]]]]]].
  (* its table *)
  rewrite run_defs_cons in HG'.
  replace (geval ((G ++ [GL olG]) ++ [GL olC]) [] (XPrim PArr [XGlob (S n)])) with (Some (GA olC)) in HG'
    by (rewrite geval_prim; cbn [gevals geval]; replace (nth_error ((G ++ [GL olG]) ++ [GL olC]) (S n)) with (Some (GL olC)) by (symmetry; nthk 1); reflexivity).
  (* K, over the database with C for h's facts *)
  set (G3 := ((G ++ [GL olG]) ++ [GL olC]) ++ [GA olC]) in HG'.
  set (d' := repl d h ovC).
  assert (Sd' : StronglySorted flt d') by apply repl_sorted.
  assert (Sm : forall x vs, x <> h -> (In (x, vs) d <-> In (x, vs) d')).
  { intros x vs Hx. unfold d'. rewrite repl_in. split; [auto | intros [[_ H] | [H _]]; [exact H | contradiction]]. }
  assert (Hrd' : map snd (slice d' h) = ovC).
  { apply rlt_unique; [apply slice_sorted, Sd' | exact SoC |]. intros vs. rewrite in_slice. unfold d'. rewrite repl_in.
    split; [intros [[H _] | [_ H]]; [contradiction | exact H] | auto]. }
  assert (Ht' : tabs_ok G3 (set_tab C h (S (S n))) d').
  { intros r T' HT'. rewrite tabof_set_tab in HT'. destruct (String.eqb r h) eqn:Er.
    - apply String.eqb_eq in Er. subst r. injection HT' as <-. exists (GA olC). split; [unfold G3; nthk 2 |].
      exists olC. split; [reflexivity |]. rewrite HoC, Hrd'. reflexivity.
    - apply String.eqb_neq in Er. destruct (Ht r T' HT') as [g [Hg Hr]]. exists g.
      split; [unfold G3; apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hg |].
      apply (trep_same r d d' g); [| exact Sd | exact Sd' | exact Hr]. intros x vs ->. apply Sm, Er. }
  assert (Ha' : arity_ok (set_tab C h (S (S n))) d').
  { intros r ts' [x vs] Hts' Hf. rewrite tyof_set_tab in Hts'. unfold slice in Hf. apply filter_In in Hf as [Hf E].
    apply String.eqb_eq in E. cbn [fst] in E. subst r. unfold d' in Hf. apply repl_in in Hf as [[Hx Hf] | [-> Hf]].
    - apply (Ha x ts' (x, vs) Hts'). unfold slice. apply filter_In. split; [exact Hf | apply String.eqb_refl].
    - rewrite Hts in Hts'. injection Hts' as <-. exact (proj1 (Forall_forall _ _) LoC vs Hf). }
  rewrite run_defs_cons in HG'. destruct (geval G3 [] eK) as [vK|] eqn:GvK; [| discriminate].
  destruct (cg_merge_ok (fun _ => set_tab C h (S (S n))) (fun _ => d') ts _ XNil eK G3 [] [] [] HeK
              ltac:(intros r Hr; unfold keep_rules, rules_of in Hr; apply filter_In in Hr as [Hr _];
                    apply filter_In in Hr as [_ E]; apply String.eqb_eq in E; rewrite E, tyof_set_tab; auto) eq_refl eq_refl
              (SSorted_nil _) (Forall_nil _) vK GvK) as [olK [ovK [-> [HoK [SoK [LoK IoK]]]]]].
  (* R *)
  rewrite run_defs_cons in HG'.
  replace (geval (G3 ++ [GL olK]) [] (XPrim (PMinusRows ts) [XPrim (PMinusRows ts) [XGlob (S n); XGlob (S (S (S n)))]; XGlob n]))
    with (Some (GL (gminus row_cmp (gminus row_cmp olC olK) olG))) in HG'.
  2:{ repeat (rewrite geval_prim; cbn [gevals]). cbn [geval].
      replace (nth_error (G3 ++ [GL olK]) (S n)) with (Some (GL olC)) by (symmetry; unfold G3; nthk 1).
      replace (nth_error (G3 ++ [GL olK]) (S (S (S n)))) with (Some (GL olK)) by (symmetry; unfold G3; nthk 3).
      replace (nth_error (G3 ++ [GL olK]) n) with (Some (GL olG)) by (symmetry; unfold G3; nthk 0).
      reflexivity. }
  destruct (minus_rows_ok olC olK ovC ovK HoC HoK SoC SoK) as [vm1 [Hm1 [Sm1 Im1]]].
  destruct (minus_rows_ok _ olG vm1 ovG Hm1 HoG Sm1 SoG) as [ovR [HoR [SoR IoR]]].
  set (olR := gminus row_cmp (gminus row_cmp olC olK) olG) in *.
  (* A *)
  rewrite run_defs_cons in HG'.
  set (G5 := (G3 ++ [GL olK]) ++ [GL olR]) in HG'.
  destruct (geval G5 [] (not_in T ts (XGlob n))) as [vA|] eqn:GvA; [| discriminate].
  destruct (not_in_ok G5 [] T ts gsT Hrows (XGlob n) olG ovG vA
              ltac:(unfold G5, G3; repeat apply nth_error_app_l; exact HgT)
              HgsT Sh ltac:(cbn [geval]; unfold G5, G3; nthk 0) HoG GvA) as [olA [ovA [-> [HoA EoA]]]].
  (* the next table *)
  rewrite run_defs_cons in HG'.
  set (G6 := G5 ++ [GL olA]) in HG'.
  set (full := XPrim PArr [XPrim (PMergeRows ts) [XPrim (PMinusRows ts) [XPrim PToList [XGlob T]; XGlob (S (S (S (S n))))]; XGlob n]]) in HG'.
  assert (NT6 : nth_error G6 T = Some (GA gsT)).
  { unfold G6, G5, G3. repeat apply nth_error_app_l. exact HgT. }
  assert (Efull : forall rho, geval G6 rho full = Some (GA (gmerge row_cmp (gminus row_cmp gsT olR) olG))).
  { intros rho. unfold full. repeat (rewrite geval_prim; cbn [gevals]). cbn [geval]. rewrite NT6.
    replace (nth_error G6 (S (S (S (S n))))) with (Some (GL olR)) by (symmetry; unfold G6, G5, G3; nthk 4).
    replace (nth_error G6 n) with (Some (GL olG)) by (symmetry; unfold G6, G5, G3; nthk 0).
    reflexivity. }
  set (triv := match olR, olA with [], [] => true | _, _ => false end).
  set (ol := if triv then gsT else gmerge row_cmp (gminus row_cmp gsT olR) olG).
  replace (geval G6 [] (XMatchL (XGlob (S (S (S (S n))))) (XMatchL (XGlob (S (S (S (S (S n)))))) (XGlob T) full) full))
    with (Some (GA ol)) in HG'.
  2:{ rewrite geval_matchl. cbn [geval].
      replace (nth_error G6 (S (S (S (S n))))) with (Some (GL olR)) by (symmetry; unfold G6, G5, G3; nthk 4).
      unfold ol, triv. destruct olR as [|r0 olR'].
      - cbv beta iota.
        replace (nth_error G6 (S (S (S (S (S n)))))) with (Some (GL olA)) by (symmetry; unfold G6, G5, G3; nthk 5).
        destruct olA as [|a0 olA']; [rewrite NT6; reflexivity | rewrite Efull; reflexivity].
      - rewrite Efull. reflexivity. }
  cbn [run_defs] in HG'. injection HG' as <-.
  (* the sets *)
  set (kp := fun vs => exists k, In k (np_keeps (nplan_of rs h)) /\ keep_sem d (fst k) (snd k) (h, vs)).
  set (nx := fun vs => next_of d rs h (h, vs)).
  assert (N1 : forall vs, nx vs <-> (In vs Hrows /\ kp vs) \/ In vs ovG).
  { intros vs. unfold nx, kp, Hrows. rewrite next_of_split, IoG, in_slice. cbn [fst]. split.
    - intros [[Hf [_ Hk]] | [g [Hg Hf]]]; [left; auto | right; right].
      exists g. split; [exact Hg |]. apply np_gens_iff in Hg as [_ [Hx _]]. rewrite Hx. apply rule_out_iff, Hf.
    - intros [[Hf Hk] | [[] | [g [Hg Hf]]]]; [left; auto | right].
      exists g. split; [exact Hg |]. apply np_gens_iff in Hg as [_ [Hx _]]. rewrite Hx in Hf. apply rule_out_iff, Hf. }
  assert (Kc : forall vs, In vs ovK <-> In vs ovC /\ kp vs).
  { intros vs. rewrite IoK. unfold kp. split.
    - intros [[] | Hr]. apply keep_rules_iff in Hr as [Hf [k [Hk Hs]]].
      unfold d' in Hf. apply repl_in in Hf as [[Hx _] | [_ Hf]]; [contradiction |].
      split; [exact Hf |]. exists k. split; [exact Hk |].
      apply (keep_sem_frame d d' h); [apply (proj2 (Hkl k Hk)) | exact Sm | exact Hs].
    - intros [Hf [k [Hk Hs]]]. right. apply keep_rules_iff. split; [unfold d'; apply repl_in; right; auto |].
      exists k. split; [exact Hk |]. apply (keep_sem_frame d d' h); [apply (proj2 (Hkl k Hk)) | exact Sm | exact Hs]. }
  assert (Cs1 : forall vs, In vs ovC -> In vs Hrows).
  { intros vs Hv. apply IoC in Hv as [[] | [cr [Hcr Hf]]]. rewrite Ecs in Hcr.
    rewrite (cand_head _ _ _ _ Hcr) in Hf. apply rule_out_iff in Hf.
    destruct (cand_sound d h xs0 b0 cr _ Hcr Hf) as [Hd _]. unfold Hrows. apply in_slice, Hd. }
  assert (Cc : forall vs, In vs Hrows -> ~ nx vs -> In vs ovC).
  { intros vs Hv Hn. unfold Hrows in Hv. apply in_slice in Hv.
    destruct (cand_cover d rs h xs0 b0 Hk0 Hneg Har (h, vs) Hv eq_refl Hn) as [cr [Hcr Hf]].
    apply IoC. right. exists cr. split; [rewrite Ecs; exact Hcr |]. rewrite (cand_head _ _ _ _ Hcr). apply rule_out_iff, Hf. }
  assert (Rd : forall vs, In vs ovR <-> (In vs ovC /\ ~ In vs ovK) /\ ~ In vs ovG) by (intros vs; rewrite IoR, Im1; reflexivity).
  destruct (kanti_sets (fun vs => In vs Hrows) (fun vs => In vs ovG) (fun vs => In vs ovC) (fun vs => In vs ovK)
              (fun vs => In vs ovR) kp nx N1 Kc Cs1 Cc Rd (fun vs => next_of_dec d rs h (h, vs))) as [R1 X1].
  assert (A1 : forall vs, In vs ovA <-> In vs ovG /\ ~ In vs Hrows).
  { intros vs. rewrite EoA, filter_In. unfold inb. destruct (in_dec (list_eq_dec value_eq_dec) vs Hrows); cbn; intuition discriminate. }
  assert (SoA : StronglySorted rlt ovA) by (rewrite EoA; apply sorted_filter_rlt, SoG).
  (* the next table's rows *)
  assert (Hol : exists ovs, all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\
                  Forall (fun vs => length vs = length ts) ovs /\ forall vs, In vs ovs <-> nx vs).
  { assert (Gen : exists ovs, all_some (map row_args (gmerge row_cmp (gminus row_cmp gsT olR) olG)) = Some ovs /\
                    StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts) ovs /\ forall vs, In vs ovs <-> nx vs).
    { destruct (minus_rows_ok gsT _ Hrows ovR HgsT HoR Sh SoR) as [vm2 [Hm2 [Sm2 Im2]]].
      destruct (merge_rows_ok _ olG vm2 ovG Hm2 HoG Sm2 SoG) as [vm3 [Hm3 [Sm3 Im3]]].
      exists vm3. split; [exact Hm3 |]. split; [exact Sm3 |]. split.
      - apply Forall_forall. intros vs Hvs. apply Im3 in Hvs as [Hvs | Hvs].
        + apply Im2 in Hvs as [Hvs _]. exact (proj1 (Forall_forall _ _) Lh vs Hvs).
        + exact (proj1 (Forall_forall _ _) LoG vs Hvs).
      - intros vs. rewrite Im3, Im2, X1. reflexivity. }
    unfold ol, triv. clearbody olR. destruct olR as [|r0 olR']; [destruct olA as [|a0 olA'] |]; [| exact Gen | exact Gen].
    cbn in HoR, HoA. injection HoR as <-. injection HoA as <-.
      exists Hrows. split; [exact HgsT |]. split; [exact Sh |]. split; [exact Lh |].
      intros vs. rewrite X1. split; [intros Hv; left; split; [exact Hv | intros []] |].
      intros [[Hv _] | Hv]; [exact Hv |].
      destruct (in_dec (list_eq_dec value_eq_dec) vs Hrows) as [Hin | Hin]; [exact Hin |].
      exfalso. apply (proj2 (A1 vs)). auto. }
  destruct Hol as [ovs [Hod [So [Lo Io]]]].
  (* where things are *)
  destruct HGf as [x ->].
  set (G6' := G6 ++ [GA ol]).
  assert (HNG' : nth_error G6' (S (S (S (S (S (S n)))))) = Some (GA ol)) by (unfold G6', G6, G5, G3; nthk 6).
  assert (HNf : nth_error (G6' ++ x) (S (S (S (S (S (S n)))))) = Some (GA ol)) by (apply nth_error_app_l, HNG').
  assert (HAf : nth_error (G6' ++ x) (S (S (S (S (S n))))) = Some (GL olA)) by (unfold G6', G6, G5, G3; nthk 5).
  assert (HRf : nth_error (G6' ++ x) (S (S (S (S n)))) = Some (GL olR)) by (unfold G6', G6, G5, G3; nthk 4).
  assert (Hext : forall k v, nth_error G k = Some v -> nth_error (G6' ++ x) k = Some v).
  { intros k v Hk. unfold G6', G6, G5, G3. repeat apply nth_error_app_l. exact Hk. }
  assert (Inx : forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)).
  { intros vs. rewrite Io, next_rules_of. reflexivity. }
  exists ol, ovs. split; [exact HNG' |]. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |].
  split; [exact Inx |]. cbn [fst snd]. split.
  - (* added *)
    intros v Hv. rewrite geval_matchl in Hv. cbn [geval] in Hv. rewrite (Hext _ _ HGi) in Hv. unfold raw_rows in Hv.
    destruct ivs as [|vs0 ivs'].
    + cbn [map] in Hv. cbv beta iota in Hv.
      destruct (dec_rows_ok _ [] (XGlob (S (S (S (S (S n)))))) ts olA v ltac:(exact HAf) Hv) as [vss [-> Hvss]].
      rewrite HoA in Hvss. injection Hvss as <-. exists ovA. split; [reflexivity |]. split; [exact SoA |].
      intros vs. rewrite A1, Io.
      assert (Hc : In vs Hrows <-> In vs cvs) by (unfold Hrows; rewrite in_slice, Hdh; cbn; tauto).
      rewrite <- Hc. split.
      * intros [Hg Hh]. split; [apply X1; right; exact Hg | exact Hh].
      * intros [Hn Hh]. split; [| exact Hh]. apply X1 in Hn as [[Hh' _] | Hg]; [contradiction | exact Hg].
    + cbn [map] in Hv. cbv beta iota in Hv.
      exact (delta_ok _ _ _ c ts ol cs0 ovs cvs v HNf (Hext _ _ HGc) Hod Hcs So Scvs Hv).
  - (* removed *)
    intros v Hv. rewrite geval_matchl in Hv. cbn [geval] in Hv. rewrite (Hext _ _ HGi) in Hv. unfold raw_rows in Hv.
    destruct ivs as [|vs0 ivs'].
    + cbn [map] in Hv. cbv beta iota in Hv.
      destruct (dec_rows_ok _ [] (XGlob (S (S (S (S n))))) ts olR v ltac:(exact HRf) Hv) as [vss [-> Hvss]].
      rewrite HoR in Hvss. injection Hvss as <-. exists ovR. split; [reflexivity |]. split; [exact SoR |].
      intros vs. rewrite R1, Io.
      assert (Hc : In vs Hrows <-> In vs cvs) by (unfold Hrows; rewrite in_slice, Hdh; cbn; tauto).
      rewrite Hc. reflexivity.
    + cbn [map] in Hv. cbv beta iota in Hv.
      exact (delta_ok _ _ c _ ts cs0 ol cvs ovs v (Hext _ _ HGc) HNf Hcs Hod Scvs So Hv).
Qed.

Theorem skip_next_ok : forall C gvalid F rs hs s acc s' nexts,
  skip_next C gvalid F rs hs s acc = Some (s', nexts) ->
  exists ds tl, gs_defs s' = gs_defs s ++ ds /\ gs_ng s' = gs_ng s + length ds /\ gs_ctx s' = gs_ctx s /\
    nexts = acc ++ tl /\ length tl = length hs /\
    forall G d vb, length G = gs_ng s -> tabs_ok G C d -> arity_ok C d -> StronglySorted flt d -> flags_ok G F ->
      nth_error G gvalid = Some (GB vb) ->
      forall G', run_defs G ds = Some G' ->
      forall j h c i ts cs cvs ivs, nth_error hs j = Some (h, (c, i)) -> tyof C h = Some ts ->
        nth_error G c = Some (GA cs) -> all_some (map row_args cs) = Some cvs -> StronglySorted rlt cvs ->
        Forall (fun vs => length vs = length ts) cvs ->
        nth_error G i = Some (raw_rows ivs) -> (forall vs, In (h, vs) d <-> In vs cvs \/ In vs ivs) ->
        (vb = true -> exists dfp, synced G F d dfp /\
           forall vs, In vs cvs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out dfp r)) ->
        exists e, nth_error tl j = Some e /\ skip_entry rs d G' h ts cvs e.
Proof.
  intros C gvalid F rs hs. induction hs as [|[h [c i]] hs IH]; intros s acc s' nexts Hc; cbn [skip_next] in Hc.
  - injection Hc as <- <-. exists [], []. rewrite !app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d vb _ _ _ _ _ _ G' _ j h c i ts cs cvs ivs Hj. destruct j; discriminate.
  - set (dn := XIf (XGlob gvalid) (any_flag F (next_reads rs h)) gtrue) in Hc.
    set (s1 := add_def s dn) in Hc.
    destruct (cgk_one C rs h c i s1) as [[s2 [|[gN [ad dl]] [|]]]|] eqn:Hs2; cbn [obind] in Hc; try discriminate.
    set (ds0 := skipn (length (gs_defs s1)) (gs_defs s2)) in Hc.
    set (blk := XIf (XGlob (gs_ng s)) (glets ds0 (XTup [XGlob gN; ad; dl])) (XTup [XGlob c; XNil; XNil])) in Hc.
    set (ent := (S (S (gs_ng s)), S (S (S (gs_ng s))), S (S (S (S (gs_ng s)))))) in Hc.
    change (skip_next C gvalid F rs hs (mk_gstate (((gs_defs s ++ [dn]) ++ [blk]) ++ proj_defs 3 (S (gs_ng s))) (S (S (gs_ng s)) + 3) (gs_ctx s))
              (acc ++ [ent]) = Some (s', nexts)) in Hc.
    destruct (IH _ _ s' nexts Hc) as [ds [tl [Hds [Hng [Hctx [Hn [Ltl Hsem]]]]]]].
    cbn [gs_defs gs_ng gs_ctx] in Hds, Hng, Hctx.
    exists ([dn; blk] ++ proj_defs 3 (S (gs_ng s)) ++ ds), (ent :: tl).
    split; [rewrite Hds, <- !app_assoc; reflexivity |].
    split; [rewrite Hng; unfold proj_defs; rewrite !length_app; cbn [length seq map]; lia |]. split; [exact Hctx |].
    split; [rewrite Hn, <- app_assoc; reflexivity |]. split; [cbn; lia |].
    destruct (cgk_one_ok C rs h c i s1 s2 [(gN, (ad, dl))] Hs2) as [ds' [tl' [Hds' [Hng' [Hctx' [Hn' [Ltl' Hsem']]]]]]].
    cbn [app] in Hn'. subst tl'.
    assert (Eds : ds0 = ds') by (unfold ds0; rewrite Hds'; apply skipn_defs).
    intros G d vb HG Ht Ha Sd Hfl Hvb G' HG' j h' c' i' ts' cs cvs ivs Hj Hts' HGc Hcs Scvs Lcvs HGi Hdh Hpre.
    rewrite run_defs_app in HG'. cbn [run_defs] in HG'.
    (* the dirty flag *)
    destruct (any_flag_ok G [] F (next_reads rs h) Hfl) as [b0 [Eb0 [Fb0 _]]].
    set (bd := if vb then b0 else true).
    assert (Ed : geval G [] dn = Some (GB bd)).
    { unfold dn. rewrite geval_if. replace (geval G [] (XGlob gvalid)) with (Some (GB vb)) by (symmetry; exact Hvb).
      unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
    rewrite Ed in HG'.
    set (G1 := G ++ [GB bd]) in *.
    assert (LG1 : length G1 = S (gs_ng s)) by (unfold G1; rewrite length_app, HG; cbn; lia).
    assert (HG1 : nth_error G1 (gs_ng s) = Some (GB bd)) by (unfold G1; rewrite nth_error_app2, HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
    assert (HGc1 : nth_error G1 c' = Some (GA cs)) by (unfold G1; apply nth_error_app_l, HGc).
    destruct (geval G1 [] blk) as [vblk|] eqn:Eblk; cbv beta iota in HG'; [| discriminate].
    set (G2 := G1 ++ [vblk]) in *.
    (* the rest: the next relations *)
    destruct j as [|j]; cbn in Hj.
    + injection Hj as <- <- <-.
      assert (Hblk : exists ol ovs va vd, vblk = GT [GA ol; raw_rows va; raw_rows vd] /\
                all_some (map row_args ol) = Some ovs /\ StronglySorted rlt ovs /\ Forall (fun vs => length vs = length ts') ovs /\
                (forall vs, In vs ovs <-> exists r, In r (rules_of rs h) /\ In (h, vs) (rule_out d r)) /\
                StronglySorted rlt va /\ (forall vs, In vs va <-> In vs ovs /\ ~ In vs cvs) /\
                StronglySorted rlt vd /\ (forall vs, In vs vd <-> In vs cvs /\ ~ In vs ovs)).
      { unfold blk in Eblk. rewrite geval_if in Eblk. replace (geval G1 [] (XGlob (gs_ng s))) with (Some (GB bd)) in Eblk by (symmetry; exact HG1).
        destruct bd eqn:Ebd.
        - (* the relation's next code *)
          rewrite glets_ok, Eds in Eblk. destruct (run_defs G1 ds') as [G1'|] eqn:HG1'; [| discriminate].
          destruct (Hsem' G1 d ltac:(unfold s1, add_def; cbn [gs_ng]; exact LG1) (tabs_ok_app G _ C d Ht) Ha Sd G1' HG1'
                      G1' (ex_intro _ [] (eq_sym (app_nil_r G1'))) 0 h c i ts' cs cvs ivs eq_refl Hts'
                      (nth_error_app_l _ _ _ _ HGc) Hcs Scvs (nth_error_app_l _ _ _ _ HGi) Hdh)
            as [e [He [ol [ovs [HN [Hod [So [Lo [Io [Hadd Hrem]]]]]]]]]].
          cbn in He. injection He as <-. cbn [fst snd] in *.
          rewrite geval_tup in Eblk. cbn [gevals geval] in Eblk. rewrite HN in Eblk.
          destruct (geval G1' [] ad) as [va0|] eqn:Ea; [| discriminate]. destruct (geval G1' [] dl) as [vd0|] eqn:Edl; [| discriminate].
          injection Eblk as <-.
          destruct (Hadd va0 eq_refl) as [va [-> [Sva Iva]]]. destruct (Hrem vd0 eq_refl) as [vd [-> [Svd Ivd]]].
          exists ol, ovs, va, vd. split; [reflexivity |]. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |].
          split; [exact Io |]. split; [exact Sva |]. split; [exact Iva |]. split; [exact Svd | exact Ivd].
        - (* nothing it reads changed: the next rows are the state's *)
          assert (Evb : vb = true) by (unfold bd in Ebd; destruct vb; [reflexivity | discriminate]).
          assert (Eb0' : b0 = false) by (unfold bd in Ebd; rewrite Evb in Ebd; exact Ebd).
          destruct (Hpre Evb) as [dfp [Hsy Hcv]].
          rewrite geval_tup in Eblk. cbn [gevals geval] in Eblk. rewrite HGc1 in Eblk.
          injection Eblk as <-.
          exists cs, cvs, [], []. split; [reflexivity |]. split; [exact Hcs |]. split; [exact Scvs |]. split; [exact Lcvs |].
          split.
          + assert (Hsame : forall r, In r (rules_of rs h) -> same_on (rule_rels r) d dfp).
            { intros r Hr x ws Hx. destruct (Fb0 Eb0' x (next_reads_in rs h r x Hr Hx)) as [f [Hf' Gf']].
              exact (Hsy x f Hf' Gf' x ws eq_refl). }
            intros vs. rewrite Hcv. split; intros [r [Hr Hf]]; exists r; split; try exact Hr;
              apply rule_out_iff; apply rule_out_iff in Hf.
            * exact (proj2 (apply_rule_same d dfp r (h, vs) (Hsame r Hr)) Hf).
            * exact (proj1 (apply_rule_same d dfp r (h, vs) (Hsame r Hr)) Hf).
          + split; [constructor |]. split; [intros vs; split; [intros [] | intros [A B]; contradiction] |].
            split; [constructor |]. intros vs; split; [intros [] | intros [A B]; contradiction]. }
      destruct Hblk as [ol [ovs [va [vd [-> [Hod [So [Lo [Io [Sva [Iva [Svd Ivd]]]]]]]]]]]].
      rewrite run_defs_app, (proj_defs_ok 3 (S (gs_ng s)) _ G2 ltac:(unfold G2; rewrite nth_error_app2, LG1, PeanoNat.Nat.sub_diag by lia; reflexivity) eq_refl) in HG'.
      destruct (run_defs_prefix ds _ _ HG') as [Gr HGr].
      exists ent. split; [reflexivity |]. unfold ent, skip_entry. exists ol, ovs.
      assert (LG2 : length G2 = S (S (gs_ng s))) by (unfold G2; rewrite length_app, LG1; cbn; lia).
      assert (Hat : forall k v, nth_error [GA ol; raw_rows va; raw_rows vd] k = Some v -> nth_error G' (S (S (gs_ng s)) + k) = Some v).
      { intros k v Hk. rewrite HGr. apply nth_error_app_l. rewrite nth_error_app2, LG2 by lia.
        replace (S (S (gs_ng s)) + k - S (S (gs_ng s))) with k by lia. exact Hk. }
      assert (H0 := Hat 0 _ eq_refl). assert (H1 := Hat 1 _ eq_refl). assert (H2 := Hat 2 _ eq_refl).
      rewrite PeanoNat.Nat.add_0_r in H0. replace (S (S (gs_ng s)) + 1) with (S (S (S (gs_ng s)))) in H1 by lia.
      replace (S (S (gs_ng s)) + 2) with (S (S (S (S (gs_ng s))))) in H2 by lia.
      split; [exact H0 |]. split; [exact Hod |]. split; [exact So |]. split; [exact Lo |]. split; [exact Io |].
      split; [exists va; split; [exact H1 | auto] | exists vd; split; [exact H2 | auto]].
    + (* the later relations *)
      rewrite run_defs_app in HG'.
      destruct (run_defs G2 (proj_defs 3 (S (gs_ng s)))) as [G3|] eqn:HG3; [| discriminate].
      destruct (run_defs_prefix _ _ _ HG3) as [G4 EG3].
      assert (LG3 : length G3 = S (S (gs_ng s)) + 3) by (rewrite (run_defs_length _ _ _ HG3); unfold G2, proj_defs; rewrite length_app, LG1, length_map, length_seq; cbn; lia).
      assert (Hpref : forall x v, nth_error G x = Some v -> nth_error G3 x = Some v).
      { intros x v Hx. rewrite EG3. unfold G2, G1. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
      refine (Hsem G3 d vb LG3 (fun r T ET => match Ht r T ET with ex_intro _ g (conj Hg Hr) => ex_intro _ g (conj (Hpref _ _ Hg) Hr) end)
                Ha Sd _ (Hpref _ _ Hvb) G' HG' j h' c' i' ts' cs cvs ivs Hj Hts' (Hpref _ _ HGc) Hcs Scvs Lcvs (Hpref _ _ HGi) Hdh _).
      * intros x f Hf. destruct (Hfl x f Hf) as [b Hb]. exists b. exact (Hpref _ _ Hb).
      * intros Evb. destruct (Hpre Evb) as [dfp [Hsy Hcv]]. exists dfp. split; [| exact Hcv].
        intros x f Hf Hff. apply (Hsy x f Hf). destruct (Hfl x f Hf) as [b Hb]. rewrite (Hpref _ _ Hb) in Hff. congruence.
Qed.


(** ** Loading *)

Lemma genm_shape : forall fuel p g, genm fuel p = Some g ->
  exists tys stys, all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\ gk_states g = states_of p /\
    rstrict (rsort (map rname (decls p))) = true /\
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 (length (states_of p))) stys))
                         (XTup (map XGlob (seq (length (states_of p)) (length (states_of p)))
                                ++ map (fun _ => XPrim PArr [XNil]) (skip_heads p)
                                ++ map (fun _ => gtrue) (rsort (map rname (decls p))) ++ [gfalse])).
Proof.
  intros fuel p g Hg. unfold genm in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] => destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_strata ?f ?s0 ?ss] => destruct (skip_strata f s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] => destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys. repeat split; auto.
Qed.

Theorem genm_load_spec' : forall fuel p g s t,
  genm fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepm fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl.
  destruct (genm_shape fuel p g Hg) as [tys [stys [Htys [Hstys [Hst [Hrs Hload]]]]]].
  set (states := states_of p) in *. set (k := length states) in *.
  set (R := rsort (map rname (decls p))) in *. set (H := skip_heads p) in *.
  assert (SR : StronglySorted slt R) by exact (rstrict_sorted _ Hrs).
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ _ SR).
  unfold genc_load in Hl. rewrite Hst, (split_rels_spec states s Ss SS), Hload in Hl.
  unfold ir_load, ir_load_ref, run_prog in Hl. cbn [gp_defs gp_main] in Hl.
  set (Gin := map raw_rows (map (fun r => rel_args r s) states)) in *.
  assert (LGin : length Gin = k) by (unfold Gin; rewrite !length_map; reflexivity).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  rewrite length_map, length_combine, length_seq, (all_some_length' _ _ _ Hstys) in Lvs. fold k in Lvs.
  replace (Init.Nat.min k k) with k in Lvs by lia.
  rewrite geval_tup in Hl.
  set (L := map XGlob (seq k k) ++ map (fun _ => XPrim PArr [XNil]) H ++ map (fun _ => gtrue) R ++ [gfalse]) in Hl.
  destruct (gevals (Gin ++ vs) [] L) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Ltv : length tv = k + length H + length R + 1).
  { rewrite (gevals_length _ _ _ _ Hev). unfold L. rewrite !length_app, !length_map, length_seq. cbn. lia. }
  assert (Hnth : forall x e, nth_error L x = Some e -> exists v, nth_error tv x = Some v /\ geval (Gin ++ vs) [] e = Some v).
  { intros x e Hx. destruct (gevals_nth _ [] L tv x e Hev Hx) as [v [Hv Gv]]. eauto. }
  split; [exact Ltv |]. split.
  - split; [rewrite length_firstn; change (length (states_of p)) with k; lia |]. split; [exact Ss |]. split; [exact Hsr |].
    intros j h Hj. fold states in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [Hts Hsj]].
    destruct (Hvs j (XPrim PArr [enc_rows j ts])) as [v [Hv Gv]].
    { rewrite nth_error_map. rewrite (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj].
      rewrite nth_error_seq' by exact Hjk. reflexivity. }
    assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows (rel_args h s))).
    { rewrite nth_error_app1 by lia. unfold Gin. rewrite !nth_error_map, Hj. reflexivity. }
    destruct (enc_def_ok _ j ts (rel_args h s) v HGi Gv) as [gs [-> [Hgs Hl']]].
    exists gs, ts. split.
    + destruct (Hnth j (XGlob (k + j))) as [w [Hw Gw]].
      { unfold L. rewrite nth_error_app1 by (rewrite length_map, length_seq; exact Hjk). rewrite nth_error_map, nth_error_seq' by exact Hjk. reflexivity. }
      cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia. replace (k + j - length Gin) with j in Gw by lia.
      rewrite Hv in Gw. injection Gw as <-. rewrite nth_error_firstn. destruct (Nat.ltb j _) eqn:E; [exact Hw | apply PeanoNat.Nat.ltb_ge in E; unfold k, states in Hjk; lia].
    + split; [| auto]. rewrite <- (lookup_tys (decls p) _ tys Htys h); [exact Hts |].
      apply nth_error_In in Hj. unfold states, states_of in Hj. apply filter_In in Hj as [Hj _]. exact Hj.
  - split.
    + intros q Hq. change (length (rsort (map rname (decls p)))) with (length R) in Hq. exists true. destruct (Hnth (k + length H + q) gtrue) as [w [Hw Gw]].
      { unfold L. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq.
        rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
        rewrite nth_error_app1 by (rewrite length_map; lia).
        replace (k + length H + q - k - length H) with q by lia. rewrite nth_error_map.
        destruct (nth_error R q) eqn:E; [reflexivity | apply nth_error_None in E; lia]. }
      cbn in Gw. injection Gw as <-. exact Hw.
    + exists false. split; [| discriminate].
      destruct (Hnth (k + length H + length R) gfalse) as [w [Hw Gw]].
      { unfold L. rewrite nth_error_app2 by (rewrite length_map, length_seq; lia). rewrite length_map, length_seq.
        rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
        rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map.
        replace (k + length H + length R - k - length H - length R) with 0 by lia. reflexivity. }
      cbn in Gw. injection Gw as <-. exact Hw.
Qed.


(** ** A tick *)

Lemma nonempty_in_ok : forall G G' rho q rows, nth_error G q = Some (raw_rows rows) ->
  geval (G ++ G') rho (nonempty_in q) = Some (GB (match rows with [] => false | _ => true end)).
Proof.
  intros G G' rho q rows Hq. unfold nonempty_in. rewrite geval_matchl. cbn [geval].
  rewrite (nth_error_app_l _ _ _ _ Hq). destruct rows; reflexivity.
Qed.

Lemma skip_heads_nodup' : forall ss, strata_sep ss [] = true -> NoDup (flat_map (fun rs => dedup_rels (map head rs)) ss).
Proof.
  induction ss as [|rs ss IH]; intros Hs; [constructor |]. cbn [flat_map].
  destruct (strata_sep_cons _ _ _ Hs) as [Hh [_ Hs']].
  apply NoDup_app; [apply dedup_rels_nodup | exact (IH Hs') |].
  intros a Ha Hb. apply hs_heads in Ha. apply (proj1 (Hh a Ha)).
  apply in_flat_map in Hb as [rs' [Hrs' Hb]]. apply in_flat_map. exists rs'. split; [exact Hrs' | apply hs_heads, Hb].
Qed.

Lemma lookup_combine_nth : forall (l1 : list rel) {A} (l2 : list A) j x y, NoDup l1 ->
  nth_error l1 j = Some x -> nth_error l2 j = Some y -> lookup (combine l1 l2) x = Some y.
Proof.
  induction l1 as [|a l1 IH]; intros A l2 j x y Nd H1 H2; [destruct j; discriminate |].
  destruct l2 as [|b l2]; [destruct j; discriminate |]. inversion Nd as [| ? ? Ha Nd']; subst.
  destruct j as [|j]; cbn in H1, H2 |- *.
  - injection H1 as <-. injection H2 as <-. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb x a) eqn:E.
    + apply String.eqb_eq in E. subst. exfalso. apply Ha. eapply nth_error_In. exact H1.
    + exact (IH A l2 j x y Nd' H1 H2).
Qed.

Lemma lookup_combine_none : forall (l1 : list rel) {A} (l2 : list A) x, ~ In x l1 -> lookup (combine l1 l2) x = None.
Proof.
  induction l1 as [|a l1 IH]; intros A l2 x Hx; [reflexivity |]. destruct l2 as [|b l2]; [reflexivity |].
  cbn. destruct (String.eqb x a) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply Hx; left; reflexivity |].
  apply IH. intros H. apply Hx. right. exact H.
Qed.

Theorem genm_tick_spec' : forall fuel p g t s inputs t' adds dels outs,
  genm fuel p = Some g -> crepm fuel p t s ->
  genc_tick g t inputs = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepm fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hcm Hr.
  destruct Hcm as [Lt [Hcr [Hflg [vb [Hvb Hval]]]]].
  pose proof Hcr as [Ltk [Ss [Hsr Hst]]].
  unfold genm in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hsep]. apply andb_true_iff in Hok as [Hok Hfuel].
  apply andb_true_iff in Hok as [Hwf Hrs]. apply PeanoNat.Nat.ltb_lt in Hfuel.
  set (D := decls p) in *. set (R := rsort (map rname D)) in *.
  pose proof (rstrict_sorted R Hrs) as SR. pose proof (slt_nodup R SR) as NdR.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R)) as [tys|] eqn:Htys; [| discriminate].
  cbn [obind] in Hg.
  set (n := length R) in *.
  set (outs0 := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R) in *.
  set (states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R) in *.
  assert (Est : states = states_of p) by reflexivity.
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ R SR).
  assert (NdS : NoDup states) by apply (slt_nodup _ SS).
  set (k := length states) in *.
  change (length (states_of p)) with k in Lt, Hflg, Hvb, Hval, Hcr, Ltk.
  set (H := skip_heads p) in *. set (m := length H) in *.
  assert (NdH : NoDup H) by exact (skip_heads_nodup' _ Hsep).
  destruct (all_some (map (lookup tys) states)) as [stys|] eqn:Hstys; [| discriminate]. cbn [obind] in Hg.
  set (cidx := combine states (seq n k)) in *. set (ridx := combine R (seq 0 n)) in *.
  destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Hsins; [| discriminate]. cbn [obind] in Hg.
  set (gvalid := n + k + m + n) in *.
  change (map (fun ir => match lookup tys (fst ir) with
                         | Some ts => match lookup cidx (fst ir) with
                                      | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                                    (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                      | None => XPrim PArr [enc_rows (snd ir) ts]
                                      end
                         | None => XBail end) ridx)
    with (map (enc_c tys cidx) ridx) in Hg.
  set (encs := map (enc_c tys cidx) ridx) in *.
  set (bflags := map (fun q => XIf (XGlob gvalid) (gor (XGlob (n + k + m + q)) (nonempty_in q)) gtrue) (seq 0 n)) in *.
  set (C0 := mk_cctx (combine R (seq (n + (k + m + n + 1)) n)) tys) in *.
  set (s0 := mk_gstate (encs ++ bflags) (n + (k + m + n + 1) + n + n) C0) in *.
  set (F0 := combine R (seq (n + (k + m + n + 1) + n) n)) in *.
  set (Cc := combine H (seq (n + k) m)) in *.
  set (ms0 := mk_mstate s0 F0 Cc gvalid) in *.
  destruct (skip_strata fuel ms0 (strata p)) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hg.
  set (hs := combine states (combine (seq n k) sins)) in *.
  destruct (skip_next (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) hs (ms_g ms1) []) as [[s2 nexts]|] eqn:Hs2;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (tabof (gs_ctx s2)) H)) as [hT|] eqn:HhT; [| discriminate].
  cbn [obind] in Hg. injection Hg as <-.
  unfold genc_tick in Hr. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hr.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hr.
  unfold ir_step, ir_step_ref, run_prog in Hr. cbn [gp_defs gp_main] in Hr.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ t) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + (k + m + n + 1)) by (unfold Gin; rewrite length_app, LGr0, Lt; reflexivity).
  destruct (skip_strata_ok fuel (strata p) ms0 ms1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 [Hca1 [Hva1 Hsem1]]]]]]].
  destruct (skip_next_ok (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) hs (ms_g ms1) [] s2 nexts Hs2)
    as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl Hsem2]]]]]]].
  cbn [app] in Hn. subst nexts.
  rewrite Hds2, Hds1 in Hr. cbn [ms_g gs_defs s0 ms0] in Hr. rewrite !run_defs_app in Hr.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 bflags) as [G1b|] eqn:HG1b; [| discriminate].
  destruct (run_defs G1b ds1) as [G2|] eqn:HG2; [| discriminate].
  destruct (run_defs G2 ds2) as [Gf|] eqn:HGf; [| discriminate].
  (* the carried values, as inputs *)
  assert (Ht_in : forall x v, nth_error t x = Some v -> nth_error Gin (n + x) = Some v).
  { intros x v Hx. unfold Gin. rewrite nth_error_app2, LGr0 by lia. replace (n + x - n) with x by lia. exact Hx. }
  assert (Hcar : forall j h, nth_error states j = Some h -> exists gs ts, nth_error Gin (n + j) = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. destruct (Hst j h ltac:(rewrite <- Est; exact Hj)) as [gs [ts [Htj [Hts [Hgs Hl]]]]].
    exists gs, ts. split.
    - apply Ht_in. rewrite nth_error_firstn in Htj. destruct (Nat.ltb j _); [exact Htj | discriminate].
    - split; [| auto]. rewrite (lookup_tys D R tys Htys h); [exact Hts |].
      apply nth_error_In in Hj. unfold states in Hj. apply filter_In in Hj as [Hj _]. exact Hj. }
  assert (Hrow : forall r i, nth_error R i = Some r -> nth_error Gin i = Some (raw_rows (rel_args r (norm inputs)))).
  { intros r i Hi. unfold Gin. rewrite nth_error_app1 by (rewrite LGr0; apply nth_error_Some_length' in Hi; exact Hi).
    unfold Gr0. rewrite !nth_error_map, Hi. reflexivity. }
  (* the encoded tables *)
  destruct (encs_c_ok Gin tys cidx inputs s (combine R (seq 0 n)) Gin G1 Ss) as [tbls [-> [Lte Ht0]]].
  { intros r i Hin. apply in_combine_seq in Hin as [_ Hi]. rewrite PeanoNat.Nat.sub_0_r in Hi. exact (Hrow r i Hi). }
  { intros r i c _ Ec. unfold cidx in Ec. apply (lookup_combine_seq states n r NdS c) in Ec as [j [Hj ->]].
    exact (Hcar j r Hj). }
  { intros r i _ Ec. apply rel_args_nil. intros f Hf Efr.
    assert (Hin : In (fst f) states) by (rewrite Est; exact (Hsr f Hf)).
    rewrite Efr in Hin. destruct (In_nth_error states r Hin) as [j Hj].
    assert (E : lookup cidx r = Some (n + j))
      by exact (proj2 (lookup_combine_seq states n r NdS (n + j)) (ex_intro _ j (conj Hj eq_refl))).
    congruence. }
  { exists []. rewrite app_nil_r. reflexivity. }
  { exact HG1. }
  assert (LG1 : length (Gin ++ tbls) = n + (k + m + n + 1) + n)
    by (rewrite length_app, LGin, Lte, length_combine, length_seq; lia).
  (* the flags at the start *)
  set (ne := fun q => match nth_error R q with Some r => match rel_args r (norm inputs) with [] => false | _ => true end | None => false end).
  set (cflag := fun q => match nth_error t (k + m + q) with Some (GB c) => c | _ => false end).
  set (bv := fun q => GB (if vb then cflag q || ne q else true)).
  assert (Hbf : run_defs (Gin ++ tbls) bflags = Some ((Gin ++ tbls) ++ map bv (seq 0 n))).
  { apply run_defs_map. intros q G'' Hq. apply in_seq in Hq as [_ Hq]. cbn [plus] in Hq.
    rewrite geval_if.
    assert (Ev : nth_error ((Gin ++ tbls) ++ G'') gvalid = Some (GB vb)).
    { rewrite <- app_assoc. apply nth_error_app_l. unfold gvalid. replace (n + k + m + n) with (n + (k + m + n)) by lia.
      apply Ht_in, Hvb. }
    replace (geval ((Gin ++ tbls) ++ G'') [] (XGlob gvalid)) with (Some (GB vb)) by (symmetry; exact Ev).
    unfold bv. destruct vb; [| reflexivity].
    rewrite geval_gor.
    destruct (Hflg q Hq) as [c Hc].
    assert (Ec : nth_error ((Gin ++ tbls) ++ G'') (n + k + m + q) = Some (GB c)).
    { rewrite <- app_assoc. apply nth_error_app_l. replace (n + k + m + q) with (n + (k + m + q)) by lia. apply Ht_in, Hc. }
    replace (geval ((Gin ++ tbls) ++ G'') [] (XGlob (n + k + m + q))) with (Some (GB c)) by (symmetry; exact Ec).
    unfold cflag. rewrite Hc. destruct c; [reflexivity |].
    destruct (nth_error R q) as [r|] eqn:Hrq; [| apply nth_error_None in Hrq; unfold n in Hq; lia].
    rewrite <- app_assoc. rewrite (nonempty_in_ok Gin (tbls ++ G'') [] q (rel_args r (norm inputs)) (Hrow r q Hrq)).
    unfold ne. rewrite Hrq. reflexivity. }
  rewrite Hbf in HG1b. injection HG1b as <-.
  set (G1b := (Gin ++ tbls) ++ map bv (seq 0 n)) in *.
  (* the tables of the tick *)
  set (d0 := add_facts inputs s) in *.
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (HT0 : tabs_ok G1b C0 d0).
  { intros r T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    apply (lookup_combine_seq R (n + (k + m + n + 1)) r NdR T) in ET as [i [Hi ->]].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts [Hgs [_ [Hrows _]]]]].
    exists (GA gs). split.
    - unfold G1b. apply nth_error_app_l. rewrite nth_error_app2, LGin by lia.
      replace (n + (k + m + n + 1) + i - (n + (k + m + n + 1))) with i by lia. exact Hgs.
    - exists gs. split; [reflexivity | exact Hrows]. }
  assert (HA0 : arity_ok C0 d0).
  { intros r ts f Hts Hf. unfold tyof, C0 in Hts. cbn [cc_ty] in Hts.
    pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    destruct (In_nth_error R r Hr0) as [i Hi].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts' [_ [Hts' [_ Hl]]]]].
    rewrite Hts in Hts'. injection Hts' as <-. apply (proj1 (Forall_forall _ _) Hl).
    rewrite rel_args_slice. apply in_map, Hf. }
  assert (HbvG : forall q, q < n -> nth_error G1b (n + (k + m + n + 1) + n + q) = Some (bv q)).
  { intros q Hq. unfold G1b. rewrite nth_error_app2, LG1 by lia.
    replace (n + (k + m + n + 1) + n + q - (n + (k + m + n + 1) + n)) with q by lia.
    rewrite nth_error_map, nth_error_seq' by exact Hq. reflexivity. }
  assert (HF0 : forall x f, lookup F0 x = Some f -> exists q, nth_error R q = Some x /\ f = n + (k + m + n + 1) + n + q /\ q < n).
  { intros x f Hf. apply (lookup_combine_seq R _ x NdR f) in Hf as [q [Hq ->]]. exists q. split; [exact Hq |].
    split; [reflexivity |]. apply nth_error_Some_length' in Hq. exact Hq. }
  assert (Hfl0 : flags_ok G1b F0).
  { intros x f Hf. destruct (HF0 x f Hf) as [q [_ [-> Hq]]]. rewrite (HbvG q Hq). unfold bv. eauto. }
  assert (Hvb0 : nth_error G1b gvalid = Some (GB vb)).
  { unfold G1b. apply nth_error_app_l, nth_error_app_l. unfold gvalid.
    replace (n + k + m + n) with (n + (k + m + n)) by lia. apply Ht_in, Hvb. }
  assert (HtysD : forall r ts, lookup tys r = Some ts -> cols D r = Some ts).
  { intros r ts Hts. pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    rewrite <- (lookup_tys D R tys Htys r Hr0). exact Hts. }
  assert (HDtys : forall r ts, cols D r = Some ts -> lookup tys r = Some ts).
  { intros r ts Hts. unfold cols in Hts. destruct (find_decl D r) as [dcl|] eqn:Hf; [| discriminate].
    rewrite (lookup_tys D R tys Htys r); [unfold cols; rewrite Hf; exact Hts |].
    unfold R. apply rsort_in. exact (find_decl_name D r dcl Hf). }
  assert (Hin0 : forall q x, nth_error R q = Some x -> ne q = false -> forall vs, ~ In (x, vs) (norm inputs)).
  { intros q x Hq Hne vs Hin. unfold ne in Hne. rewrite Hq in Hne.
    assert (Hv : In vs (rel_args x (norm inputs))) by (apply in_rel_args, Hin).
    destruct (rel_args x (norm inputs)); [destruct Hv | discriminate]. }
  assert (Hd0 : forall x vs, In (x, vs) d0 <-> In (x, vs) s \/ In (x, vs) (norm inputs)).
  { intros x vs. rewrite <- !in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
  (* what the carried values give the strata *)
  assert (HcaG : forall dfp, (forall i h, nth_error H i = Some h -> exists g, nth_error t (k + i) = Some g /\ trep dfp h g) ->
            cached G1b Cc dfp).
  { intros dfp Hcap h c Hc. apply (lookup_combine_seq H (n + k) h NdH c) in Hc as [i [Hi ->]].
    destruct (Hcap i h Hi) as [g [Hg Hrep]]. exists g. split; [| exact Hrep].
    unfold G1b. apply nth_error_app_l, nth_error_app_l. replace (n + k + i) with (n + (k + i)) by lia. apply Ht_in, Hg. }
  assert (HarG : forall dfp, (forall r ts f, cols D r = Some ts -> In f (slice dfp r) -> length (snd f) = length ts) ->
            arity_ok C0 dfp).
  { intros dfp Hadp r ts f Hts Hf. exact (Hadp r ts f (HtysD r ts Hts) Hf). }
  assert (HsyG : forall d0p, vb = true ->
            (forall q x, nth_error R q = Some x -> nth_error t (k + m + q) = Some (GB false) -> same_on (fun y => y = x) d0p s) ->
            synced G1b F0 d0 d0p).
  { intros d0p Evb Hsyp x f Hf Hff. destruct (HF0 x f Hf) as [q [Hq [-> Hqn]]]. rewrite (HbvG q Hqn) in Hff. injection Hff as Hff.
    rewrite Evb in Hff. apply orb_false_iff in Hff as [Hc Hne].
    assert (Hcq : nth_error t (k + m + q) = Some (GB false)).
    { destruct (Hflg q Hqn) as [c Hc']. unfold cflag in Hc. rewrite Hc' in Hc. rewrite Hc', Hc. reflexivity. }
    intros y vs ->. rewrite Hd0. rewrite <- (Hsyp q x Hq Hcq x vs eq_refl).
    pose proof (Hin0 q x Hq Hne vs). tauto. }
  assert (Hpre1 : vb = true -> exists dfp dp, cached G1b Cc dfp /\ arity_ok C0 dfp /\ StronglySorted flt dp /\
            run_strata fuel (strata p) dp = Some dfp /\ synced G1b F0 d0 dp /\ strata_sep (strata p) [] = true).
  { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
    exists dfp, d0p. split; [exact (HcaG dfp Hcap) |]. split; [exact (HarG dfp Hadp) |].
    split; [exact Sdp |]. split; [exact Hrp |]. split; [exact (HsyG d0p Evb Hsyp) | exact Hsep]. }
  destruct (Hsem1 G1b d0 vb ltac:(cbn [ms_g ms0 s0 gs_ng]; unfold G1b; rewrite length_app, LG1, length_map, length_seq; lia)
              HT0 HA0 Sd0 Hfl0 Hvb0 Hpre1 G2 HG2) as [df [Hrun [Sdf [LG2 [Htf [Haf [Hfl1 Hsy1]]]]]]].
  cbn [ms_g ms0 ms_cache ms_valid ms_flags s0 gs_ctx] in *.
  destruct (run_defs_prefix ds2 G2 Gf HGf) as [G3 HG3].
  destruct (run_defs_prefix ds1 _ G2 HG2) as [G4 HG4].
  assert (HGin2 : forall x v, nth_error Gin x = Some v -> nth_error G2 x = Some v).
  { intros x v Hx. rewrite HG4. unfold G1b. rewrite <- !app_assoc. apply nth_error_app_l, Hx. }
  assert (Lsins : length sins = k) by exact (all_some_length' _ _ _ Hsins).
  assert (Lhs : length hs = k) by (unfold hs; rewrite !length_combine, length_seq, Lsins; lia).
  assert (Hvb2 : nth_error G2 gvalid = Some (GB vb)) by (rewrite HG4; apply nth_error_app_l, Hvb0).
  (* tick's next state *)
  set (s' := fst (apply_all df (next_rules p) [])).
  destruct (apply_all_spec df (next_rules p) []) as [Hall [_ [Hsrt _]]].
  assert (Ss' : StronglySorted flt s') by (apply Hsrt; constructor).
  assert (Hs'st : forall f, In f s' -> In (fst f) states).
  { intros f Hf. unfold s' in Hf. apply Hall in Hf as [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]].
    rewrite (apply_rule_head _ _ _ Hf). rewrite Est. apply states_in. exact (next_head_state p r Hwf Hr0). }
  assert (Hnext_iff : forall dd h vs, In (h, vs) (fst (apply_all dd (next_rules p) [])) <->
            exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out dd r)).
  { intros dd h vs. destruct (apply_all_spec dd (next_rules p) []) as [Hall' _]. rewrite Hall'. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]]. exists r.
      pose proof (apply_rule_head _ _ _ Hf) as Hhd. cbn in Hhd.
      split; [unfold rules_of; apply filter_In; split; [exact Hr0 | rewrite Hhd; apply String.eqb_refl] |].
      apply rule_out_iff. exact Hf.
    - intros [r [Hr0 Hf]]. right. apply in_flat_map. exists r.
      unfold rules_of in Hr0. apply filter_In in Hr0 as [Hr0 _]. split; [exact Hr0 |]. apply rule_out_iff. exact Hf. }
  assert (Hs'iff : forall h vs, In (h, vs) s' <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out df r))
    by (intros; apply Hnext_iff).
  (* each state relation's next table and deltas *)
  assert (Hnext : forall j h, nth_error states j = Some h -> exists e ts, nth_error tl j = Some e /\
            lookup tys h = Some ts /\ skip_entry (next_rules p) df Gf h ts (rel_args h s) e).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup ridx) states sins j h Hsins Hj) as [i [Hri Hsi]].
    apply (lookup_combine_seq R 0 h NdR i) in Hri as [i' [Hi' Ei]]. cbn in Ei. subst i'.
    assert (Hhs : nth_error hs j = Some (h, (n + j, i))).
    { unfold hs. apply nth_error_combine'; [exact Hj |]. apply nth_error_combine'; [apply nth_error_seq'; exact Hjk | exact Hsi]. }
    destruct (Hcar j h Hj) as [cs [ts [HGc [Hts [Hcs Lcs]]]]].
    assert (Hts1 : tyof (gs_ctx (ms_g ms1)) h = Some ts) by (unfold tyof; rewrite Hty1; exact Hts).
    assert (Hst_h : grole_of D h = Some State).
    { apply nth_error_In in Hj. rewrite Est in Hj. apply states_in in Hj as [_ Hj]. exact Hj. }
    assert (Hdh : forall vs, In (h, vs) df <-> In vs (rel_args h s) \/ In vs (rel_args h (norm inputs))).
    { intros vs. rewrite (strata_keep_states fuel p d0 df h vs Hwf Hrun Hst_h).
      rewrite <- in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
    destruct (Hsem2 G2 df vb LG2 Htf Haf Sdf Hfl1 Hvb2 Gf HGf j h (n + j) i ts cs (rel_args h s) (rel_args h (norm inputs))
                Hhs Hts1 (HGin2 _ _ HGc) Hcs (rel_args_sorted h s Ss) Lcs (HGin2 _ _ (Hrow h i Hi')) Hdh) as [e [He Hent]].
    { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
      exists dfp. split.
      - exact (Hsy1 Evb dfp d0p (HcaG dfp Hcap) (HarG dfp Hadp) Sdp Hrp (HsyG d0p Evb Hsyp) Hsep).
      - intros vs. rewrite in_rel_args, Hnxp. apply Hnext_iff. }
    exists e, ts. auto. }
  (* the step's results *)
  rewrite geval_tup in Hr.
  set (sidx := combine states tl) in *.
  set (L1 := map (fun tt => dec_table (fst tt) (snd tt)) outt) in Hr.
  set (L2 := map (fun x => XGlob (snd (fst x))) tl) in Hr.
  set (L3 := map (fun x => XGlob (snd x)) tl) in Hr.
  set (L4 := map (fun x => XGlob (fst (fst x))) tl) in Hr.
  set (L5 := map XGlob hT) in Hr.
  set (L6 := map (fun ir => match lookup sidx (fst ir) with
                            | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                    (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                            | None => nonempty_in (snd ir)
                            end) ridx) in Hr.
  destruct (gevals Gf [] (L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ [gtrue])) as [res|] eqn:Hev; [| discriminate].
  cbv beta iota zeta in Hr.
  destruct (all_some (map unrows (firstn (length res - length t) res))) as [rows|] eqn:Hrows; [| discriminate].
  cbv beta iota zeta in Hr. injection Hr as Htabs' Ha Hdl Houts.
  set (no := length outs0) in *.
  assert (Lout : length outt = no) by exact (all_some_length' _ _ _ Hout).
  assert (Ltl' : length tl = k) by (rewrite Ltl; exact Lhs).
  assert (LhT : length hT = m) by exact (all_some_length' _ _ _ HhT).
  assert (EL1 : length L1 = no) by (unfold L1; rewrite length_map; exact Lout).
  assert (EL2 : length L2 = k) by (unfold L2; rewrite length_map; exact Ltl').
  assert (EL3 : length L3 = k) by (unfold L3; rewrite length_map; exact Ltl').
  assert (EL4 : length L4 = k) by (unfold L4; rewrite length_map; exact Ltl').
  assert (EL5 : length L5 = m) by (unfold L5; rewrite length_map; exact LhT).
  assert (EL6 : length L6 = n) by (unfold L6, ridx; rewrite length_map, length_combine, length_seq; lia).
  assert (Lres : length res = no + k + k + (k + m + n + 1)).
  { rewrite (gevals_length _ _ _ _ Hev). rewrite !length_app, EL1, EL2, EL3, EL4, EL5, EL6. cbn [length]. lia. }
  assert (Lnr : length res - length t = no + k + k) by (rewrite Lres, Lt; lia).
  rewrite Lnr in Hrows, Htabs'.
  assert (Hcomp : forall x e, nth_error (L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ [gtrue]) x = Some e ->
            exists v, nth_error res x = Some v /\ geval Gf [] e = Some v).
  { intros x e Hx. destruct (gevals_nth Gf [] _ res x e Hev Hx) as [v [Hv Gv]]. eauto. }
  assert (Hrowx : forall x v vr, x < no + k + k -> nth_error res x = Some v -> v = raw_rows vr -> nth_error rows x = Some vr).
  { intros x v vr Hx Hv ->. assert (Hf : nth_error (firstn (no + k + k) res) x = Some (raw_rows vr)).
    { rewrite nth_error_firstn. rewrite (proj2 (PeanoNat.Nat.ltb_lt x (no + k + k)) Hx). exact Hv. }
    destruct (all_some_nth unrows _ rows x _ Hrows Hf) as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-. exact Ny. }
  assert (Htab : forall x v, nth_error res (no + k + k + x) = Some v -> nth_error t' x = Some v).
  { intros x v Hx. rewrite <- Htabs', nth_error_skipn. exact Hx. }
  assert (Hat : forall z e, nth_error (L4 ++ L5 ++ L6 ++ [gtrue]) z = Some e ->
            exists v, nth_error t' z = Some v /\ geval Gf [] e = Some v).
  { intros z e Hz. destruct (Hcomp (no + k + k + z) e) as [v [Hv Gv]].
    { rewrite nth_error_app2 by lia. replace (no + k + k + z - length L1) with (k + k + z) by lia.
      rewrite nth_error_app2 by lia. replace (k + k + z - length L2) with (k + z) by lia.
      rewrite nth_error_app2 by lia. replace (k + z - length L3) with z by lia. exact Hz. }
    exists v. split; [exact (Htab z v Hv) | exact Gv]. }
  (* the outputs *)
  assert (Fo : Forall2 (fun r vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (r, vs) df)
                 outs0 (firstn no rows)).
  { apply Forall2_nth_iff; [rewrite length_firstn, (all_some_length' _ _ _ Hrows), length_firstn; lia |].
    intros i r vss Hri Hv. rewrite nth_error_firstn in Hv.
    destruct (Nat.ltb i no) eqn:Li; [| discriminate]. apply PeanoNat.Nat.ltb_lt in Li.
    destruct (all_some_nth _ outs0 outt i r Hout Hri) as [[T ts] [ETt Nt]].
    destruct (tabof (gs_ctx s2) r) as [T'|] eqn:ET; [| discriminate].
    destruct (lookup tys r) as [ts'|]; [| discriminate]. injection ETt as -> ->.
    rewrite Hctx2 in ET. destruct (Htf r T ET) as [gT [HgT [gs [-> Hgs]]]].
    assert (HgTf : nth_error Gf T = Some (GA gs)) by (rewrite HG3; apply nth_error_app_l, HgT).
    destruct (Hcomp i (dec_table T ts)) as [v [Hv' Gv]].
    { rewrite nth_error_app1 by lia. unfold L1. rewrite nth_error_map, Nt. reflexivity. }
    destruct (dec_table_ok Gf T ts gs v HgTf Gv) as [vss' [-> Hvss]].
    rewrite (Hrowx i _ vss' ltac:(lia) Hv' eq_refl) in Hv. injection Hv as <-. rewrite Hgs in Hvss. injection Hvss as <-.
    split; [apply slice_sorted, Sdf |]. intros vs. apply in_slice. }
  (* the deltas, and the next tables *)
  assert (Hdelta : forall j h, nth_error states j = Some h -> exists gN ga gl ts ol ovs, nth_error tl j = Some (gN, ga, gl) /\
            cols D h = Some ts /\ nth_error Gf gN = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
            ovs = rel_args h s' /\ Forall (fun vs => length vs = length ts) ovs /\
            (exists va, nth_error Gf ga = Some (raw_rows va) /\ nth_error rows (no + j) = Some va /\ StronglySorted rlt va /\
               forall vs, In vs va <-> In (h, vs) s' /\ ~ In (h, vs) s) /\
            (exists vd, nth_error Gf gl = Some (raw_rows vd) /\ nth_error rows (no + k + j) = Some vd /\ StronglySorted rlt vd /\
               forall vs, In vs vd <-> In (h, vs) s /\ ~ In (h, vs) s')).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hnext j h Hj) as [[[gN ga] gl] [ts [He [Hts Hent]]]].
    destruct Hent as [ol [ovs [HN [Hod [So [Lo [Io [[va [Hva [Sva Iva]]] [vd [Hvd [Svd Ivd]]]]]]]]]]].
    assert (Iovs : forall vs, In vs ovs <-> In (h, vs) s') by (intros vs; rewrite Io, Hs'iff; reflexivity).
    exists gN, ga, gl, ts, ol, ovs. split; [exact He |]. split; [exact (HtysD h ts Hts) |].
    split; [exact HN |]. split; [exact Hod |].
    split; [apply rlt_unique; [exact So | apply rel_args_sorted, Ss' |]; intros vs; rewrite in_rel_args; apply Iovs |].
    split; [exact Lo |]. split.
    - exists va. split; [exact Hva |].
      destruct (Hcomp (no + j) (XGlob ga)) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. unfold L2. rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite Hva in Gv. injection Gv as <-.
      split; [exact (Hrowx (no + j) _ va ltac:(lia) Hv eq_refl) |]. split; [exact Sva |].
      intros vs. rewrite Iva, Iovs, in_rel_args. reflexivity.
    - exists vd. split; [exact Hvd |].
      destruct (Hcomp (no + k + j) (XGlob gl)) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + k + j - length L1) with (k + j) by lia.
        rewrite nth_error_app2 by lia. replace (k + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. unfold L3. rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite Hvd in Gv. injection Gv as <-.
      split; [exact (Hrowx (no + k + j) _ vd ltac:(lia) Hv eq_refl) |]. split; [exact Svd |].
      intros vs. rewrite Ivd, Iovs, in_rel_args. reflexivity. }
  (* the facts *)
  assert (Lrows : length rows = no + k + k) by (rewrite (all_some_length' _ _ _ Hrows), length_firstn; lia).
  assert (Fa : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s' /\ ~ In (h, vs) s)
                 states (firstn k (skipn no rows))).
  { apply Forall2_nth_iff; [rewrite length_firstn, length_skipn, Lrows; fold k; lia |].
    intros j h vss Hj Hv. rewrite nth_error_firstn in Hv. destruct (Nat.ltb j k) eqn:Lj; [| discriminate].
    rewrite nth_error_skipn in Hv.
    destruct (Hdelta j h Hj) as [gN [ga [gl [ts [ol [ovs [_ [_ [_ [_ [_ [_ [[va [_ [Hva [Sva Iva]]]] _]]]]]]]]]]]]].
    rewrite Hva in Hv. injection Hv as <-. auto. }
  assert (Fd : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s /\ ~ In (h, vs) s')
                 states (skipn (no + k) rows)).
  { apply Forall2_nth_iff; [rewrite length_skipn, Lrows; fold k; lia |].
    intros j h vss Hj Hv. rewrite nth_error_skipn in Hv.
    destruct (Hdelta j h Hj) as [gN [ga [gl [ts [ol [ovs [_ [_ [_ [_ [_ [_ [_ [vd [_ [Hvd [Svd Ivd]]]]]]]]]]]]]]]]].
    rewrite Hvd in Hv. injection Hv as <-. auto. }
  destruct (facts_of_spec _ outs0 _ (filter_sorted_sub _ R SR) Fo) as [So' Io'].
  destruct (facts_of_spec _ states _ SS Fa) as [Sa' Ia'].
  destruct (facts_of_spec _ states _ SS Fd) as [Sd' Id'].
  assert (Hsr' : forall f, In f s -> In (fst f) states) by (intros f Hf; rewrite Est; exact (Hsr f Hf)).
  exists s'. split; [| split; [| split]].
  - assert (Eo : outputs D df = outs).
    { rewrite <- Houts, outputs_eq. apply fsorted_unique; [apply sorted_filter, Sdf | exact So' |].
      intros [x vs]. rewrite filter_In, Io'. cbn [fst snd]. unfold outs0. rewrite filter_In.
      rewrite has_role_out. unfold R. rewrite rsort_in. fold D.
      destruct (grole_of D x) as [[]|]; split; intros H0; intuition congruence. }
    rewrite tick_eq. fold d0. fold D. rewrite Hrun. cbv zeta. rewrite Eo. reflexivity.
  - (* what the next carried values stand for *)
    assert (Lt' : length t' = k + m + n + 1) by (rewrite <- Htabs', length_skipn, Lres; lia).
    split; [exact Lt' |]. split.
    { split; [rewrite length_firstn, Lt'; rewrite <- Est; fold k; lia |].
      split; [exact Ss' |]. split; [intros f Hf; rewrite <- Est; exact (Hs'st f Hf) |].
      intros j h Hj. rewrite <- Est in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      destruct (Hdelta j h Hj) as [gN [ga [gl [ts [ol [ovs [He [Hts [HN [Hod [Eovs [Lo _]]]]]]]]]]]].
      exists ol, ts. split.
      - try change (length (states_of p)) with k. rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt j k) Hjk).
        destruct (Hat j (XGlob gN)) as [v [Hv Gv]].
        { rewrite nth_error_app1 by lia. unfold L4. rewrite nth_error_map, He. reflexivity. }
        cbn [geval] in Gv. rewrite HN in Gv. injection Gv as <-. exact Hv.
      - split; [exact Hts |]. rewrite <- Eovs. auto. }
    (* the flags it leaves *)
    assert (HGinf : forall x v, nth_error Gin x = Some v -> nth_error Gf x = Some v).
    { intros x v Hx. rewrite HG3. apply nth_error_app_l, HGin2, Hx. }
    assert (Hne_ev : forall q x, nth_error R q = Some x -> geval Gf [] (nonempty_in q) = Some (GB (ne q))).
    { intros q x Hq. unfold nonempty_in. rewrite geval_matchl. cbn [geval]. rewrite (HGinf q _ (Hrow x q Hq)).
      unfold ne. rewrite Hq. destruct (rel_args x (norm inputs)); reflexivity. }
    assert (Hmt : forall g rs0, nth_error Gf g = Some (raw_rows rs0) ->
              geval Gf [] (XMatchL (XGlob g) gfalse gtrue) = Some (GB (match rs0 with [] => false | _ => true end))).
    { intros g0 rs0 Hg0. rewrite geval_matchl. cbn [geval]. rewrite Hg0. destruct rs0; reflexivity. }
    assert (HL6 : forall q x, nth_error R q = Some x -> nth_error L6 q =
              Some (match lookup sidx x with
                    | Some (_, ga, gl) => gor (nonempty_in q)
                                            (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                    | None => nonempty_in q
                    end)).
    { intros q x Hq. unfold L6. rewrite nth_error_map.
      assert (E : @nth_error (string * nat) ridx q = Some (x, q)) by exact (nth_combine_seq R 0 q x Hq).
      rewrite E. reflexivity. }
    assert (Hoflag : forall q x, nth_error R q = Some x -> exists b, nth_error t' (k + m + q) = Some (GB b) /\
              (b = false -> same_on (fun y => y = x) d0 s')).
    { intros q x Hq. assert (Hqn : q < n) by (apply nth_error_Some_length' in Hq; exact Hq).
      assert (Hnq : nth_error ridx q = Some (x, q)) by exact (nth_combine_seq R 0 q x Hq).
      destruct (in_dec string_dec x states) as [Hxs | Hxs].
      - destruct (In_nth_error states x Hxs) as [j Hj].
        destruct (Hdelta j x Hj) as [gN [ga [gl [ts [ol [ovs [He [_ [_ [_ [Eovs [_ [[va [Hva [_ [_ Iva]]]] [vd [Hvd [_ [_ Ivd]]]]]]]]]]]]]]]]].
        assert (Hlk : lookup sidx x = Some (gN, ga, gl)) by exact (lookup_combine_nth states tl j x _ NdS Hj He).
        destruct (Hat (k + m + q) (gor (nonempty_in q) (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))))
          as [v [Hv Gv]].
        { rewrite nth_error_app2 by lia. replace (k + m + q - length L4) with (m + q) by lia.
          rewrite nth_error_app2 by lia. replace (m + q - length L5) with q by lia.
          rewrite nth_error_app1 by lia. rewrite (HL6 q x Hq), Hlk. reflexivity. }
        rewrite !geval_gor, (Hne_ev q x Hq), (Hmt ga va Hva), (Hmt gl vd Hvd) in Gv.
        destruct (ne q) eqn:Ene; [injection Gv as <-; exists true; split; [exact Hv | discriminate] |].
        destruct va as [|va0 va']; [| injection Gv as <-; exists true; split; [exact Hv | discriminate]].
        destruct vd as [|vd0 vd']; [| injection Gv as <-; exists true; split; [exact Hv | discriminate]].
        injection Gv as <-. exists false. split; [exact Hv |]. intros _ y vs ->. rewrite Hd0.
        pose proof (Hin0 q x Hq Ene vs) as Hni.
        destruct (in_dec fact_eq_dec (x, vs) s) as [Hs | Hs]; destruct (in_dec fact_eq_dec (x, vs) s') as [Hs' | Hs'].
        + tauto.
        + exfalso. apply (proj2 (Ivd vs)). auto.
        + exfalso. apply (proj2 (Iva vs)). auto.
        + tauto.
      - assert (Hlk : lookup sidx x = None) by exact (lookup_combine_none states tl x Hxs).
        destruct (Hat (k + m + q) (nonempty_in q)) as [v [Hv Gv]].
        { rewrite nth_error_app2 by lia. replace (k + m + q - length L4) with (m + q) by lia.
          rewrite nth_error_app2 by lia. replace (m + q - length L5) with q by lia.
          rewrite nth_error_app1 by lia. rewrite (HL6 q x Hq), Hlk. reflexivity. }
        rewrite (Hne_ev q x Hq) in Gv. injection Gv as <-. exists (ne q). split; [exact Hv |].
        intros Ene y vs ->. rewrite Hd0. pose proof (Hin0 q x Hq Ene vs) as Hni. split.
        + intros [Hs | Hs]; [exfalso; apply Hxs, (Hsr' _ Hs) | contradiction].
        + intros Hs'. exfalso. apply Hxs, (Hs'st _ Hs'). }
    split.
    { intros q Hq. change (length (rsort (map rname (decls p)))) with n in Hq.
      destruct (nth_error R q) as [x|] eqn:Hx; [| apply nth_error_None in Hx; lia].
      destruct (Hoflag q x Hx) as [b [Hb _]]. exists b. exact Hb. }
    exists true. split.
    { destruct (Hat (k + m + n) gtrue) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (k + m + n - length L4) with (m + n) by lia.
        rewrite nth_error_app2 by lia. replace (m + n - length L5) with n by lia.
        rewrite nth_error_app2 by lia. replace (n - length L6) with 0 by lia. reflexivity. }
      cbn in Gv. injection Gv as <-. exact Hv. }
    intros _. exists d0, df. split; [exact Sd0 |]. split; [exact Hrun |].
    split.
    { intros r ts f Hts Hf. apply (Haf r ts f); [unfold tyof; rewrite Hty1; cbn [cc_ty C0]; exact (HDtys r ts Hts) | exact Hf]. }
    split.
    { intros i h Hi. destruct (all_some_nth _ H hT i h HhT Hi) as [T [ET NT]].
      rewrite Hctx2 in ET. destruct (Htf h T ET) as [g [Hg Hrep]].
      destruct (Hat (k + i) (XGlob T)) as [v [Hv Gv]].
      { assert (Hi' : i < m) by (apply nth_error_Some_length' in Hi; exact Hi).
        rewrite nth_error_app2 by lia. replace (k + i - length L4) with i by lia.
        rewrite nth_error_app1 by lia. unfold L5. rewrite nth_error_map, NT. reflexivity. }
      cbn [geval] in Gv. rewrite HG3, (nth_error_app_l _ _ _ _ Hg) in Gv. injection Gv as <-.
      exists g. split; [exact Hv | exact Hrep]. }
    split.
    { intros q x Hq Hff. destruct (Hoflag q x Hq) as [b [Hb Hs]]. assert (Hff2 : nth_error t' (k + m + q) = Some (GB false)) by exact Hff. rewrite Hb in Hff2. injection Hff2 as ->. exact (Hs eq_refl). }
    intros f. reflexivity.
  - rewrite <- Ha. apply fsorted_unique; [exact Sa' | apply fresh_sorted, Ss' |].
    intros f. rewrite (fresh_iff s' s f Ss' Ss). etransitivity; [exact (Ia' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (Hs'st _ H1) | auto].
  - rewrite <- Hdl. apply fsorted_unique; [exact Sd' | apply fresh_sorted, Ss |].
    intros f. rewrite (fresh_iff s s' f Ss Ss'). etransitivity; [exact (Id' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (Hsr' _ H1) | auto].
Qed.


(** ** The theorems GirServer uses *)

Theorem genm_load_spec : forall fuel p g s t,
  genm fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepm fuel p t s.
Proof. exact genm_load_spec'. Qed.

Theorem genm_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genm fuel p = Some g -> crepm fuel p t s ->
  genc_tick g t inputs = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepm fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof. exact genm_tick_spec'. Qed.
