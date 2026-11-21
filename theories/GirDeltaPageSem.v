(** * Kept ordered lists for pages: what the two rules derive

    The meaning, in the reference semantics ([Semantics.consequence]), of a
    page's collect ([coll_parts]) and window ([win_parts]): the collect
    derives, for each request key, the canonical list of the collected
    values ([cvals]); the window derives, for each request row, the rows of
    that list between the row's bounds. [GirDeltaPage]'s code computes the
    window from a kept list of the values' leaves ([kvals]); [nest] is the
    value of a leaf list. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Semantics Plan Gir GirFacts GirGen GirProof GirCarried GirDeltaPage.
From OC Require TopK.
Import ListNotations.

(** ** Leaves *)

Definition lval (l : leaf) (vs : list value) : option value :=
  match l with
  | LCol i => nth_error vs i
  | LSub c i => match nth_error vs i with Some (VInt t) => Some (VInt (c - t)) | _ => None end
  end.

Definition kvals (ls : list leaf) (vs : list value) : option (list value) := all_some (map (fun l => lval l vs) ls).

(** A leaf list's value: right-nested pairs. *)
Fixpoint nest (ws : list value) : value :=
  match ws with
  | [] => VUnit
  | w :: ws' => match ws' with [] => w | _ => VPair w (nest ws') end
  end.

Definition cval (ls : list leaf) (vs : list value) : option value := option_map nest (kvals ls vs).

(** The collected values of a database: each row's of the source. *)
Definition cvals (ls : list leaf) (Sr : rel) (d : db) : list value :=
  flat_map (fun vs => match cval ls vs with Some v => [v] | None => [] end) (rel_args Sr d).

Lemma in_cvals : forall ls Sr d v, In v (cvals ls Sr d) <-> exists vs, In (Sr, vs) d /\ cval ls vs = Some v.
Proof.
  intros ls Sr d v. unfold cvals. rewrite in_flat_map. split.
  - intros [vs [Hvs Hv]]. apply in_rel_args in Hvs. destruct (cval ls vs) as [w|] eqn:E; [| destruct Hv].
    destruct Hv as [<- | []]. eauto.
  - intros [vs [Hvs Hv]]. exists vs. split; [apply in_rel_args, Hvs |]. rewrite Hv. left. reflexivity.
Qed.

Lemma slot_of_nth : forall xs x i, slot_of xs x = Some i -> nth_error xs i = Some x.
Proof.
  induction xs as [|y xs IH]; intros x i H; cbn in H; [discriminate |].
  destruct (String.eqb x y) eqn:E; [injection H as <-; apply String.eqb_eq in E; subst; reflexivity |].
  destruct (slot_of xs x) as [j|] eqn:Ej; cbn in H; [| discriminate]. injection H as <-. cbn. apply IH, Ej.
Qed.

(** Variables standing for a row's columns. *)
Definition vars_of (s : env) (xs : list string) (vs : list value) : Prop :=
  forall i x, nth_error xs i = Some x -> lookup s x = nth_error vs i.

Lemma leaf_eval : forall xs e l s vs, leaf_of xs e = Some l -> vars_of s xs vs -> eval s e = lval l vs.
Proof.
  intros xs e l s vs H A. destruct e; try discriminate.
  - cbn in H. destruct (slot_of xs x) as [i|] eqn:E; cbn in H; [| discriminate]. injection H as <-. cbn.
    exact (A i x (slot_of_nth xs x i E)).
  - destruct o; try discriminate. destruct e1; try discriminate. destruct v; try discriminate.
    destruct t; try discriminate. destruct e2; try discriminate. cbn in H.
    destruct (slot_of xs x) as [i|] eqn:E; cbn in H; [| discriminate]. injection H as <-. cbn.
    rewrite (A i x (slot_of_nth xs x i E)). destruct (nth_error vs i) as [[]|]; reflexivity.
Qed.

Lemma leaves_nonempty : forall xs e ls, leaves_of xs e = Some ls -> ls <> [].
Proof.
  intros xs e ls H. destruct e; cbn [leaves_of] in H; unfold obind in H;
    match type of H with
    | context [leaves_of ?a ?b] => destruct (leaf_of xs e1); [| discriminate]; destruct (leaves_of a b); [| discriminate]
    | context [leaf_of ?a ?b] => destruct (leaf_of a b); [| discriminate]
    end; injection H as <-; discriminate.
Qed.
Lemma leaves_eval : forall xs e ls s vs, leaves_of xs e = Some ls -> vars_of s xs vs -> eval s e = cval ls vs.
Proof.
  intros xs e. induction e as [x| | |o a IHa b IHb|a IHa b IHb| | | | | | | | | |]; intros ls s vs H A;
    try (cbn [leaves_of] in H; destruct (leaf_of xs _) as [l|] eqn:El; cbn in H; [| discriminate];
         injection H as <-; rewrite (leaf_eval _ _ _ _ _ El A); unfold cval, kvals; cbn [map all_some];
         destruct (lval l vs); reflexivity).
  cbn [leaves_of] in H. destruct (leaf_of xs a) as [l|] eqn:El; cbn in H; [| discriminate].
  destruct (leaves_of xs b) as [ls'|] eqn:Eb; cbn in H; [| discriminate]. injection H as <-.
  cbn [eval]. rewrite (leaf_eval _ _ _ _ _ El A), (IHb _ _ _ eq_refl A). unfold cval, kvals. cbn [map all_some].
  destruct (lval l vs) as [w|]; [| reflexivity]. destruct (all_some (map (fun l0 => lval l0 vs) ls')) as [ws|] eqn:Ews; [| reflexivity].
  cbn. destruct ws as [|w' ws'].
  - exfalso. apply (leaves_nonempty _ _ _ Eb). apply all_some_length in Ews. rewrite length_map in Ews.
    destruct ls'; [reflexivity | discriminate].
  - reflexivity.
Qed.

(** ** Expressions over a slot list, evaluated in a rule's environment *)

Definition slots_of (s : env) (cx : list string) (sv : list value) : Prop :=
  forall x i, slot_of cx x = Some i -> lookup s x = nth_error sv i.

Lemma slots_cons : forall s cx sv x v, slots_of s cx sv -> slots_of ((x, v) :: s) (x :: cx) (v :: sv).
Proof.
  intros s cx sv x v H y i Hy. cbn in Hy |- *. destruct (String.eqb y x) eqn:E.
  - injection Hy as <-. reflexivity.
  - destruct (slot_of cx y) as [j|] eqn:Ej; cbn in Hy; [| discriminate]. injection Hy as <-. cbn. apply H, Ej.
Qed.

(** When the compiled expression has a value, the expression has it. *)
Lemma texp_sound : forall e cx sv s v, slots_of s cx sv -> teval sv (texp cx e) = Some v -> eval s e = Some v.
Proof.
  induction e as [x | c t | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | t a IHa | t a IHa
                 | a IHa x l IHl y r IHr | c IHc a IHa b IHb | x a IHa b IHb | t | h IHh tl IHt
                 | l IHl i IHi x acc b IHb];
    intros cx sv s v A H; cbn [texp teval] in H; cbn [eval].
  - destruct (slot_of cx x) as [k|] eqn:E; [| discriminate]. cbn in H. rewrite (A x k E). exact H.
  - exact H.
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate]. rewrite (IHa _ _ _ _ A Ea). exact H.
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate].
    destruct (teval sv (texp cx b)) as [vb|] eqn:Eb; [| discriminate]. rewrite (IHa _ _ _ _ A Ea), (IHb _ _ _ _ A Eb). exact H.
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate].
    destruct (teval sv (texp cx b)) as [vb|] eqn:Eb; [| discriminate]. rewrite (IHa _ _ _ _ A Ea), (IHb _ _ _ _ A Eb). exact H.
  - destruct (teval sv (texp cx a)) as [[]|] eqn:Ea; try discriminate. rewrite (IHa _ _ _ _ A Ea). exact H.
  - destruct (teval sv (texp cx a)) as [[]|] eqn:Ea; try discriminate. rewrite (IHa _ _ _ _ A Ea). exact H.
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate]. rewrite (IHa _ _ _ _ A Ea). exact H.
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate]. rewrite (IHa _ _ _ _ A Ea). exact H.
  - destruct (teval sv (texp cx a)) as [[]|] eqn:Ea; try discriminate; rewrite (IHa _ _ _ _ A Ea).
    + exact (IHl _ _ _ _ (slots_cons s cx sv x _ A) H).
    + exact (IHr _ _ _ _ (slots_cons s cx sv y _ A) H).
  - destruct (teval sv (texp cx c)) as [[]|] eqn:Ec; try discriminate. rewrite (IHc _ _ _ _ A Ec).
    destruct b0; [exact (IHa _ _ _ _ A H) | exact (IHb _ _ _ _ A H)].
  - destruct (teval sv (texp cx a)) as [va|] eqn:Ea; [| discriminate]. rewrite (IHa _ _ _ _ A Ea).
    exact (IHb _ _ _ _ (slots_cons s cx sv x _ A) H).
  - exact H.
  - destruct (teval sv (texp cx h)) as [vh|] eqn:Eh; [| discriminate].
    destruct (teval sv (texp cx tl)) as [vt|] eqn:Et; [| discriminate]. rewrite (IHh _ _ _ _ A Eh), (IHt _ _ _ _ A Et). exact H.
  - destruct (teval sv (texp cx l)) as [vl|] eqn:El; [| discriminate].
    destruct (teval sv (texp cx i)) as [vi|] eqn:Ei; [| discriminate]. rewrite (IHl _ _ _ _ A El), (IHi _ _ _ _ A Ei).
    clear El Ei IHl IHi.
    revert v H. induction vl as [| | | | | | | | hh _ tt IHt]; intros v H; try discriminate; [exact H |].
    destruct ((fix go (v0 : value) : option value :=
               match v0 with
               | VNil => Some vi
               | VCons h t => match go t with Some va => teval (h :: va :: sv) (texp (x :: acc :: cx) b) | None => None end
               | _ => None
               end) tt) as [va|] eqn:Eg; [| discriminate].
    rewrite (IHt va eq_refl).
    apply (IHb (x :: acc :: cx) (hh :: va :: sv)); [| exact H].
    apply slots_cons, slots_cons, A.
Qed.

(** ** The collect *)

Lemma pvars_map : forall ps xs, pvars ps = Some xs -> ps = map PVar xs.
Proof.
  induction ps as [|p ps IH]; intros xs H; cbn in H; [injection H as <-; reflexivity |].
  destruct p as [x| |]; try discriminate. destruct (pvars ps) as [ys|] eqn:E; [| discriminate].
  injection H as <-. cbn. f_equal. apply IH. reflexivity.
Qed.

Lemma forall2_vars : forall s xs vs, Forall2 (pmatch s) (map PVar xs) vs <-> length vs = length xs /\ vars_of s xs vs.
Proof.
  intros s xs. induction xs as [|x xs IH]; intros vs; cbn [map].
  - split; [intros H; inversion H; subst; split; [reflexivity | intros [|i] y Hy; discriminate] |].
    intros [L _]. destruct vs; [constructor | discriminate].
  - split.
    + intros H. inversion H as [| ? v ? vs' Hm Hr]; subst. apply IH in Hr as [L A]. cbn in Hm.
      split; [cbn; f_equal; exact L |]. intros [|i] y Hy; cbn in Hy |- *; [injection Hy as <-; exact Hm | apply A, Hy].
    + intros [L A]. destruct vs as [|v vs]; [discriminate |]. constructor.
      * cbn. exact (A 0 x eq_refl).
      * apply IH. split; [cbn in L; lia |]. intros i y Hy. exact (A (S i) y Hy).
Qed.

Lemma key_at_spec : forall rv ps i ka, key_at rv i ps = Some ka ->
  i <= ka /\ forall s ivs, Forall2 (pmatch s) ps ivs <->
    length ivs = length ps /\ exists w, nth_error ivs (ka - i) = Some w /\ lookup s rv = Some w.
Proof.
  intros rv ps. induction ps as [|p ps IH]; intros i ka H; cbn in H; [discriminate |].
  destruct p as [x| |].
  - destruct (String.eqb x rv && forallb (fun p => match p with PWild => true | _ => false end) ps) eqn:E; [| discriminate].
    injection H as <-. apply andb_true_iff in E as [E W]. apply String.eqb_eq in E. subst x.
    split; [lia |]. replace (i - i) with 0 by lia. intros s ivs.
    assert (Hw : forall l, Forall2 (pmatch s) ps l <-> length l = length ps).
    { clear IH. induction ps as [|q ps IHp]; intros l; cbn in W.
      - split; [intros Hl; inversion Hl; reflexivity | intros L; destruct l; [constructor | discriminate]].
      - destruct q; try discriminate. split.
        + intros Hl. inversion Hl as [| ? ? ? ? _ Hr]; subst. cbn. f_equal. apply IHp; assumption.
        + intros L. destruct l as [|v l]; [discriminate |]. constructor; [exact I |]. apply IHp; [exact W | cbn in L; lia]. }
    split.
    + intros Hl. inversion Hl as [| ? w ? ivs' Hm Hr]; subst. cbn in Hm. apply Hw in Hr.
      split; [cbn; f_equal; exact Hr |]. exists w. auto.
    + intros [L [w [Hn Hl]]]. destruct ivs as [|w' ivs]; [discriminate |]. cbn in Hn. injection Hn as ->.
      constructor; [exact Hl |]. apply Hw. cbn in L. lia.
  - destruct (IH (S i) ka H) as [Le Hs]. split; [lia |]. intros s ivs. split.
    + intros Hl. inversion Hl as [| ? w ? ivs' _ Hr]; subst. apply Hs in Hr as [L [w' [Hn Hlk]]].
      split; [cbn; f_equal; exact L |]. exists w'. split; [| exact Hlk].
      replace (ka - i) with (S (ka - S i)) by lia. exact Hn.
    + intros [L [w [Hn Hlk]]]. destruct ivs as [|w0 ivs]; [discriminate |]. constructor; [exact I |].
      apply Hs. split; [cbn in L; lia |]. exists w. split; [| exact Hlk].
      replace (ka - i) with (S (ka - S i)) in Hn by lia. exact Hn.
  - discriminate.
Qed.

(** A request key: some request row of [np] columns has it at [ka]. *)
Definition key_rows (Ir : rel) (ka np : nat) (d : db) (rv : value) : Prop :=
  exists ivs, In (Ir, ivs) d /\ length ivs = np /\ nth_error ivs ka = Some rv.

Lemma lookup_cons_ne : forall {A} (s : list (string * A)) x y v, x <> y -> lookup ((y, v) :: s) x = lookup s x.
Proof. intros A s x y v H. cbn. destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; contradiction | reflexivity]. Qed.

Lemma vars_combine : forall xs vs, distinct xs = true -> length vs = length xs -> vars_of (combine xs vs) xs vs.
Proof.
  induction xs as [|x xs IH]; intros vs Hd L i y Hy; [destruct i; discriminate |].
  destruct vs as [|v vs]; [discriminate |]. cbn in Hd. apply andb_true_iff in Hd as [Hn Hd].
  destruct i as [|i]; cbn in Hy |- *.
  - injection Hy as <-. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb y x) eqn:E.
    + apply String.eqb_eq in E. subst y. exfalso. apply negb_true_iff in Hn. apply (proj2 (not_true_iff_false _) Hn).
      apply existsb_exists. exists x. split; [apply nth_error_In with i; exact Hy | apply String.eqb_refl].
    + apply (IH vs Hd ltac:(cbn in L; lia) i y Hy).
Qed.

(** One collected value of a request key. *)
Lemma coll_group : forall rc hc Ir ka npc Sr ns ls T d k v,
  coll_parts rc = Some (hc, Ir, ka, npc, Sr, ns, ls) -> ragg rc = Some T ->
  (forall vs, In (Sr, vs) d -> length vs = ns) ->
  agg_group (in_db d) rc T k v <-> exists rv, k = [rv] /\ key_rows Ir ka npc d rv /\ In v (cvals ls Sr d).
Proof.
  intros rc hc Ir ka npc Sr ns ls T d k v Hc Ha Har. unfold coll_parts in Hc. rewrite Ha in Hc.
  destruct (head_args rc) as [|[rv| | | | | | | | | | | | | |] [|]] eqn:Eh; try discriminate.
  destruct (body rc) as [|[Ir' psI| | | |] [|[Sr' psS| | | |] [|]]] eqn:Eb; try discriminate.
  destruct (pvars psS) as [xs|] eqn:Ex; cbn [obind] in Hc; [| discriminate].
  destruct (key_at rv 0 psI) as [ka'|] eqn:Ek; cbn [obind] in Hc; [| discriminate].
  destruct (leaves_of xs T) as [ls'|] eqn:El; cbn [obind] in Hc; [| discriminate].
  destruct (distinct xs && negb (existsb (String.eqb rv) xs) && covers (length xs) ls' && negb (String.eqb Ir' Sr')
            && negb (String.eqb (head rc) Ir') && negb (String.eqb (head rc) Sr')) eqn:Ec; [| discriminate].
  injection Hc as <- <- <- <- <- <- <-.
  apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec _].
  apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Hd Hrv].
  apply negb_true_iff in Hrv.
  pose proof (pvars_map _ _ Ex) as ->.
  destruct (key_at_spec rv psI 0 ka' Ek) as [_ Hks].
  unfold agg_group. rewrite Eb, Eh. split.
  - intros [s [Hall [Hk Hv]]]. inversion Hall as [| ? ? H1 Hall']; subst. inversion Hall' as [| ? ? H2 _]; subst.
    destruct H1 as [ivs [Hi Hmi]]. destruct H2 as [svs [Hs Hms]].
    apply Hks in Hmi as [Li [w [Hn Hl]]]. rewrite PeanoNat.Nat.sub_0_r in Hn.
    apply forall2_vars in Hms as [Ls Vs].
    cbn in Hk. rewrite Hl in Hk. injection Hk as <-.
    exists w. split; [reflexivity |]. split; [exists ivs; auto |].
    apply in_cvals. exists svs. split; [exact Hs |]. rewrite <- (leaves_eval _ _ _ _ _ El Vs). exact Hv.
  - intros [rv' [-> [[ivs [Hi [Li Hn]]] Hv]]]. apply in_cvals in Hv as [svs [Hs Hv]].
    assert (Ls : length svs = length xs) by (rewrite (Har svs Hs); reflexivity).
    exists ((rv, rv') :: combine xs svs). split.
    + constructor; [| constructor; [| constructor]].
      * exists ivs. split; [exact Hi |]. apply Hks. split; [exact Li |]. exists rv'.
        rewrite PeanoNat.Nat.sub_0_r. split; [exact Hn |]. cbn. rewrite String.eqb_refl. reflexivity.
      * exists svs. split; [exact Hs |]. apply forall2_vars. split; [exact Ls |].
        intros i x Hx. rewrite lookup_cons_ne.
        -- exact (vars_combine xs svs Hd Ls i x Hx).
        -- intros ->. apply (proj2 (not_true_iff_false _) Hrv).
           apply existsb_exists. exists rv. split; [apply nth_error_In with i; exact Hx | apply String.eqb_refl].
    + split; [cbn; rewrite String.eqb_refl; reflexivity |].
      rewrite <- Hv. apply (leaves_eval _ _ _ _ _ El).
      intros i x Hx. rewrite lookup_cons_ne.
      * exact (vars_combine xs svs Hd Ls i x Hx).
      * intros ->. apply (proj2 (not_true_iff_false _) Hrv).
        apply existsb_exists. exists rv. split; [apply nth_error_In with i; exact Hx | apply String.eqb_refl].
Qed.

(** The collect's facts: for each request key, the canonical list of the
    collected values, when there are some. *)
Theorem coll_cons : forall rc hc Ir ka npc Sr ns ls d f,
  coll_parts rc = Some (hc, Ir, ka, npc, Sr, ns, ls) ->
  (forall vs, In (Sr, vs) d -> length vs = ns) ->
  consequence (in_db d) rc f <->
  exists rv, key_rows Ir ka npc d rv /\ cvals ls Sr d <> [] /\ f = (hc, [rv; list_to_value (canon (cvals ls Sr d))]).
Proof.
  intros rc hc Ir ka npc Sr ns ls d f Hc Har.
  assert (Hagg : exists T, ragg rc = Some T /\ head rc = hc).
  { unfold coll_parts in Hc. destruct (ragg rc) as [T|]; [| discriminate].
    destruct (head_args rc) as [|[rv| | | | | | | | | | | | | |] [|]]; try discriminate.
    destruct (body rc) as [|[Ir' psI| | | |] [|[Sr' psS| | | |] [|]]]; try discriminate.
    destruct (pvars psS); cbn [obind] in Hc; [| discriminate]. destruct (key_at rv 0 psI); cbn [obind] in Hc; [| discriminate].
    destruct (leaves_of l T); cbn [obind] in Hc; [| discriminate].
    destruct (_ && _); [| discriminate]. injection Hc as Eh _. eauto. }
  destruct Hagg as [T [Ha Eh]].
  unfold consequence. rewrite Ha. unfold agg_consequence. rewrite Eh. split.
  - intros [k [l [[v Hv] [Sl [Hl ->]]]]].
    destruct (proj1 (coll_group rc hc Ir ka npc Sr ns ls T d k v Hc Ha Har) Hv) as [rv [-> [Hk Hin]]].
    exists rv. split; [exact Hk |]. split; [intros E; rewrite E in Hin; destruct Hin |].
    assert (El : l = canon (cvals ls Sr d)).
    { apply sorted_unique; [exact Sl | apply canon_sorted |]. intros w. rewrite Hl, canon_in.
      rewrite (coll_group rc hc Ir ka npc Sr ns ls T d [rv] w Hc Ha Har). split.
      - intros [rv' [_ [_ Hw]]]. exact Hw.
      - intros Hw. exists rv. auto. }
    rewrite El. reflexivity.
  - intros [rv [Hk [Hne ->]]].
    destruct (cvals ls Sr d) as [|v vs] eqn:Ecv; [contradiction |].
    exists [rv], (canon (v :: vs)). split.
    + exists v. apply (coll_group rc hc Ir ka npc Sr ns ls T d [rv] v Hc Ha Har). exists rv.
      split; [reflexivity |]. split; [exact Hk |]. rewrite Ecv. left. reflexivity.
    + split; [apply canon_sorted |]. split; [| reflexivity].
      intros w. rewrite canon_in, (coll_group rc hc Ir ka npc Sr ns ls T d [rv] w Hc Ha Har), <- Ecv. split.
      * intros Hw. exists rv. auto.
      * intros [rv' [_ [_ Hw]]]. exact Hw.
Qed.

(** ** The window *)

Fixpoint snds (k : nat) (e : expr) : expr := match k with O => e | S k' => ESnd (snds k' e) end.

Lemma count_snds_ok : forall e k b, count_snds e = (k, b) -> e = snds k b.
Proof.
  induction e; intros k b H; cbn in H; try (injection H as <- <-; reflexivity).
  destruct (count_snds e) as [k' b'] eqn:E. injection H as <- <-. cbn. f_equal. apply IHe. reflexivity.
Qed.

Lemma eval_snds : forall j ws s el k, j < length ws -> lookup s el = Some (VPair k (nest ws)) ->
  eval s (snds (S j) (EVar el)) = Some (nest (skipn j ws)).
Proof.
  induction j as [|j IH]; intros ws s el k L H.
  - cbn. rewrite H. reflexivity.
  - change (eval s (ESnd (snds (S j) (EVar el))) = Some (nest (skipn (S j) ws))).
    change (eval s (ESnd (snds (S j) (EVar el)))) with
      (match eval s (snds (S j) (EVar el)) with Some (VPair _ vb) => Some vb | _ => None end).
    rewrite (IH ws s el k ltac:(lia) H).
    destruct (skipn j ws) as [|w [|w' r]] eqn:E.
    + exfalso. apply (f_equal (@length value)) in E. rewrite length_skipn in E. cbn in E. lia.
    + exfalso. apply (f_equal (@length value)) in E. rewrite length_skipn in E. cbn in E. lia.
    + cbn [nest]. replace (skipn (S j) ws) with (w' :: r); [reflexivity |].
      rewrite <- (skipn_skipn 1 j), E. reflexivity.
Qed.

(** A bind's value: the position, or a leaf of the element. *)
Definition bval (k : nat) (ws : list value) (b : option nat) : value :=
  match b with None => VInt (Z.of_nat k) | Some i => nth i ws VUnit end.

Lemma nth_nest : forall i ws, S i < length ws -> exists r, nest (skipn i ws) = VPair (nth i ws VUnit) r.
Proof.
  induction i as [|i IH]; intros [|w ws] L; cbn in L; try lia.
  - destruct ws as [|w' ws]; [cbn in L; lia |]. exists (nest (w' :: ws)). reflexivity.
  - cbn [skipn nth]. apply IH. lia.
Qed.

Lemma skipn_last : forall ws n, length ws = S n -> skipn n ws = [nth n ws VUnit].
Proof.
  induction ws as [|w ws IH]; intros [|n] L; cbn in L |- *; try lia.
  - destruct ws; [reflexivity | cbn in L; lia].
  - apply IH. lia.
Qed.

Lemma bind_eval : forall n el e b s k ws, bind_of n el e = Some b -> length ws = n ->
  lookup s el = Some (VPair (VInt (Z.of_nat k)) (nest ws)) ->
  eval s e = Some (bval k ws b) /\ (forall i, b = Some i -> i < n).
Proof.
  intros n el e b s k ws H L Hel. unfold bind_of in H. destruct e; try discriminate.
  - destruct (count_snds e) as [m e'] eqn:Ec. pose proof (count_snds_ok e m e' Ec) as ->.
    destruct e'; try discriminate. destruct (String.eqb x el) eqn:Ex; [| discriminate].
    apply String.eqb_eq in Ex. subst x. destruct m as [|i].
    + injection H as <-. split; [| discriminate]. cbn. rewrite Hel. reflexivity.
    + destruct (Nat.ltb (S i) n) eqn:Lt; [| discriminate]. apply PeanoNat.Nat.ltb_lt in Lt.
      injection H as <-. split; [| intros i' E; injection E as <-; lia].
      change (eval s (EFst (snds (S i) (EVar el)))) with
        (match eval s (snds (S i) (EVar el)) with Some (VPair va _) => Some va | _ => None end).
      rewrite (eval_snds i ws s el _ ltac:(lia) Hel). destruct (nth_nest i ws ltac:(lia)) as [r ->]. reflexivity.
  - destruct (count_snds (ESnd e)) as [m e'] eqn:Ec. pose proof (count_snds_ok _ m e' Ec) as Ee.
    destruct e'; try discriminate.
    destruct (String.eqb x el && Nat.eqb m n && Nat.ltb 0 n) eqn:Eb; [| discriminate].
    apply andb_true_iff in Eb as [Eb Ln]. apply andb_true_iff in Eb as [Ex Em].
    apply String.eqb_eq in Ex. apply PeanoNat.Nat.eqb_eq in Em. apply PeanoNat.Nat.ltb_lt in Ln. subst x m.
    injection H as <-. split; [| intros i E; injection E as <-; lia]. rewrite Ee.
    destruct n as [|n']; [lia |].
    rewrite (eval_snds n' ws s el _ ltac:(lia) Hel).
    rewrite (skipn_last ws n' L). cbn [bval nest]. replace (S n' - 1) with n' by lia. reflexivity.
Qed.

Lemma binds_of_spec : forall n el ls bs gs, binds_of n el ls = Some (bs, gs) ->
  exists es, ls = map (fun xe => LBind (fst xe) (snd xe)) (combine (map fst bs) es) ++ gs /\
    Forall2 (fun e b => bind_of n el e = Some b) es (map snd bs).
Proof.
  intros n el ls. induction ls as [|l ls IH]; intros bs gs H; cbn in H.
  - injection H as <- <-. exists []. split; [reflexivity | constructor].
  - destruct l as [| | x e | |]; try (injection H as <- <-; exists []; split; [reflexivity | constructor]).
    destruct (bind_of n el e) as [b|] eqn:Eb; cbn [obind] in H; [| discriminate].
    destruct (binds_of n el ls) as [[bs' gs']|] eqn:Er; cbn [obind] in H; [| discriminate].
    injection H as <- <-. cbn [fst snd]. destruct (IH bs' gs' eq_refl) as [es [-> F]].
    exists (e :: es). split; [reflexivity |]. constructor; [exact Eb | exact F].
Qed.

Lemma distinct_nodup : forall xs, distinct xs = true -> NoDup xs.
Proof.
  induction xs as [|x xs IH]; intros H; [constructor |]. cbn in H. apply andb_true_iff in H as [Hn H].
  constructor; [| apply IH, H]. intros Hx. apply negb_true_iff in Hn. apply (proj2 (not_true_iff_false _) Hn).
  apply existsb_exists. exists x. split; [exact Hx | apply String.eqb_refl].
Qed.

Lemma in_enum_from : forall L z v, In v (TopK.enum_from z L) <->
  exists k x, nth_error L k = Some x /\ v = VPair (VInt (z + Z.of_nat k)) x.
Proof.
  induction L as [|y L IH]; intros z v; cbn [TopK.enum_from In].
  - split; [tauto | intros [k [x [H _]]]; destruct k; discriminate].
  - rewrite IH. split.
    + intros [<- | [k [x [Hk ->]]]].
      * exists 0, y. split; [reflexivity |]. f_equal. f_equal. lia.
      * exists (S k), x. split; [exact Hk |]. f_equal. f_equal. lia.
    + intros [[|k] [x [Hk ->]]].
      * left. injection Hk as <-. f_equal. f_equal. lia.
      * right. exists k, x. split; [exact Hk |]. f_equal. f_equal. lia.
Qed.

(** A head argument's value. *)
Definition hval (ivs : list value) (k : nat) (ws : list value) (h : hsrc) : value :=
  match h with HIn j => nth j ivs VUnit | HRank => VInt (Z.of_nat k) | HLeaf i => nth i ws VUnit end.

(** The window rule's shape. *)
Lemma win_shape : forall hc Ir ka n r hw np lo hi hs,
  win_parts hc Ir ka n r = Some (hw, np, lo, hi, hs) ->
  exists wsn rv' xl el en bs es loe hie kv,
    ragg r = None /\ head r = hw /\ hw <> Ir /\ hw <> hc /\
    body r = LPos Ir (map PVar wsn) :: LPos hc [PVar rv'; PVar xl] :: LIn el en ::
             map (fun xe => LBind (fst xe) (snd xe)) (combine (map fst bs) es) ++
             [LGuard (EBin OLe loe (EVar kv)); LGuard (EBin OLt (EVar kv) hie)] /\
    Forall2 (fun e b => bind_of n el e = Some b) es (map snd bs) /\
    np = length wsn /\ lo = texp wsn loe /\ hi = texp wsn hie /\
    all_some (map (head_src wsn bs) (head_args r)) = Some hs /\
    NoDup (wsn ++ [xl; el] ++ map fst bs) /\ lookup bs kv = Some None /\
    nth_error wsn ka = Some rv' /\ texp [xl] en = TopK.enum_tree.
Proof.
  intros hc Ir ka n r hw np lo hi hs H. unfold win_parts in H.
  destruct (ragg r) eqn:Ea; [discriminate |].
  destruct (body r) as [|[Ir' psW| | | |] [|[hc' [|[rv'| |] [|[xl| |] [|]]]| | | |] [|[| | | | el en] rest]]] eqn:Eb;
    try discriminate.
  destruct (negb (String.eqb Ir' Ir && String.eqb hc' hc)) eqn:Ei; [discriminate |].
  apply negb_false_iff, andb_true_iff in Ei as [Ei Eh]. apply String.eqb_eq in Ei, Eh. subst Ir' hc'.
  destruct (pvars psW) as [wsn|] eqn:Ew; cbn [obind] in H; [| discriminate].
  destruct (binds_of n el rest) as [[bs gs]|] eqn:Ebs; cbn [obind] in H; [| discriminate].
  destruct gs as [|g1 gs]; [discriminate |].
  destruct g1 as [| | | e1 |]; try discriminate.
  destruct e1 as [| | | o1 loe kve | | | | | | | | | | |]; try discriminate.
  destruct o1; try discriminate.
  destruct kve as [kv| | | | | | | | | | | | | |]; try discriminate.
  destruct gs as [|g2 gs]; [discriminate |].
  destruct g2 as [| | | e2 |]; try discriminate.
  destruct e2 as [| | | o2 kve' hie | | | | | | | | | | |]; try discriminate.
  destruct o2; try discriminate.
  destruct kve' as [kv'| | | | | | | | | | | | | |]; try discriminate.
  destruct gs; [| discriminate].
  destruct (all_some (map (head_src wsn bs) (head_args r))) as [hs'|] eqn:Ehs; cbn [obind] in H; [| discriminate].
  match type of H with (if ?c then _ else _) = _ => destruct c eqn:Ec; [| discriminate] end.
  injection H as <- <- <- <- <-.
  apply andb_true_iff in Ec as [Ec Hh2]. apply andb_true_iff in Ec as [Ec Hh1].
  apply andb_true_iff in Ec as [Ec Hen]. apply andb_true_iff in Ec as [Ec _].
  apply andb_true_iff in Ec as [Ec _]. apply andb_true_iff in Ec as [Ec Hka].
  apply andb_true_iff in Ec as [Ec Hkb]. apply andb_true_iff in Ec as [Hd Hkk].
  destruct (binds_of_spec n el rest bs [LGuard (EBin OLe loe (EVar kv)); LGuard (EBin OLt (EVar kv') hie)] Ebs) as [es [Er F]].
  apply String.eqb_eq in Hkk. subst kv'.
  exists wsn, rv', xl, el, en, bs, es, loe, hie, kv.
  split; [reflexivity |]. split; [reflexivity |].
  split; [intros E; rewrite E, String.eqb_refl in Hh1; discriminate |].
  split; [intros E; rewrite E, String.eqb_refl in Hh2; discriminate |].
  split; [rewrite (pvars_map _ _ Ew), Er; reflexivity |].
  split; [exact F |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Ehs |].
  split; [apply distinct_nodup; exact Hd |].
  split; [destruct (lookup bs kv) as [[]|]; [discriminate | reflexivity | discriminate] |].
  split; [destruct (nth_error wsn ka) as [y|]; [apply String.eqb_eq in Hka; subst y; reflexivity | discriminate] |].
  exact (TopK.ctree_eqb_eq _ _ Hen).
Qed.

Lemma binds_holds : forall n el P s k ws bs es, Forall2 (fun e b => bind_of n el e = Some b) es (map snd bs) ->
  length ws = n -> lookup s el = Some (VPair (VInt (Z.of_nat k)) (nest ws)) ->
  (Forall (holds P s) (map (fun xe => LBind (fst xe) (snd xe)) (combine (map fst bs) es)) <->
   forall x b, In (x, b) bs -> lookup s x = Some (bval k ws b)).
Proof.
  intros n el P s k ws bs. induction bs as [|[x b] bs IH]; intros es F L Hel; cbn [map] in F |- *.
  - inversion F. cbn. split; [intros _ x b [] | constructor].
  - destruct es as [|e es']; [inversion F |]. inversion F as [| ? ? ? ? Hb F']. cbn [combine map fst snd].
    destruct (bind_eval n el e b s k ws Hb L Hel) as [Ev _].
    rewrite Forall_cons_iff, (IH es' F' L Hel). cbn [holds]. split.
    + intros [[w [Ew Hl]] Hr] x' b' [E | Hi].
      * injection E as <- <-. rewrite Ev in Ew. injection Ew as <-. exact Hl.
      * exact (Hr x' b' Hi).
    + intros Hall. split.
      * exists (bval k ws b). split; [exact Ev | apply Hall; left; reflexivity].
      * intros x' b' Hi. apply Hall. right. exact Hi.
Qed.

Lemma nodup_distinct : forall xs, NoDup xs -> distinct xs = true.
Proof.
  induction xs as [|x xs IH]; intros H; [reflexivity |]. inversion H as [| ? ? Hn Hd]; subst. cbn.
  rewrite (IH Hd), andb_true_r. apply negb_true_iff. apply not_true_iff_false. intros E.
  apply existsb_exists in E as [y [Hy E]]. apply String.eqb_eq in E. subst. contradiction.
Qed.

Lemma NoDup_app_disj : forall {A} (l1 l2 : list A), NoDup (l1 ++ l2) -> forall x, In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 H x H1 H2; [destruct H1 |]. inversion H as [| ? ? Hn Hd]; subst.
  destruct H1 as [<- | H1]; [apply Hn, in_or_app; right; exact H2 | exact (IH l2 Hd x H1 H2)].
Qed.

Lemma lookup_some_in' : forall {A} (l : list (string * A)) x v, lookup l x = Some v -> In (x, v) l.
Proof.
  induction l as [|[y w] l IH]; intros x v H; cbn in H; [discriminate |].
  destruct (String.eqb x y) eqn:E; [injection H as <-; apply String.eqb_eq in E; subst; left; reflexivity |].
  right. apply IH, H.
Qed.

Lemma lookup_in_nodup : forall {A} (l : list (string * A)) x v, NoDup (map fst l) -> In (x, v) l -> lookup l x = Some v.
Proof.
  induction l as [|[y w] l IH]; intros x v Nd H; [destruct H |]. cbn in Nd |- *. inversion Nd as [| ? ? Ny Nd']; subst.
  destruct H as [E | H].
  - injection E as <- <-. rewrite String.eqb_refl. reflexivity.
  - destruct (String.eqb x y) eqn:E.
    + apply String.eqb_eq in E. subst y. exfalso. apply Ny. apply in_map_iff. exists (x, v). auto.
    + apply IH; assumption.
Qed.

Lemma lookup_mapsnd : forall {A B} (g : A -> B) (l : list (string * A)) x,
  lookup (map (fun xb => (fst xb, g (snd xb))) l) x = option_map g (lookup l x).
Proof.
  intros A B g l x. induction l as [|[y w] l IH]; [reflexivity |]. cbn. destruct (String.eqb x y); [reflexivity | exact IH].
Qed.

Lemma lookup_none_notin : forall {A} (l : list (string * A)) x, ~ In x (map fst l) -> lookup l x = None.
Proof.
  induction l as [|[y w] l IH]; intros x H; [reflexivity |]. cbn in H |- *.
  destruct (String.eqb x y) eqn:E; [apply String.eqb_eq in E; subst; exfalso; apply H; left; reflexivity |].
  apply IH. intros Hx. apply H. right. exact Hx.
Qed.

(** The head arguments' values. *)
Lemma head_eval : forall wsn bs s ivs k ws es hs, all_some (map (head_src wsn bs) es) = Some hs ->
  length ivs = length wsn -> slots_of s wsn ivs ->
  (forall x b, lookup bs x = Some b -> slot_of wsn x = None -> lookup s x = Some (bval k ws b)) ->
  eval_exprs s es = Some (map (hval ivs k ws) hs).
Proof.
  intros wsn bs s ivs k ws es. induction es as [|e es IH]; intros hs H L Sl Hb; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (head_src wsn bs e) as [h|] eqn:Eh; [| discriminate].
    destruct (all_some (map (head_src wsn bs) es)) as [hs'|] eqn:Er; [| discriminate]. injection H as <-.
    cbn [eval_exprs map]. rewrite (IH hs' eq_refl L Sl Hb).
    unfold head_src in Eh. destruct e as [x| | | | | | | | | | | | | |]; try discriminate.
    destruct (slot_of wsn x) as [j|] eqn:Ej.
    + injection Eh as <-. cbn [eval hval]. rewrite (Sl x j Ej).
      rewrite (nth_error_nth' ivs VUnit) by (rewrite L; exact (slot_of_lt _ _ _ Ej)). reflexivity.
    + destruct (lookup bs x) as [[i|]|] eqn:Eb; try discriminate; injection Eh as <-; cbn [eval hval];
        rewrite (Hb x _ Eb Ej); reflexivity.
Qed.

(** The window's facts: for each request row, the positions of the
    collected list between the row's bounds. Stated for a database whose
    collect facts all hold the list [L] (of leaf lists of length [n]) and
    give every request row its key's fact when [L] is not empty, with both
    bounds integers on every request row (the generated code checks it). *)
Theorem win_cons : forall hc Ir ka n r hw np lo hi hs d L f,
  win_parts hc Ir ka n r = Some (hw, np, lo, hi, hs) ->
  (forall a b, In (hc, [a; b]) d -> b = list_to_value L) ->
  (forall ivs, In (Ir, ivs) d -> length ivs = np -> L <> [] -> forall a, nth_error ivs ka = Some a -> In (hc, [a; list_to_value L]) d) ->
  (forall x, In x L -> exists ws, length ws = n /\ x = nest ws) ->
  (forall ivs, In (Ir, ivs) d -> length ivs = np ->
     exists lv hv, teval ivs lo = Some (VInt lv) /\ teval ivs hi = Some (VInt hv)) ->
  consequence (in_db d) r f <->
  exists ivs k ws lv hv, In (Ir, ivs) d /\ length ivs = np /\ teval ivs lo = Some (VInt lv) /\ teval ivs hi = Some (VInt hv) /\
    nth_error L k = Some (nest ws) /\ length ws = n /\ (lv <= Z.of_nat k < hv)%Z /\ f = (hw, map (hval ivs k ws) hs).
Proof.
  intros hc Ir ka n r hw np lo hi hs d L f Hw H1 H2 H3 H4.
  destruct (win_shape hc Ir ka n r hw np lo hi hs Hw)
    as [wsn [rv' [xl [el [en [bs [es [loe [hie [kv [Ea [Eh [Nhi [Nhc [Eb [F [Enp [Elo [Ehi [Ehs [Nd [Hkv [Hka Een]]]]]]]]]]]]]]]]]]]]]]].
  subst np lo hi. unfold consequence, plain_consequence. rewrite Ea, Eb, Eh.
  assert (Hen : forall s, lookup s xl = Some (list_to_value L) -> eval s en = Some (list_to_value (TopK.enum_from 0 L))).
  { intros s Hs. apply (texp_sound en [xl] [list_to_value L] s).
    - intros x i Hx. cbn in Hx. destruct (String.eqb x xl) eqn:E; [| discriminate]. injection Hx as <-.
      apply String.eqb_eq in E. subst. exact Hs.
    - rewrite Een. apply TopK.enum_tree_eval. }
  pose proof (NoDup_app_remove_l _ _ Nd) as Nd2. pose proof (NoDup_app_remove_r _ _ Nd) as Ndw.
  assert (Ndb : NoDup (map fst bs)) by (cbn in Nd2; inversion Nd2 as [| ? ? _ Nd3]; inversion Nd3 as [| ? ? _ Nd4]; exact Nd4).
  split.
  - intros [s [vs [Hall [Hvs ->]]]].
    rewrite Forall_cons_iff in Hall. destruct Hall as [[ivs [Hi Hm]] Hall].
    rewrite Forall_cons_iff in Hall. destruct Hall as [[vh [Hh Hmh]] Hall].
    rewrite Forall_cons_iff in Hall. destruct Hall as [[l [v [El [Hv Hl]]]] Hall].
    rewrite Forall_app in Hall. destruct Hall as [Hbinds Hg].
    apply forall2_vars in Hm as [Li Vi].
    inversion Hmh as [| ? a ? vh' Ha Hmh']; subst. inversion Hmh' as [| ? b ? vh'' Hb Hmh'']; subst.
    inversion Hmh''; subst. cbn in Ha, Hb.
    pose proof (H1 a b Hh) as ->.
    rewrite (Hen s Hb) in El. injection El as <-. rewrite elems_list in Hv.
    apply in_enum_from in Hv as [k [x [Hk ->]]].
    destruct (H3 x (nth_error_In _ _ Hk)) as [ws [Lws ->]]. rewrite Z.add_0_l in Hl.
    pose proof (proj1 (binds_holds n el _ s k ws bs es F Lws Hl) Hbinds) as Hbs0.
    destruct (H4 ivs Hi Li) as [lv [hv [Hlo Hhi]]].
    assert (Sl : slots_of s wsn ivs) by (intros x i Hx; exact (Vi i x (slot_of_nth _ _ _ Hx))).
    pose proof (texp_sound _ _ _ _ _ Sl Hlo) as Elo. pose proof (texp_sound _ _ _ _ _ Sl Hhi) as Ehi.
    assert (Hk' : lookup s kv = Some (VInt (Z.of_nat k))) by exact (Hbs0 kv None (lookup_some_in' _ _ _ Hkv)).
    rewrite Forall_cons_iff, Forall_cons_iff in Hg. destruct Hg as [G1 [G2 _]]. cbn [holds eval] in G1, G2.
    rewrite Elo, Hk' in G1. rewrite Ehi, Hk' in G2. cbn in G1, G2.
    injection G1 as G1. injection G2 as G2. apply Z.leb_le in G1. apply Z.ltb_lt in G2.
    exists ivs, k, ws, lv, hv. split; [exact Hi |]. split; [exact Li |]. split; [exact Hlo |]. split; [exact Hhi |].
    split; [exact Hk |]. split; [exact Lws |]. split; [lia |].
    rewrite (head_eval wsn bs s ivs k ws (head_args r) hs Ehs Li Sl) in Hvs; [injection Hvs as <-; reflexivity |].
    intros x b Hx _. exact (Hbs0 x b (lookup_some_in' _ _ _ Hx)).
  - intros [ivs [k [ws [lv [hv [Hi [Li [Hlo [Hhi [Hk [Lws [Hb ->]]]]]]]]]]]].
    assert (Hne : L <> []) by (intros E; rewrite E in Hk; destruct k; discriminate).
    destruct (nth_error ivs ka) as [a|] eqn:Ea'; [| apply nth_error_None in Ea'; apply nth_error_Some_length' in Hka; lia].
    pose proof (H2 ivs Hi Li Hne a Ea') as Hh.
    set (s := map (fun xb => (fst xb, bval k ws (snd xb))) bs ++
              (el, VPair (VInt (Z.of_nat k)) (nest ws)) :: (xl, list_to_value L) :: combine wsn ivs).
    assert (Hsb : forall x, In x (map fst bs) -> lookup s x = option_map (bval k ws) (lookup bs x)).
    { intros x Hx. unfold s. rewrite lookup_app, lookup_mapsnd.
      destruct (lookup bs x) as [b|] eqn:E; [reflexivity |].
      exfalso. apply in_map_iff in Hx as [[x' b] [<- Hx]]. cbn in E. rewrite (lookup_in_nodup bs x' b Ndb Hx) in E. discriminate. }
    assert (Hso : forall x, ~ In x (map fst bs) -> lookup s x = lookup ((el, VPair (VInt (Z.of_nat k)) (nest ws)) :: (xl, list_to_value L) :: combine wsn ivs) x).
    { intros x Hx. unfold s. rewrite lookup_app, lookup_mapsnd, (lookup_none_notin bs x Hx). reflexivity. }
    assert (Nel : ~ In el (map fst bs)) by (cbn in Nd2; inversion Nd2 as [| ? ? N1 Nd3]; inversion Nd3 as [| ? ? N2 _]; exact N2).
    assert (Nxl : ~ In xl (map fst bs)) by (cbn in Nd2; inversion Nd2 as [| ? ? N1 _]; intros X; apply N1; right; exact X).
    assert (Nxe : xl <> el) by (cbn in Nd2; inversion Nd2 as [| ? ? N1 _]; intros X; apply N1; left; symmetry; exact X).
    assert (Hel : lookup s el = Some (VPair (VInt (Z.of_nat k)) (nest ws))) by (rewrite (Hso el Nel); cbn; rewrite String.eqb_refl; reflexivity).
    assert (Hxl : lookup s xl = Some (list_to_value L)).
    { rewrite (Hso xl Nxl). cbn. destruct (String.eqb xl el) eqn:E; [apply String.eqb_eq in E; contradiction |].
      rewrite String.eqb_refl. reflexivity. }
    assert (Vi : vars_of s wsn ivs).
    { intros i x Hx. assert (Hxw : In x wsn) by exact (nth_error_In _ _ Hx).
      assert (Nx : ~ In x (map fst bs)) by (intros X; apply (NoDup_app_disj _ _ Nd x Hxw); right; right; exact X).
      rewrite (Hso x Nx). cbn.
      destruct (String.eqb x el) eqn:E1; [apply String.eqb_eq in E1; subst; exfalso; apply (NoDup_app_disj _ _ Nd el Hxw); right; left; reflexivity |].
      destruct (String.eqb x xl) eqn:E2; [apply String.eqb_eq in E2; subst; exfalso; apply (NoDup_app_disj _ _ Nd xl Hxw); left; reflexivity |].
      apply (vars_combine wsn ivs (nodup_distinct wsn Ndw) Li i x Hx). }
    assert (Sl : slots_of s wsn ivs) by (intros x i Hx; exact (Vi i x (slot_of_nth _ _ _ Hx))).
    assert (Hbs : forall x b, In (x, b) bs -> lookup s x = Some (bval k ws b)).
    { intros x b Hx. rewrite Hsb by (apply in_map_iff; exists (x, b); auto). rewrite (lookup_in_nodup bs x b Ndb Hx). reflexivity. }
    exists s, (map (hval ivs k ws) hs). split; [| split; [| reflexivity]].
    + constructor; [| constructor; [| constructor]].
      * exists ivs. split; [exact Hi |]. apply forall2_vars. split; [exact Li | exact Vi].
      * exists [a; list_to_value L]. split; [exact Hh |]. constructor; [| constructor; [| constructor]]; cbn.
        -- rewrite (Vi ka rv' Hka). exact Ea'.
        -- exact Hxl.
      * exists (list_to_value (TopK.enum_from 0 L)), (VPair (VInt (Z.of_nat k)) (nest ws)).
        split; [exact (Hen s Hxl) |]. split; [| exact Hel]. rewrite elems_list. apply in_enum_from.
        exists k, (nest ws). split; [exact Hk | reflexivity].
      * apply Forall_app. split; [apply (proj2 (binds_holds n el _ s k ws bs es F Lws Hel)); exact Hbs |].
        assert (Hk' : lookup s kv = Some (VInt (Z.of_nat k))) by exact (Hbs kv None (lookup_some_in' _ _ _ Hkv)).
        constructor; [| constructor; [| constructor]]; cbn [holds eval].
        -- rewrite (texp_sound _ _ _ _ _ Sl Hlo), Hk'. cbn. f_equal. f_equal. apply Z.leb_le. lia.
        -- rewrite (texp_sound _ _ _ _ _ Sl Hhi), Hk'. cbn. f_equal. f_equal. apply Z.ltb_lt. lia.
    + apply (head_eval wsn bs s ivs k ws (head_args r) hs Ehs Li Sl).
      intros x b Hx _. exact (Hbs x b (lookup_some_in' _ _ _ Hx)).
Qed.
