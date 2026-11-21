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
