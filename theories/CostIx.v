(** * CostIx: what the interpreted indexed join costs

    The next step of an incremental tick evaluates rule bodies with
    [Rules.eval_body_ix] (through [flat_out] and [keep_holds]), over named
    environments: a variable is looked up by name, a pattern decides at run
    time whether it binds or compares. [icost] is the cost of an expression
    evaluated this way ([ecost] with lookups), within a constant of [ecost]
    ([icost_le]); [ebix_c] the cost of the join, bounded by [ibound]
    ([ebix_c_le]), the same product over the atoms as [CostPlan.lbound]. *)

From Stdlib Require Import String List Arith Lia Bool Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Cost Bound Incr Plan
  CostBase CostMap CostRmap CostExpr CostPlan.
Import ListNotations.
Set Default Timeout 120.

(** ** Names *)

Fixpoint lookup_c {A} (E : list (string * A)) (x : string) : nat :=
  match E with
  | [] => 1
  | (y, _) :: E' => 1 + scmp_c x y + if String.eqb x y then 0 else lookup_c E' x
  end.

Lemma lookup_c_le : forall A (E : list (string * A)) x, lookup_c E x <= 1 + length E * (2 + String.length x).
Proof.
  intros A E x. induction E as [|[y a] E IH]; cbn [lookup_c length]; [lia |].
  unfold scmp_c. destruct (String.eqb x y); nia.
Qed.

Fixpoint emaxn (e : expr) : nat :=
  match e with
  | EVar x => String.length x
  | EConst _ _ | ENil _ => 0
  | EUn _ a | EFst a | ESnd a | EInl _ a | EInr _ a => emaxn a
  | EBin _ a d | EPair a d | ECons a d => Nat.max (emaxn a) (emaxn d)
  | ECase a x l y r => Nat.max (emaxn a) (Nat.max (emaxn l) (emaxn r))
  | EIf c a d => Nat.max (emaxn c) (Nat.max (emaxn a) (emaxn d))
  | ELet _ a d => Nat.max (emaxn a) (emaxn d)
  | EFold l i _ _ b => Nat.max (emaxn l) (Nat.max (emaxn i) (emaxn b))
  end.

(** ** Expressions, interpreted *)

Fixpoint icost (E : env) (e : expr) {struct e} : nat :=
  1 + match e with
      | EVar x => lookup_c E x
      | EConst _ _ | ENil _ => 0
      | EUn o a => icost E a + match eval E a with Some va => uc o va | None => 0 end
      | EBin o a d =>
          icost E a + match eval E a with
                      | Some va => icost E d + match eval E d with Some vd => bc o va vd | None => 0 end
                      | None => 0
                      end
      | EPair a d => icost E a + match eval E a with Some _ => icost E d | None => 0 end
      | ECons a d => icost E a + match eval E a with Some _ => icost E d | None => 0 end
      | EFst a | ESnd a | EInl _ a | EInr _ a => icost E a
      | ECase a x l y r =>
          icost E a + match eval E a with
                      | Some (VInl w) => icost ((x, w) :: E) l
                      | Some (VInr w) => icost ((y, w) :: E) r
                      | _ => 0
                      end
      | EIf c a d =>
          icost E c + match eval E c with
                      | Some (VBool true) => icost E a
                      | Some (VBool false) => icost E d
                      | _ => 0
                      end
      | ELet x a d => icost E a + match eval E a with Some va => icost ((x, va) :: E) d | None => 0 end
      | EFold l i x acc body =>
          icost E l +
          match eval E l with
          | Some vl =>
              icost E i +
              match eval E i with
              | Some vi =>
                  (fix fc (v : value) : nat :=
                     1 + match v with
                         | VCons h t =>
                             fc t + match fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi t with
                                    | Some va => icost ((x, h) :: (acc, va) :: E) body
                                    | None => 0
                                    end
                         | _ => 0
                         end) vl
              | None => 0
              end
          | None => 0
          end
      end.

Lemma qle : forall a b N Q, a <= b -> 2 + b * (2 + N) <= Q -> 2 + a * (2 + N) <= Q.
Proof. intros. nia. Qed.

Theorem icost_le : forall e E N Q, emaxn e <= N -> 2 + (length E + bdepth e) * (2 + N) <= Q ->
  icost E e <= Q * ecost E e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa d IHd | a IHa d IHd | a IHa | a IHa
                 | tr a IHa | tl a IHa | a IHa x l IHl y r IHr | c IHc a IHa d IHd
                 | x a IHa d IHd | t | h IHh tl IHtl | l IHl i IHi x acc body IHbody];
    intros E N Q HN HQ; cbn [icost ecost emaxn bdepth] in *.
  - pose proof (lookup_c_le _ E x). nia.
  - nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). destruct (eval E a); nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). pose proof (IHd E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E a); [destruct (eval E d) |]; nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). pose proof (IHd E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E a); nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E a) as [[| | | | | w | w | |]|]; try nia.
    + pose proof (IHl ((x, w) :: E) N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
    + pose proof (IHr ((y, w) :: E) N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHc E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E c) as [[| [|] | | | | | | |]|]; try nia.
    + pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
    + pose proof (IHd E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - pose proof (IHa E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E a) as [va|]; [| nia].
    pose proof (IHd ((x, va) :: E) N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). nia.
  - nia.
  - pose proof (IHh E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). pose proof (IHtl E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E h); nia.
  - pose proof (IHl E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)). pose proof (IHi E N Q ltac:(lia) ltac:(eapply qle; [| exact HQ]; cbn [length]; lia)).
    destruct (eval E l) as [vl|]; [| nia]. destruct (eval E i) as [vi|]; [| nia].
    assert (Hb : forall h va, icost ((x, h) :: (acc, va) :: E) body <= Q * ecost ((x, h) :: (acc, va) :: E) body)
      by (intros h va; apply (IHbody _ N Q); [lia | eapply qle; [| exact HQ]; cbn [length]; lia]).
    assert (Hf : forall v,
      (fix fc (v : value) : nat :=
         1 + match v with
             | VCons h t => fc t + match fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi t with
                                   | Some va => icost ((x, h) :: (acc, va) :: E) body
                                   | None => 0
                                   end
             | _ => 0
             end) v <=
      Q * (fix fc (v : value) : nat :=
         1 + match v with
             | VCons h t => fc t + match fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi t with
                                   | Some va => ecost ((x, h) :: (acc, va) :: E) body
                                   | None => 0
                                   end
             | _ => 0
             end) v).
    { induction v as [| | | | | | | | h _ t IHt]; try nia.
      destruct (fold_o (fun h va => eval ((x, h) :: (acc, va) :: E) body) vi t) as [va|]; [pose proof (Hb h va) |]; nia. }
    pose proof (Hf vl). nia.
Qed.

(** ** Matching patterns, interpreted *)

Fixpoint mp_c (E : env) (ps : list pat) (vs : list value) : nat :=
  match ps, vs with
  | p :: ps', v :: vs' =>
      1 + match p with
          | PWild => mp_c E ps' vs'
          | PConst c => vcmp_c c v + if value_eqb c v then mp_c E ps' vs' else 0
          | PVar x =>
              lookup_c E x +
              match lookup E x with
              | Some v' => vcmp_c v' v + if value_eqb v' v then mp_c E ps' vs' else 0
              | None => mp_c ((x, v) :: E) ps' vs'
              end
          end
  | _, _ => 1
  end.

Fixpoint pmaxn (ps : list pat) : nat :=
  match ps with [] => 0 | PVar x :: ps' => Nat.max (String.length x) (pmaxn ps') | _ :: ps' => pmaxn ps' end.

Lemma mp_c_le : forall ps vs E N Z, pmaxn ps <= N -> (forall v, In v vs -> vsize v <= Z) ->
  mp_c E ps vs <= (length vs + 1) * (2 + (length E + length vs) * (2 + N) + Z).
Proof.
  induction ps as [|p ps IH]; intros vs E N Z HN HZ; [destruct vs; cbn; lia |].
  destruct vs as [|v vs]; [cbn; lia |]. cbn [mp_c length pmaxn] in *.
  pose proof (HZ v (or_introl eq_refl)) as Hv. assert (HZ' : forall w, In w vs -> vsize w <= Z) by (intros; apply HZ; right; auto).
  destruct p as [x | | c].
  - assert (Hx : String.length x <= N) by lia. pose proof (lookup_c_le _ E x).
    destruct (lookup E x) as [v'|].
    + pose proof (IH vs E N Z ltac:(lia) HZ'). unfold vcmp_c. destruct (value_eqb v' v); nia.
    + pose proof (IH vs ((x, v) :: E) N Z ltac:(lia) HZ'). cbn [length] in *. nia.
  - pose proof (IH vs E N Z HN HZ'). nia.
  - pose proof (IH vs E N Z HN HZ'). unfold vcmp_c. destruct (value_eqb c v); nia.
Qed.

(** ** Candidates *)

Definition mem_c (r : rel) (l : list rel) : nat := 1 + list_sum (map (fun y => 1 + scmp_c r y) l).

Definition bv_c (E : env) (p : pat) : nat := match p with PVar x => lookup_c E x | _ => 1 end.

(** [Rules.first2]: the relation's entry, then [first2_e]. *)
Definition first2_c (m : rmap) (r : rel) (v : value) (o : option value) : nat :=
  1 + find_c (VStr r) m + first2_e_c (RMap.find (VStr r) m) r v o.

Definition cands_c (rels srels : list rel) (ix : index) (E : env) (r : rel) (ps : list pat) : nat :=
  1 + mem_c r rels +
  (if mem r rels then match ps with p0 :: rest => bv_c E p0 + match rest with p1 :: _ => bv_c E p1 | [] => 0 end | [] => 0 end else 0) +
  match (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) with
  | Some v => first2_c (ix_map ix) r v (second_val E ps)
  | None => mem_c r srels + if mem r srels then rm_get_c (ix_map ix) (VStr r) else 1
  end.

Lemma mem_c_le : forall r l, mem_c r l <= 1 + length l * (2 + String.length r).
Proof.
  intros r l. unfold mem_c. apply Nat.add_le_mono_l. apply list_sum_mul_le. intros y _. unfold scmp_c. lia.
Qed.

(** ** The join, interpreted *)

Fixpoint ebix_c (rels srels : list rel) (ix : index) (d : db) (ls : list literal) (E : env) : nat :=
  match ls with
  | [] => 1
  | LPos r ps :: ls' =>
      1 + cands_c rels srels ix E r ps +
      list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        mp_c E ps (snd f) +
                        match match_pats E ps (snd f) with
                        | Some E' => ebix_c rels srels ix d ls' E' + length (eval_body_ix rels srels ix d ls' E')
                        | None => 0
                        end
                      else 0) (cands rels srels ix d E r ps))
  | LNeg r ps :: ls' =>
      1 + cands_c rels srels ix E r ps +
      list_sum (map (fun f => 2 + scmp_c (fst f) r + mp_c E ps (snd f)) (cands rels srels ix d E r ps)) +
      if existsb (matches E r ps) (cands rels srels ix d E r ps) then 0 else ebix_c rels srels ix d ls' E
  | LBind x e :: ls' => 1 + icost E e + match eval E e with Some v => ebix_c rels srels ix d ls' ((x, v) :: E) | None => 0 end
  | LGuard e :: ls' => 1 + icost E e + match eval E e with Some (VBool true) => ebix_c rels srels ix d ls' E | _ => 0 end
  | LIn x e :: ls' =>
      1 + icost E e +
      match eval E e with
      | Some l => 1 + length (elems l) + list_sum (map (fun v => 1 + ebix_c rels srels ix d ls' ((x, v) :: E) +
                                                               length (eval_body_ix rels srels ix d ls' ((x, v) :: E))) (elems l))
      | None => 0
      end
  end.

Lemma match_pats_length : forall ps vs E E1, match_pats E ps vs = Some E1 -> length E1 <= length E + length (pat_vars ps).
Proof.
  induction ps as [|p ps IH]; intros vs E E1 H; destruct vs as [|v vs]; cbn [match_pats] in H; try discriminate.
  - injection H as <-. cbn. lia.
  - destruct p as [x | | c]; cbn [pat_vars length].
    + destruct (lookup E x).
      * destruct (value_eqb v0 v); [| discriminate]. pose proof (IH vs E E1 H). lia.
      * pose proof (IH vs ((x, v) :: E) E1 H). cbn [length] in *. lia.
    + apply (IH vs E E1 H).
    + destruct (value_eqb c v); [apply (IH vs E E1 H) | discriminate].
Qed.

Fixpoint lmaxn (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | LPos _ ps :: ls' | LNeg _ ps :: ls' => Nat.max (pmaxn ps) (lmaxn ls')
  | (LBind x e | LIn x e) :: ls' => Nat.max (String.length x) (Nat.max (emaxn e) (lmaxn ls'))
  | LGuard e :: ls' => Nat.max (emaxn e) (lmaxn ls')
  end.

(** A first-key lookup, bounded by the stored keys' size. *)
Lemma rm_first_c_le' : forall KS L m r v n V, keys_in KS m -> rm_wfs m -> vsize (VStr r) <= L ->
  length (rm_get m (VStr r)) <= n -> (forall f, In f (rm_get m (VStr r)) -> vsize (first_key f) <= V) ->
  rm_first_c m (VPair (VStr r) v) <= 2 + MC KS L + 3 * (n + 1) * (V + 4).
Proof.
  intros KS L m r v n V Hk W Hr Hn HV. unfold rm_first_c.
  pose proof (find_mc KS L m (VStr r) Hk Hr). unfold rm_get in Hn, HV.
  destruct (RMap.find (VStr r) m) as [[fs [ki|]]|] eqn:E; cbn [fst] in Hn, HV.
  - pose proof (kix_shape_find_c fs ki (VPair (VStr r) v) (W _ _ _ E)). pose proof (kix_find_c_le' first_key fs (VPair (VStr r) v) V HV). nia.
  - assert (list_sum (map (fun f => 3 + vcmp_c (first_key f) (VPair (VStr r) v)) fs) <= length fs * (V + 3)).
    { apply list_sum_mul_le. intros f Hin. pose proof (HV f Hin). unfold vcmp_c. lia. }
    nia.
  - lia.
Qed.

Section IBound.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L K MCc n NL R : nat.

  Definition ECI (r : rel) : bexp :=
    BAdd (BC (14 + 2 * R * (2 + L) + 2 * K * (2 + NL) + MCc))
      (BMul (BC 4) (BMul (BAdd (ct r) (BC 1)) (BAdd (BC (10 + L)) (BAdd (flat (cols r 0)) (flat (cols r 1)))))).

  Definition ROWI (r : rel) : bexp :=
    BAdd (BC (3 + L)) (BMul (BC (A + 1)) (BAdd (BC (2 + (K + A) * (2 + NL))) (sz r))).

  Definition QI : nat := 2 + K * (2 + NL).

  Fixpoint ibound (G : list (string * shape)) (ls : list literal) : option (bexp * bexp) :=
    match ls with
    | [] => Some (BC 1, BC 1)
    | LPos r ps :: ls' =>
        match ibound (pshapes cols r 0 ps ++ G) ls' with
        | Some (cb, sb) =>
            if keyed kz G r ps then
              (* every pattern bound: at most one fact matches *)
              if fkey kz G r ps then
                (* and the first column a key: at most two candidates *)
                Some (BAdd (BC 1) (BAdd (ECI r) (BAdd (BMul (BC 2) (ROWI r)) (BAdd cb sb))), sb)
              else Some (BAdd (BC 1) (BAdd (ECI r) (BAdd (BMul (ct r) (ROWI r)) (BAdd cb sb))), sb)
            else
              Some (BAdd (BC 1) (BAdd (ECI r) (BMul (ct r) (BAdd (ROWI r) (BAdd cb sb)))), BMul (ct r) sb)
        | None => None
        end
    | LNeg r ps :: ls' =>
        match ibound G ls' with
        | Some (cb, sb) =>
            if fkey kz G r ps then Some (BAdd (BC 1) (BAdd (ECI r) (BAdd (BMul (BC 2) (ROWI r)) cb)), sb)
            else Some (BAdd (BC 1) (BAdd (ECI r) (BAdd (BMul (ct r) (ROWI r)) cb)), sb)
        | None => None
        end
    | LBind x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match ibound ((x, s) :: G) ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC QI) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LGuard e :: ls' =>
        match ebound n G e with
        | Some (_, ce) =>
            match ibound (gref G e) ls' with
            | Some (cb, sb) => Some (BAdd (BC 1) (BAdd (BMul (BC QI) ce) cb), sb)
            | None => None
            end
        | None => None
        end
    | LIn x e :: ls' =>
        match ebound n G e with
        | Some (s, ce) =>
            match ibound ((x, each_shape s) :: G) ls' with
            | Some (cb, sb) =>
                Some (BAdd (BC 2) (BAdd (BMul (BC QI) ce) (BMul (each_count s) (BAdd (BC 2) (BAdd cb sb)))),
                      BMul (each_count s) sb)
            | None => None
            end
        | None => None
        end
    end.

  Variable sg : nat -> nat.

  Lemma cands_sub : forall rels srels m E r ps f, rm_wfs m -> mem r srels = true ->
    In f (cands rels srels (mk_index m []) [] E r ps) -> In f (rm_get m (VStr r)).
  Proof.
    intros rels srels m E r ps f W Hs H. unfold cands in H. rewrite ?first2_E_eq, ?first2M_eq in *. rewrite Hs in H.
    destruct (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) as [v|]; [| exact H].
    cbn [ix_map] in H. rewrite first2M_eq in H. apply (first2_sub_get m r v _ f W) in H. apply H.
  Qed.

  Lemma cands_nodup : forall rels srels m E r ps, rm_wfs m -> mem r srels = true -> NoDup (rm_get m (VStr r)) ->
    NoDup (cands rels srels (mk_index m []) [] E r ps).
  Proof.
    intros rels srels m E r ps W Hs Hn. unfold cands. rewrite ?first2_E_eq, ?first2M_eq in *. rewrite Hs.
    destruct (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) as [v|]; [| exact Hn].
    cbn [ix_map]. rewrite first2M_eq. apply first2_nodup; assumption.
  Qed.

  Lemma cands_length : forall rels srels m E r ps, rm_wfs m -> mem r srels = true ->
    length (cands rels srels (mk_index m []) [] E r ps) <= length (rm_get m (VStr r)).
  Proof.
    intros rels srels m E r ps W Hs. unfold cands. rewrite ?first2_E_eq, ?first2M_eq in *. rewrite Hs.
    destruct (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) as [v|]; [| reflexivity].
    cbn [ix_map]. rewrite first2M_eq. apply first2_length, W.
  Qed.

  Lemma cands_c_le : forall KS rels srels m E r ps, mbd ct sz A L MCc sg KS m -> cfits cols sg m -> In (VStr r) KS ->
    (forall k, In k KS -> vsize k <= L) -> length rels <= R -> length srels <= R -> length E <= K ->
    pmaxn ps <= NL -> mem r srels = true ->
    cands_c rels srels (mk_index m []) E r ps <= beval sg (ECI r).
  Proof.
    intros KS rels srels m E r ps Hm Hcf Kr HKL Hr1 Hr2 HE HN Hs. pose proof Hm as [Hk [W [HMC Hrel]]].
    unfold cands_c, ECI. cbn [beval ix_map]. rewrite Hs.
    pose proof (HKL _ Kr) as Lr. cbn [vsize] in Lr.
    pose proof (mem_c_le r rels). pose proof (mem_c_le r srels).
    assert (length rels * (2 + String.length r) <= R * (2 + L)) by (apply Nat.mul_le_mono; lia).
    assert (length srels * (2 + String.length r) <= R * (2 + L)) by (apply Nat.mul_le_mono; lia).
    assert (Hbv1 : forall p, pmaxn [p] <= NL -> bv_c E p <= 1 + K * (2 + NL)).
    { intros [x | | c] Hp; cbn [bv_c]; try lia.
      pose proof (lookup_c_le _ E x). cbn [pmaxn] in Hp.
      assert (length E * (2 + String.length x) <= K * (2 + NL)) by (apply Nat.mul_le_mono; lia). lia. }
    assert (Hbv : (if mem r rels then match ps with p0 :: rest => bv_c E p0 + match rest with p1 :: _ => bv_c E p1 | [] => 0 end | [] => 0 end else 0)
                  <= 2 * (1 + K * (2 + NL))).
    { destruct (mem r rels); [| lia]. destruct ps as [|p0 [|p1 ps]]; [lia | |].
      - pose proof (Hbv1 p0 HN). lia.
      - assert (Q0 : pmaxn [p0] <= NL) by (destruct p0; cbn [pmaxn] in *; lia).
        assert (Q1 : pmaxn [p1] <= NL) by (destruct p0, p1; cbn [pmaxn] in *; lia).
        pose proof (Hbv1 p0 Q0). pose proof (Hbv1 p1 Q1). lia. }
    destruct (Hrel r) as [Hn Hf].
    destruct (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) as [v|].
    - set (V := 7 + L + (beval sg (flat (cols r 0)) + beval sg (flat (cols r 1)))).
      assert (C : first2_e_c (RMap.find (VStr r) m) r v (second_val E ps) <= 6 + 4 * (beval sg (ct r) + 1) * (V + 3)).
      { apply first2_e_c_le; [intros fs ki E0; exact (W _ _ _ E0) |].
        intros fs x E0. unfold rm_get in Hn, Hf. rewrite E0 in Hn, Hf. cbn [fst] in Hn, Hf. split; [exact Hn |].
        intros f Hin. destruct (Hf f Hin) as [Ef [HA [HL HZ]]]. rewrite <- Ef in HL.
        assert (Z : forall j v0, nth_error (snd f) j = Some v0 -> vsize v0 <= beval sg (flat (cols r j)))
          by (intros j v0 Hv0; apply fits_flat, (Hcf r f); [unfold rm_get; rewrite E0; exact Hin | exact Hv0]).
        split.
        - pose proof (first_key_size0 f L _ HL (Z 0)). unfold V. lia.
        - pose proof (cols_key_size01 f L _ _ HL (Z 0) (Z 1)). unfold V. lia. }
      unfold first2_c. pose proof (find_mc KS L m (VStr r) Hk (HKL _ Kr)). unfold V in C. unfold MC in *. nia.
    - pose proof (rm_get_c_le KS L m (VStr r) Hk (HKL _ Kr)). unfold MC in *. nia.
  Qed.
End IBound.

Lemma le2_of : forall kz m r v cs, NoDup cs -> kfun kz m -> In [0] (kz r) ->
  (forall f, In f (rm_get m (VStr r)) -> fst f = r) ->
  (forall f, In f cs -> In f (rm_get m (VStr r)) /\ first_key f = VPair (VStr r) v) -> length cs <= 2.
Proof.
  intros kz m r v cs Nd Hkf HK Hr Hc.
  set (q := fun f : fact => match snd f with [] => false | _ => true end).
  rewrite (filter_split q cs).
  assert (A1 : length (filter q cs) <= 1).
  { apply filter_le1; [exact Nd |]. intros [fr fvs] [gr gvs] Hf Hg Qf Qg.
    destruct (Hc _ Hf) as [Hf' Ef]. destruct (Hc _ Hg) as [Hg' Eg]. unfold q in Qf, Qg. cbn [snd] in Qf, Qg.
    apply (Hkf r [0] _ _ HK Hf' Hg'). unfold first_key in Ef, Eg. cbn [fst snd] in *.
    destruct fvs as [|a fvs]; [discriminate |]. destruct gvs as [|b gvs]; [discriminate |].
    injection Ef as _ ->. injection Eg as _ ->. reflexivity. }
  assert (A2 : length (filter (fun x => negb (q x)) cs) <= 1).
  { apply filter_le1; [exact Nd |]. intros [fr fvs] [gr gvs] Hf Hg Qf Qg.
    destruct (Hc _ Hf) as [Hf' _]. destruct (Hc _ Hg) as [Hg' _]. unfold q in Qf, Qg. cbn [snd] in Qf, Qg.
    pose proof (Hr _ Hf') as Ef. pose proof (Hr _ Hg') as Eg. cbn [fst] in Ef, Eg.
    destruct fvs; [| discriminate]. destruct gvs; [| discriminate]. subst. reflexivity. }
  lia.
Qed.

Lemma rm_first_le2 : forall kz m r v, rm_wfs m -> NoDup (rm_get m (VStr r)) -> kfun kz m -> In [0] (kz r) ->
  (forall f, In f (rm_get m (VStr r)) -> fst f = r) -> length (rm_first m (VPair (VStr r) v)) <= 2.
Proof.
  intros kz m r v W Hnd Hkf HK Hr. apply (le2_of kz m r v); [apply rm_first_nodup; assumption | assumption | assumption | assumption |].
  intros f Hf. apply (rm_first_spec m r v f (rm_wfs_wf m W)), Hf.
Qed.

Lemma first2_le2 : forall kz m r v o, rm_wfs m -> NoDup (rm_get m (VStr r)) -> kfun kz m -> In [0] (kz r) ->
  (forall f, In f (rm_get m (VStr r)) -> fst f = r) -> length (first2 m r v o) <= 2.
Proof.
  intros kz m r v o W Hnd Hkf HK Hr. apply (le2_of kz m r v); [apply first2_nodup; assumption | assumption | assumption | assumption |].
  intros f Hf. apply (first2_sub_get m r v o f W), Hf.
Qed.

Lemma cands_le2 : forall kz rels srels m E r p0 ps v, rm_wfs m -> NoDup (rm_get m (VStr r)) -> kfun kz m -> In [0] (kz r) ->
  (forall f, In f (rm_get m (VStr r)) -> fst f = r) -> mem r srels = true -> mem r rels = true -> bound_val E p0 = Some v ->
  length (cands rels srels (mk_index m []) [] E r (p0 :: ps)) <= 2.
Proof.
  intros kz rels srels m E r p0 ps v W Hnd Hkf HK Hr Hs Hrl Hv. unfold cands. rewrite ?first2_E_eq, ?first2M_eq in *. rewrite Hs, Hrl. cbn iota beta. rewrite Hv.
  cbn [ix_map]. rewrite first2M_eq. exact (first2_le2 kz m r v _ W Hnd Hkf HK Hr).
Qed.

Section IBoundProof.
  Variable ct sz : rel -> bexp.
  Variable kz : rel -> list (list nat).
  Variable cols : rel -> nat -> shape.
  Variables A L K MCc n NL R : nat.
  Variable sg : nat -> nat.

  Theorem ebix_c_le : forall ls KS rels srels m E G cb sb,
    ibound ct sz kz cols A L K MCc n NL R G ls = Some (cb, sb) -> gfresh n G -> envb G E sg ->
    mbd ct sz A L MCc sg KS m -> (forall r, NoDup (rm_get m (VStr r))) -> kfun kz m -> cfits cols sg m -> (forall k, In k KS -> vsize k <= L) ->
    (forall r, In r (body_rels ls) -> In (VStr r) KS /\ mem r srels = true) ->
    (forall r, bfresh n (sz r) = true) -> (forall r k, sfresh n (cols r k) = true) -> length rels <= R -> length srels <= R ->
    length E + lvars ls <= K -> lmaxn ls <= NL ->
    (forall x, In x (ix_rels (map fst G) ls) -> mem x rels = true) ->
    ebix_c rels srels (mk_index m []) [] ls E <= beval sg cb /\
    length (eval_body_ix rels srels (mk_index m []) [] ls E) <= beval sg sb.
  Proof.
    induction ls as [|l ls IH]; intros KS rels srels m E G cb sb Hb HG HE Hm Hnd Hkf Hcf HKL HKS Hz Hcsf Hr1 Hr2 HK HN Hix.
    - cbn in Hb. injection Hb as <- <-. cbn. lia.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [ibound lvars body_rels lmaxn] in Hb, HK, HKS, HN.
      + destruct (ibound ct sz kz cols A L K MCc n NL R (pshapes cols r 0 ps ++ G) ls) as [[cb' sb']|] eqn:Hb';
          [| discriminate].
        cbn [ebix_c eval_body_ix].
        destruct (HKS r (or_introl eq_refl)) as [Kr Sr].
        pose proof (cands_c_le ct sz cols A L K MCc NL R sg KS rels srels m E r ps Hm Hcf Kr HKL Hr1 Hr2 ltac:(lia) ltac:(lia) Sr) as Hc.
        destruct (Hrel r) as [Hn Hf].
        set (cs := cands rels srels (mk_index m []) [] E r ps) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply cands_length; assumption | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply cands_sub; eauto).
        assert (Hf1 : forall f, In f cs ->
          (2 + scmp_c (fst f) r +
           if String.eqb (fst f) r then
             mp_c E ps (snd f) +
             match match_pats E ps (snd f) with
             | Some E' => ebix_c rels srels (mk_index m []) [] ls E' + length (eval_body_ix rels srels (mk_index m []) [] ls E')
             | None => 0
             end
           else 0) <= beval sg (ROWI sz A L K NL r) +
             (if String.eqb (fst f) r && match match_pats E ps (snd f) with Some _ => true | None => false end
              then beval sg cb' + beval sg sb' else 0) /\
          length (if String.eqb (fst f) r then
                    match match_pats E ps (snd f) with Some E' => eval_body_ix rels srels (mk_index m []) [] ls E' | None => [] end
                  else []) <=
             (if String.eqb (fst f) r && match match_pats E ps (snd f) with Some _ => true | None => false end
              then beval sg sb' else 0)).
        { intros [fr fvs] Hin. destruct (Hf _ (Hcs _ Hin)) as [Ef [HA [HL HZ]]]. cbn [fst snd] in *.
          assert (Sc : scmp_c fr r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length fr) (String.length r)); lia).
          pose proof (mp_c_le ps fvs E NL _ ltac:(lia) (vl_le _ _ HZ)) as Mc.
          assert (Mc' : mp_c E ps fvs <= (A + 1) * (2 + (K + A) * (2 + NL) + beval sg (sz r))).
          { eapply Nat.le_trans; [exact Mc |]. apply Nat.mul_le_mono; [lia |].
            assert ((length E + length fvs) * (2 + NL) <= (K + A) * (2 + NL)) by (apply Nat.mul_le_mono_r; lia). lia. }
          unfold ROWI. cbn [beval].
          destruct (String.eqb fr r); cbn [andb]; [| split; [nia | cbn; lia]].
          destruct (match_pats E ps fvs) as [E1|] eqn:Ex; [| split; [nia | cbn; lia]].
          pose proof (match_pats_length ps fvs E E1 Ex) as LE1.
          destruct (IH KS rels srels m E1 _ cb' sb' Hb' (gfresh_pshapes cols n r ps 0 G HG (Hcsf r))
                      (envb_pshapes cols sg r ps G _ _ _ HE Ex (Hcf r (fr, fvs) (Hcs _ Hin))) Hm Hnd Hkf Hcf HKL (fun r' Hr' => HKS r' (or_intror Hr')) Hz Hcsf Hr1 Hr2
                      ltac:(lia) ltac:(lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels]; apply in_or_app; right; rewrite map_app, pshapes_dom in Hy; exact Hy)) as [I1 I2].
          split; nia. }
        assert (L2 : fkey kz G r ps = true -> length cs <= 2).
        { intros Hfk. destruct ps as [|p0 ps']; [discriminate |].
          assert (Hm' : mem r rels = true) by (apply Hix; cbn [ix_rels]; rewrite (fkey_ix _ _ _ _ Hfk); left; reflexivity).
          assert (Hv : exists v, bound_val E p0 = Some v).
          { unfold fkey in Hfk. apply andb_true_iff in Hfk as [Hb0 _].
            destruct p0 as [y | | c]; cbn [bpat bound_val] in *; [| discriminate | eauto].
            destruct (lookup G y) as [t|] eqn:Ey; [| discriminate]. destruct (HE y t Ey) as [v [Lv _]]. eauto. }
          destruct Hv as [v Hv].
          exact (cands_le2 kz rels srels m E r p0 ps' v W (Hnd r) Hkf (fkey_in _ _ _ _ Hfk) (fun f H0 => proj1 (Hf f H0)) Sr Hm' Hv). }
        destruct (keyed kz G r ps) eqn:Hfb; [destruct (fkey kz G r ps) eqn:Hfk |]; injection Hb as <- <-.
        * set (q := fun f : fact => String.eqb (fst f) r && match match_pats E ps (snd f) with Some _ => true | None => false end).
          assert (Q1 : length (filter q cs) <= 1).
          { apply filter_le1; [apply cands_nodup; [exact W | exact Sr | apply Hnd] |].
            intros [fr fvs] [gr gvs] Hfi Hgi Qf Qg. unfold q in Qf, Qg. cbn [fst snd] in *.
            apply andb_true_iff in Qf as [Ef Xf]. apply andb_true_iff in Qg as [Eg Xg].
            apply String.eqb_eq in Ef, Eg. subst fr gr.
            destruct (match_pats E ps fvs) as [E1|] eqn:Cf; [| discriminate].
            destruct (match_pats E ps gvs) as [E2|] eqn:Cg; [| discriminate].
            exact (keyed_unique kz G _ sg m r ps (r, fvs) (r, gvs) _ _ Hfb HE Hkf (Hcs _ Hfi) (Hcs _ Hgi) eq_refl eq_refl Cf Cg). }
          split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        mp_c E ps (snd f) +
                        match match_pats E ps (snd f) with
                        | Some E' => ebix_c rels srels (mk_index m []) [] ls E' + length (eval_body_ix rels srels (mk_index m []) [] ls E')
                        | None => 0
                        end
                      else 0) cs) <= length cs * beval sg (ROWI sz A L K NL r) + (beval sg cb' + beval sg sb'))
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             assert (length cs * beval sg (ROWI sz A L K NL r) <= 2 * beval sg (ROWI sz A L K NL r))
               by (apply Nat.mul_le_mono_r; exact (L2 eq_refl)).
             cbn [beval]. lia.
          -- rewrite flat_map_concat_map, length_concat, map_map.
             assert (Hs : list_sum (map (fun f => length (if String.eqb (fst f) r then
                      match match_pats E ps (snd f) with Some E' => eval_body_ix rels srels (mk_index m []) [] ls E' | None => [] end
                    else [])) cs) <= length cs * 0 + beval sg sb')
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             lia.
        * set (q := fun f : fact => String.eqb (fst f) r && match match_pats E ps (snd f) with Some _ => true | None => false end).
          assert (Q1 : length (filter q cs) <= 1).
          { apply filter_le1; [apply cands_nodup; [exact W | exact Sr | apply Hnd] |].
            intros [fr fvs] [gr gvs] Hfi Hgi Qf Qg. unfold q in Qf, Qg. cbn [fst snd] in *.
            apply andb_true_iff in Qf as [Ef Xf]. apply andb_true_iff in Qg as [Eg Xg].
            apply String.eqb_eq in Ef, Eg. subst fr gr.
            destruct (match_pats E ps fvs) as [E1|] eqn:Cf; [| discriminate].
            destruct (match_pats E ps gvs) as [E2|] eqn:Cg; [| discriminate].
            exact (keyed_unique kz G _ sg m r ps (r, fvs) (r, gvs) _ _ Hfb HE Hkf (Hcs _ Hfi) (Hcs _ Hgi) eq_refl eq_refl Cf Cg). }
          split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        mp_c E ps (snd f) +
                        match match_pats E ps (snd f) with
                        | Some E' => ebix_c rels srels (mk_index m []) [] ls E' + length (eval_body_ix rels srels (mk_index m []) [] ls E')
                        | None => 0
                        end
                      else 0) cs) <= length cs * beval sg (ROWI sz A L K NL r) + (beval sg cb' + beval sg sb'))
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             assert (length cs * beval sg (ROWI sz A L K NL r) <= beval sg (ct r) * beval sg (ROWI sz A L K NL r))
               by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
          -- rewrite flat_map_concat_map, length_concat, map_map.
             assert (Hs : list_sum (map (fun f => length (if String.eqb (fst f) r then
                      match match_pats E ps (snd f) with Some E' => eval_body_ix rels srels (mk_index m []) [] ls E' | None => [] end
                    else [])) cs) <= length cs * 0 + beval sg sb')
               by (apply (sum_le1 q); [exact Q1 | intros f Hin; apply (Hf1 f Hin)]).
             lia.
        * split.
          -- assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r +
                      if String.eqb (fst f) r then
                        mp_c E ps (snd f) +
                        match match_pats E ps (snd f) with
                        | Some E' => ebix_c rels srels (mk_index m []) [] ls E' + length (eval_body_ix rels srels (mk_index m []) [] ls E')
                        | None => 0
                        end
                      else 0) cs) <= length cs * (beval sg (ROWI sz A L K NL r) + beval sg cb' + beval sg sb')).
             { apply list_sum_mul_le. intros f Hin. destruct (Hf1 f Hin) as [H1 _]. eapply Nat.le_trans; [exact H1 |].
               match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
             assert (length cs * (beval sg (ROWI sz A L K NL r) + beval sg cb' + beval sg sb') <=
                     beval sg (ct r) * (beval sg (ROWI sz A L K NL r) + beval sg cb' + beval sg sb')) by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
          -- assert (Hs : length (flat_map (fun f => if String.eqb (fst f) r then
                      match match_pats E ps (snd f) with Some E' => eval_body_ix rels srels (mk_index m []) [] ls E' | None => [] end
                    else []) cs) <= length cs * beval sg sb').
             { apply length_flat_map_le. intros f Hin. destruct (Hf1 f Hin) as [_ H2]. eapply Nat.le_trans; [exact H2 |].
               match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
             assert (length cs * beval sg sb' <= beval sg (ct r) * beval sg sb') by (apply Nat.mul_le_mono_r; exact Lcs).
             cbn [beval]. lia.
      + destruct (ibound ct sz kz cols A L K MCc n NL R G ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        cbn [ebix_c eval_body_ix].
        destruct (HKS r (or_introl eq_refl)) as [Kr Sr].
        pose proof (cands_c_le ct sz cols A L K MCc NL R sg KS rels srels m E r ps Hm Hcf Kr HKL Hr1 Hr2 ltac:(lia) ltac:(lia) Sr) as Hc.
        destruct (Hrel r) as [Hn Hf].
        set (cs := cands rels srels (mk_index m []) [] E r ps) in *.
        assert (Lcs : length cs <= beval sg (ct r)) by (eapply Nat.le_trans; [apply cands_length; assumption | exact Hn]).
        assert (Hcs : forall f, In f cs -> In f (rm_get m (VStr r))) by (intros f Hin; eapply cands_sub; eauto).
        destruct (IH KS rels srels m E G cb' sb' Hb' HG HE Hm Hnd Hkf Hcf HKL (fun r' Hr' => HKS r' (or_intror Hr')) Hz Hcsf Hr1 Hr2 ltac:(lia) ltac:(lia)
                    ltac:(intros y Hy; apply Hix; cbn [ix_rels]; apply in_or_app; right; exact Hy))
          as [I1 I2].
        assert (L2 : fkey kz G r ps = true -> length cs <= 2).
        { intros Hfk. destruct ps as [|p0 ps']; [discriminate |].
          assert (Hm' : mem r rels = true) by (apply Hix; cbn [ix_rels]; rewrite (fkey_ix _ _ _ _ Hfk); left; reflexivity).
          assert (Hv : exists v, bound_val E p0 = Some v).
          { unfold fkey in Hfk. apply andb_true_iff in Hfk as [Hb0 _].
            destruct p0 as [y | | c]; cbn [bpat bound_val] in *; [| discriminate | eauto].
            destruct (lookup G y) as [t|] eqn:Ey; [| discriminate]. destruct (HE y t Ey) as [v [Lv _]]. eauto. }
          destruct Hv as [v Hv].
          exact (cands_le2 kz rels srels m E r p0 ps' v W (Hnd r) Hkf (fkey_in _ _ _ _ Hfk) (fun f H0 => proj1 (Hf f H0)) Sr Hm' Hv). }
        assert (Hs : list_sum (map (fun f => 2 + scmp_c (fst f) r + mp_c E ps (snd f)) cs) <= length cs * beval sg (ROWI sz A L K NL r)).
        { apply list_sum_mul_le. intros [fr fvs] Hin. destruct (Hf _ (Hcs _ Hin)) as [Ef [HA [HL HZ]]]. cbn [fst snd] in *.
          assert (Sc : scmp_c fr r <= 1 + L) by (unfold scmp_c; pose proof (Nat.le_min_r (String.length fr) (String.length r)); lia).
          pose proof (mp_c_le ps fvs E NL _ ltac:(lia) (vl_le _ _ HZ)) as Mc.
          assert (mp_c E ps fvs <= (A + 1) * (2 + (K + A) * (2 + NL) + beval sg (sz r))).
          { eapply Nat.le_trans; [exact Mc |]. apply Nat.mul_le_mono; [lia |].
            assert ((length E + length fvs) * (2 + NL) <= (K + A) * (2 + NL)) by (apply Nat.mul_le_mono_r; lia). lia. }
          unfold ROWI. cbn [beval]. lia. }
        destruct (fkey kz G r ps) eqn:Hfk; injection Hb as <- <-.
        * assert (length cs * beval sg (ROWI sz A L K NL r) <= 2 * beval sg (ROWI sz A L K NL r))
            by (apply Nat.mul_le_mono_r; exact (L2 eq_refl)).
          cbn [beval]. destruct (existsb (matches E r ps) cs); cbn [length]; split; lia.
        * assert (length cs * beval sg (ROWI sz A L K NL r) <= beval sg (ct r) * beval sg (ROWI sz A L K NL r))
            by (apply Nat.mul_le_mono_r; exact Lcs).
          cbn [beval]. destruct (existsb (matches E r ps) cs); cbn [length]; split; lia.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (ibound ct sz kz cols A L K MCc n NL R ((x, s) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [ebix_c eval_body_ix].
        destruct (ecost_ebound e n G s ce E sg He HG HE) as [Ce Se].
        pose proof (icost_le e E NL (QI K NL) ltac:(lia) ltac:(unfold QI; nia)) as Ci.
        assert (QI K NL * ecost E e <= QI K NL * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        destruct (eval E e) as [v|] eqn:Ev.
        * destruct (IH KS rels srels m ((x, v) :: E) ((x, s) :: G) cb' sb' Hb'
                      (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                      (envb_cons G E sg x s v HE (Se v eq_refl)) Hm Hnd Hkf Hcf HKL (fun r' Hr' => HKS r' Hr') Hz Hcsf Hr1 Hr2
                      ltac:(cbn [length]; lia) ltac:(lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels map fst]; exact Hy)) as [I1 I2].
          cbn [beval]. split; lia.
        * cbn [beval length]. split; lia.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (ibound ct sz kz cols A L K MCc n NL R (gref G e) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [ebix_c eval_body_ix].
        destruct (ecost_ebound e n G s ce E sg He HG HE) as [Ce _].
        pose proof (icost_le e E NL (QI K NL) ltac:(lia) ltac:(unfold QI; nia)) as Ci.
        assert (QI K NL * ecost E e <= QI K NL * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        destruct (eval E e) as [[| [|] | | | | | | |]|] eqn:Ev; cbn [beval length]; try (split; lia).
        destruct (IH KS rels srels m E (gref G e) cb' sb' Hb' (gref_fresh n G e HG) (gref_envb G E sg e HE Ev) Hm Hnd Hkf Hcf HKL (fun r' Hr' => HKS r' Hr') Hz Hcsf Hr1 Hr2 ltac:(lia) ltac:(lia)
                    ltac:(intros y Hy; apply Hix; rewrite gref_names in Hy; cbn [ix_rels]; exact Hy))
          as [I1 I2].
        split; lia.
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (ibound ct sz kz cols A L K MCc n NL R ((x, each_shape s) :: G) ls) as [[cb' sb']|] eqn:Hb'; [| discriminate].
        injection Hb as <- <-. cbn [ebix_c eval_body_ix].
        destruct (ecost_ebound e n G s ce E sg He HG HE) as [Ce Se].
        pose proof (icost_le e E NL (QI K NL) ltac:(lia) ltac:(unfold QI; nia)) as Ci.
        assert (KC : QI K NL * ecost E e <= QI K NL * beval sg ce) by (apply Nat.mul_le_mono_l; exact Ce).
        destruct (eval E e) as [lv|] eqn:Ev; [| cbn [beval length]; split; lia].
        destruct (each_fits s lv sg (Se lv eq_refl)) as [Fl Fel].
        assert (Hel : forall v, In v (elems lv) ->
          1 + ebix_c rels srels (mk_index m []) [] ls ((x, v) :: E) + length (eval_body_ix rels srels (mk_index m []) [] ls ((x, v) :: E))
            <= 1 + beval sg cb' + beval sg sb' /\
          length (eval_body_ix rels srels (mk_index m []) [] ls ((x, v) :: E)) <= beval sg sb').
        { intros v Hin. pose proof (elems_size lv v Hin) as Sv.
          destruct (IH KS rels srels m ((x, v) :: E) ((x, each_shape s) :: G) cb' sb' Hb'
                      (gfresh_cons n G x (each_shape s) HG (each_shape_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                      (envb_cons G E sg x (each_shape s) v HE ltac:(apply (proj2 (each_fits s lv sg (Se lv eq_refl))); assumption)) Hm Hnd Hkf Hcf HKL (fun r' Hr' => HKS r' Hr') Hz Hcsf Hr1 Hr2
                      ltac:(cbn [length]; lia) ltac:(lia)
                      ltac:(intros y Hy; apply Hix; cbn [ix_rels map fst]; exact Hy)) as [I1 I2].
          split; lia. }
        assert (S1 : list_sum (map (fun v => 1 + ebix_c rels srels (mk_index m []) [] ls ((x, v) :: E) +
                       length (eval_body_ix rels srels (mk_index m []) [] ls ((x, v) :: E))) (elems lv))
                     <= length (elems lv) * (1 + beval sg cb' + beval sg sb')) by (apply list_sum_mul_le; intros v Hin; apply Hel, Hin).
        assert (S2 : length (flat_map (fun v => eval_body_ix rels srels (mk_index m []) [] ls ((x, v) :: E)) (elems lv))
                     <= length (elems lv) * beval sg sb') by (apply length_flat_map_le; intros v Hin; apply Hel, Hin).
        assert (length (elems lv) * (1 + beval sg cb' + beval sg sb') <= beval sg (each_count s) * (1 + beval sg cb' + beval sg sb'))
          by (apply Nat.mul_le_mono_r; lia).
        assert (length (elems lv) * beval sg sb' <= beval sg (each_count s) * beval sg sb') by (apply Nat.mul_le_mono_r; lia).
        cbn [beval]. split; nia.
  Qed.

  Theorem ebix_env : forall ls KS rels srels m E G Gf E',
    lgamma cols n G ls = Some Gf -> gfresh n G -> envb G E sg ->
    mbd ct sz A L MCc sg KS m -> (forall r, In r (body_rels ls) -> mem r srels = true) ->
    cfits cols sg m -> (forall r k, sfresh n (cols r k) = true) ->
    In E' (eval_body_ix rels srels (mk_index m []) [] ls E) ->
    envb Gf E' sg /\ gfresh n Gf /\ length E' <= length E + lvars ls.
  Proof.
    induction ls as [|l ls IH]; intros KS rels srels m E G Gf E' Hg HG HE Hm Hs Hcf Hcsf Hin.
    - cbn in Hg. injection Hg as <-. cbn in Hin. destruct Hin as [<- | []]. cbn. split; [| split]; auto; lia.
    - pose proof Hm as Hm0. destruct Hm0 as [Hk [W [HMC Hrel]]].
      destruct l as [r ps | r ps | x e | e | x e]; cbn [lgamma lvars body_rels] in Hg, Hs |- *; cbn [eval_body_ix] in Hin.
      + apply in_flat_map in Hin as [f [Hf Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        pose proof (Hcf r f (cands_sub rels srels m E r ps f W (Hs r (or_introl eq_refl)) Hf)) as HZ.
        destruct (match_pats E ps (snd f)) as [E1|] eqn:Ex; [| contradiction].
        pose proof (match_pats_length ps (snd f) E E1 Ex).
        destruct (IH KS rels srels m E1 _ Gf E' Hg (gfresh_pshapes cols n r ps 0 G HG (Hcsf r)) (envb_pshapes cols sg r ps G _ _ _ HE Ex HZ) Hm
                    (fun r' Hr' => Hs r' (or_intror Hr')) Hcf Hcsf Hin) as [I1 [I2 I3]].
        split; [exact I1 | split; [exact I2 | lia]].
      + destruct (existsb _ _); [contradiction |].
        destruct (IH KS rels srels m E G Gf E' Hg HG HE Hm (fun r' Hr' => Hs r' (or_intror Hr')) Hcf Hcsf Hin) as [I1 [I2 I3]].
        split; [exact I1 | split; [exact I2 | lia]].
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (ecost_ebound e n G s ce E sg He HG HE) as [_ Se].
        destruct (eval E e) as [v|] eqn:Ev; [| contradiction].
        destruct (IH KS rels srels m ((x, v) :: E) ((x, s) :: G) Gf E' Hg
                    (gfresh_cons n G x s HG (proj1 (ebound_fresh e n G s ce He HG)))
                    (envb_cons G E sg x s v HE (Se v eq_refl)) Hm Hs Hcf Hcsf Hin) as [I1 [I2 I3]].
        cbn [length] in I3. split; [exact I1 | split; [exact I2 | lia]].
      + destruct (eval E e) as [[| [|] | | | | | | |]|] eqn:Ec; try contradiction.
        destruct (IH KS rels srels m E (gref G e) Gf E' Hg (gref_fresh n G e HG) (gref_envb G E sg e HE Ec) Hm Hs Hcf Hcsf Hin) as [I1 [I2 I3]].
        split; [exact I1 | split; [exact I2 | lia]].
      + destruct (ebound n G e) as [[s ce]|] eqn:He; [| discriminate].
        destruct (ecost_ebound e n G s ce E sg He HG HE) as [_ Se].
        destruct (eval E e) as [lv|] eqn:Ev; [| contradiction].
        apply in_flat_map in Hin as [v [Hv Hin]].
        destruct (each_fits s lv sg (Se lv eq_refl)) as [Fl Fel]. pose proof (elems_size lv v Hv).
        destruct (IH KS rels srels m ((x, v) :: E) ((x, each_shape s) :: G) Gf E' Hg
                    (gfresh_cons n G x (each_shape s) HG (each_shape_fresh s n (proj1 (ebound_fresh e n G s ce He HG))))
                    (envb_cons G E sg x (each_shape s) v HE ltac:(apply (proj2 (each_fits s lv sg (Se lv eq_refl))); assumption)) Hm Hs Hcf Hcsf Hin) as [I1 [I2 I3]].
        cbn [length] in I3. split; [exact I1 | split; [exact I2 | lia]].
  Qed.
End IBoundProof.
