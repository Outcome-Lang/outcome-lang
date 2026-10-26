(** * Compiled rule bodies (plans)

    The evaluator interprets a rule body literal by literal over an
    environment of named variables: every variable use is a lookup by name,
    every pattern decides at run time whether it binds or compares, every
    expression is walked by [eval]. A rule's body is fixed when the program
    is loaded, so all of that can be decided once. This file compiles a rule
    into a [prule]:

    - variables become positions in a list of values (the "slots"), chosen
      from the static order in which the body binds them: [slot_of];
    - expressions become [cexpr], which read slots by position: [cexp];
    - each atom's columns become one action each (skip, compare with a
      constant, compare with a slot, bind a new slot): [ccols];
    - each atom gets its access path (the relation's slice, or its
      first-key index with a key from a constant or a slot), the same one
      [eval_body_ix] would pick at run time: [ckey];
    - the head's expressions are compiled against the slots the body binds.

    [plan_out m (compile_rule r)] is then exactly [flat_out m r], the output
    the evaluator computes for a rule of a non-recursive stratum, on every
    relation map ([plan_out_eq]). Strata evaluated with plans
    ([stratum_mp], [run_strata_cp]) are therefore exactly the evaluator's,
    and so is an incremental tick that uses them ([citick_eq]), which by
    [IncrProof.itick_spec] computes [tick] ([citick_spec]).

    The correspondence behind it all: a slot list [sv] under the static
    context [cx] (the names of the slots, most recent first) stands for the
    environment [combine cx sv]. *)

From Stdlib Require Import String List Bool Lia.
From OC Require Import Types Order Expr Rules Safety Props Incr IncrProof.
Import ListNotations.

(** ** Slots *)

(** The slot of variable [x]: its first position in [cx]. *)
Fixpoint slot_of (cx : list string) (x : string) : option nat :=
  match cx with
  | [] => None
  | y :: cx' => if String.eqb x y then Some 0 else option_map S (slot_of cx' x)
  end.

Lemma lookup_combine : forall cx (sv : list value) x, length sv = length cx ->
  lookup (combine cx sv) x = match slot_of cx x with Some i => nth_error sv i | None => None end.
Proof.
  induction cx as [|y cx IH]; intros [|v sv] x H; cbn in *; try discriminate; [reflexivity |].
  destruct (String.eqb x y); [reflexivity |].
  rewrite IH by (injection H; auto). destruct (slot_of cx x); reflexivity.
Qed.

Lemma slot_of_lt : forall cx x i, slot_of cx x = Some i -> i < length cx.
Proof.
  induction cx as [|y cx IH]; intros x i H; cbn in H; [discriminate |].
  destruct (String.eqb x y); [injection H as <-; cbn; lia |].
  destruct (slot_of cx x) as [j|] eqn:Hj; cbn in H; [| discriminate].
  injection H as <-. cbn. specialize (IH x j Hj). lia.
Qed.

(** ** Compiled expressions *)

Inductive cexpr : Type :=
| CVar (i : nat)
| CNone                (* a variable the body does not bind: no value *)
| CConst (v : value)
| CUn (o : unop) (a : cexpr)
| CBin (o : binop) (a b : cexpr)
| CPair (a b : cexpr)
| CFst (a : cexpr)
| CSnd (a : cexpr)
| CInl (a : cexpr)
| CInr (a : cexpr)
| CCase (a l r : cexpr)     (* [l], [r] see the payload at slot 0 *)
| CIf (c a b : cexpr)
| CLet (a b : cexpr)        (* [b] sees [a]'s value at slot 0 *)
| CNil
| CCons (h t : cexpr)
| CFold (l i b : cexpr).    (* [b] sees the element at slot 0, the accumulator at 1 *)

Fixpoint ceval (sv : list value) (e : cexpr) : option value :=
  match e with
  | CVar i => nth_error sv i
  | CNone => None
  | CConst v => Some v
  | CUn o a => match ceval sv a with Some va => eval_unop o va | None => None end
  | CBin o a b =>
      match ceval sv a, ceval sv b with
      | Some va, Some vb => eval_binop o va vb
      | _, _ => None
      end
  | CPair a b =>
      match ceval sv a, ceval sv b with
      | Some va, Some vb => Some (VPair va vb)
      | _, _ => None
      end
  | CFst a => match ceval sv a with Some (VPair va _) => Some va | _ => None end
  | CSnd a => match ceval sv a with Some (VPair _ vb) => Some vb | _ => None end
  | CInl a => match ceval sv a with Some va => Some (VInl va) | None => None end
  | CInr a => match ceval sv a with Some va => Some (VInr va) | None => None end
  | CCase a l r =>
      match ceval sv a with
      | Some (VInl v) => ceval (v :: sv) l
      | Some (VInr v) => ceval (v :: sv) r
      | _ => None
      end
  | CIf c a b =>
      match ceval sv c with
      | Some (VBool true) => ceval sv a
      | Some (VBool false) => ceval sv b
      | _ => None
      end
  | CLet a b => match ceval sv a with Some va => ceval (va :: sv) b | None => None end
  | CNil => Some VNil
  | CCons h t =>
      match ceval sv h, ceval sv t with
      | Some vh, Some vt => Some (VCons vh vt)
      | _, _ => None
      end
  | CFold l i b =>
      match ceval sv l, ceval sv i with
      | Some vl, Some vi =>
          (fix go (v : value) : option value :=
             match v with
             | VNil => Some vi
             | VCons h t =>
                 match go t with
                 | Some va => ceval (h :: va :: sv) b
                 | None => None
                 end
             | _ => None
             end) vl
      | _, _ => None
      end
  end.

Fixpoint cexp (cx : list string) (e : expr) : cexpr :=
  match e with
  | EVar x => match slot_of cx x with Some i => CVar i | None => CNone end
  | EConst v _ => CConst v
  | EUn o a => CUn o (cexp cx a)
  | EBin o a b => CBin o (cexp cx a) (cexp cx b)
  | EPair a b => CPair (cexp cx a) (cexp cx b)
  | EFst a => CFst (cexp cx a)
  | ESnd a => CSnd (cexp cx a)
  | EInl _ a => CInl (cexp cx a)
  | EInr _ a => CInr (cexp cx a)
  | ECase a x l y r => CCase (cexp cx a) (cexp (x :: cx) l) (cexp (y :: cx) r)
  | EIf c a b => CIf (cexp cx c) (cexp cx a) (cexp cx b)
  | ELet x a b => CLet (cexp cx a) (cexp (x :: cx) b)
  | ENil _ => CNil
  | ECons h t => CCons (cexp cx h) (cexp cx t)
  | EFold l i x acc b => CFold (cexp cx l) (cexp cx i) (cexp (x :: acc :: cx) b)
  end.

Theorem cexp_correct : forall e cx sv, length sv = length cx ->
  ceval sv (cexp cx e) = eval (combine cx sv) e.
Proof.
  induction e as [x | v t | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | t a IHa | t a IHa
                 | a IHa x l IHl y r IHr | c IHc a IHa b IHb | x a IHa b IHb | t | h IHh tl IHt
                 | l IHl i IHi x acc b IHb];
    intros cx sv H; cbn [cexp ceval eval].
  - rewrite lookup_combine by exact H. destruct (slot_of cx x); reflexivity.
  - reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa, IHb by exact H. reflexivity.
  - rewrite IHa, IHb by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. reflexivity.
  - rewrite IHa by exact H. destruct (eval (combine cx sv) a) as [[]|]; try reflexivity.
    + rewrite IHl by (cbn; f_equal; exact H). reflexivity.
    + rewrite IHr by (cbn; f_equal; exact H). reflexivity.
  - rewrite IHc by exact H. destruct (eval (combine cx sv) c) as [[]|]; try reflexivity.
    destruct b0; [apply IHa | apply IHb]; exact H.
  - rewrite IHa by exact H. destruct (eval (combine cx sv) a); [| reflexivity].
    rewrite IHb by (cbn; f_equal; exact H). reflexivity.
  - reflexivity.
  - rewrite IHh, IHt by exact H. reflexivity.
  - rewrite IHl, IHi by exact H.
    destruct (eval (combine cx sv) l) as [vl|]; [| reflexivity].
    destruct (eval (combine cx sv) i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | h IHh tl IHt]; try reflexivity.
    rewrite IHt.
    match goal with |- match ?o with Some _ => _ | None => None end = _ => destruct o end; [| reflexivity].
    rewrite IHb by (cbn; f_equal; f_equal; exact H). reflexivity.
Qed.

Fixpoint ceval_list (sv : list value) (es : list cexpr) : option (list value) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match ceval sv e, ceval_list sv es' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

Lemma ceval_list_correct : forall es cx sv, length sv = length cx ->
  ceval_list sv (map (cexp cx) es) = eval_exprs (combine cx sv) es.
Proof.
  induction es as [|e es IH]; intros cx sv H; [reflexivity |].
  cbn [map ceval_list eval_exprs]. rewrite cexp_correct, IH by exact H. reflexivity.
Qed.

(** ** Compiled atoms *)

(** What to do with one column of a fact. *)
Inductive colop : Type :=
| OSkip                (* a wildcard *)
| OConst (c : value)   (* must equal [c] *)
| OSlot (i : nat)      (* must equal slot [i] *)
| OBind.               (* becomes the new slot 0 *)

Fixpoint exec_cols (os : list colop) (sv : list value) (vs : list value) : option (list value) :=
  match os, vs with
  | [], [] => Some sv
  | o :: os', v :: vs' =>
      match o with
      | OSkip => exec_cols os' sv vs'
      | OConst c => if value_eqb c v then exec_cols os' sv vs' else None
      | OSlot i =>
          match nth_error sv i with
          | Some v' => if value_eqb v' v then exec_cols os' sv vs' else None
          | None => None
          end
      | OBind => exec_cols os' (v :: sv) vs'
      end
  | _, _ => None
  end.

Fixpoint ccols (cx : list string) (ps : list pat) : list colop * list string :=
  match ps with
  | [] => ([], cx)
  | PWild :: ps' => let (os, cx') := ccols cx ps' in (OSkip :: os, cx')
  | PConst c :: ps' => let (os, cx') := ccols cx ps' in (OConst c :: os, cx')
  | PVar x :: ps' =>
      match slot_of cx x with
      | Some i => let (os, cx') := ccols cx ps' in (OSlot i :: os, cx')
      | None => let (os, cx') := ccols (x :: cx) ps' in (OBind :: os, cx')
      end
  end.

Lemma ccols_correct : forall ps cx sv vs, length sv = length cx ->
  match_pats (combine cx sv) ps vs = option_map (combine (snd (ccols cx ps))) (exec_cols (fst (ccols cx ps)) sv vs) /\
  (forall sv', exec_cols (fst (ccols cx ps)) sv vs = Some sv' -> length sv' = length (snd (ccols cx ps))).
Proof.
  induction ps as [|p ps IH]; intros cx sv vs H.
  - destruct vs; cbn; [split; [reflexivity | intros sv' E; injection E as <-; exact H] |].
    split; [reflexivity | discriminate].
  - destruct p as [x | | c].
    + cbn [ccols]. destruct (slot_of cx x) as [i|] eqn:Hi.
      * destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
        destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
        cbn [match_pats exec_cols]. rewrite lookup_combine, Hi by exact H.
        destruct (nth_error sv i) eqn:En;
          [| exfalso; apply nth_error_None in En; pose proof (slot_of_lt cx x i Hi); lia].
        destruct (value_eqb v0 v); [| split; [reflexivity | discriminate]].
        specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
      * destruct (ccols (x :: cx) ps) as [os cx'] eqn:Hc. cbn [fst snd].
        destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
        cbn [match_pats exec_cols]. rewrite lookup_combine, Hi by exact H.
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        specialize (IH (x :: cx) (v :: sv) vs H'). rewrite Hc in IH. exact IH.
    + cbn [ccols]. destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
      destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
      cbn [match_pats exec_cols]. specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
    + cbn [ccols]. destruct (ccols cx ps) as [os cx'] eqn:Hc. cbn [fst snd].
      destruct vs as [|v vs]; [split; [reflexivity | discriminate] |].
      cbn [match_pats exec_cols]. destruct (value_eqb c v); [| split; [reflexivity | discriminate]].
      specialize (IH cx sv vs H). rewrite Hc in IH. exact IH.
Qed.

(** The first-key lookup of an atom, if it has one. *)
Inductive kref : Type := KNone | KConst (c : value) | KSlot (i : nat).

Definition kval (sv : list value) (k : kref) : option value :=
  match k with KNone => None | KConst c => Some c | KSlot i => nth_error sv i end.

(** The access path [cands] picks for an atom on [r]: the first-key index
    when [r] is in [rels] and the first argument is bound. *)
Definition ckey (rels : list rel) (cx : list string) (r : rel) (ps : list pat) : kref :=
  if mem r rels then
    match ps with
    | PVar x :: _ => match slot_of cx x with Some i => KSlot i | None => KNone end
    | PConst c :: _ => KConst c
    | _ => KNone
    end
  else KNone.

Lemma ckey_correct : forall rels cx sv r ps, length sv = length cx ->
  kval sv (ckey rels cx r ps) =
  if mem r rels then match ps with p0 :: _ => bound_val (combine cx sv) p0 | [] => None end else None.
Proof.
  intros rels cx sv r ps H. unfold ckey. destruct (mem r rels); [| reflexivity].
  destruct ps as [|[x | | c] ps]; cbn; try reflexivity.
  rewrite lookup_combine by exact H. destruct (slot_of cx x); reflexivity.
Qed.

(** ** Plans *)

Inductive pstep : Type :=
| PScan (r : rel) (k : kref) (os : list colop)   (* join with the facts of [r] *)
| PNot (r : rel) (k : kref) (os : list colop)    (* no fact of [r] matches *)
| PLet (e : cexpr)                               (* [e]'s value becomes slot 0 *)
| PIf (e : cexpr)                                (* [e] must be true *)
| PIn (e : cexpr).                               (* each element of the list [e] becomes slot 0 *)

Definition pplan := list pstep.

(** The facts an atom looks at, in a relation map. *)
Definition pcands (m : rmap) (sv : list value) (r : rel) (k : kref) : list fact :=
  match kval sv k with
  | Some v => rm_first m (VPair (VStr r) v)
  | None => rm_get m (VStr r)
  end.

Definition matches_c (r : rel) (os : list colop) (sv : list value) (f : fact) : bool :=
  String.eqb (fst f) r && match exec_cols os sv (snd f) with Some _ => true | None => false end.

(** Every slot list satisfying the plan, extending [sv]. *)
Fixpoint exec (m : rmap) (p : pplan) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | PScan r k os :: p' =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' => exec m p' sv'
          | None => []
          end
        else []) (pcands m sv r k)
  | PNot r k os :: p' =>
      if existsb (matches_c r os sv) (pcands m sv r k) then [] else exec m p' sv
  | PLet e :: p' =>
      match ceval sv e with
      | Some v => exec m p' (v :: sv)
      | None => []
      end
  | PIf e :: p' =>
      match ceval sv e with
      | Some (VBool true) => exec m p' sv
      | _ => []
      end
  | PIn e :: p' =>
      match ceval sv e with
      | Some l => flat_map (fun v => exec m p' (v :: sv)) (elems l)
      | None => []
      end
  end.

(** The plan of a body, and the names of the slots it ends with. *)
Fixpoint cbody (rels : list rel) (cx : list string) (ls : list literal) : pplan * list string :=
  match ls with
  | [] => ([], cx)
  | LPos r ps :: ls' =>
      let (os, cx1) := ccols cx ps in
      let (p, cx2) := cbody rels cx1 ls' in (PScan r (ckey rels cx r ps) os :: p, cx2)
  | LNeg r ps :: ls' =>
      let (p, cx2) := cbody rels cx ls' in (PNot r (ckey rels cx r ps) (fst (ccols cx ps)) :: p, cx2)
  | LBind x e :: ls' =>
      let (p, cx2) := cbody rels (x :: cx) ls' in (PLet (cexp cx e) :: p, cx2)
  | LGuard e :: ls' =>
      let (p, cx2) := cbody rels cx ls' in (PIf (cexp cx e) :: p, cx2)
  | LIn x e :: ls' =>
      let (p, cx2) := cbody rels (x :: cx) ls' in (PIn (cexp cx e) :: p, cx2)
  end.

Lemma flat_map_ext_in : forall {A B} (f g : A -> list B) (l : list A),
  (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof.
  intros A B f g l H. induction l as [|x l IH]; [reflexivity |].
  cbn. rewrite H by (left; reflexivity). rewrite IH by (intros y Hy; apply H; right; exact Hy). reflexivity.
Qed.

Lemma map_flat_map : forall {A B C} (g : B -> C) (f : A -> list B) (l : list A),
  map g (flat_map f l) = flat_map (fun x => map g (f x)) l.
Proof.
  intros A B C g f l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite map_app, IH. reflexivity.
Qed.

Lemma flat_map_map : forall {A B C} (f : B -> list C) (g : A -> B) (l : list A),
  flat_map f (map g l) = flat_map (fun x => f (g x)) l.
Proof. intros A B C f g l. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite IH. reflexivity. Qed.

Lemma existsb_ext : forall {A} (f g : A -> bool) (l : list A), (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros A f g l H. induction l as [|x l IH]; [reflexivity |]. cbn. rewrite H, IH. reflexivity. Qed.

Lemma pcands_correct : forall rels srels m cx sv r ps, length sv = length cx -> mem r srels = true ->
  pcands m sv r (ckey rels cx r ps) = cands rels srels (mk_index m []) [] (combine cx sv) r ps.
Proof.
  intros rels srels m cx sv r ps H Hs. unfold pcands, cands. rewrite ckey_correct by exact H.
  rewrite Hs. reflexivity.
Qed.

Lemma mem_in : forall x l, In x l -> mem x l = true.
Proof.
  intros x l H. unfold mem. apply existsb_exists. exists x. split; [exact H | apply String.eqb_refl].
Qed.

(** A plan computes exactly the environments [eval_body_ix] does (as slot
    lists, under the plan's final names), in the same order. *)
Theorem cbody_correct : forall ls rels srels m cx sv, length sv = length cx ->
  (forall x, In x (body_rels ls) -> mem x srels = true) ->
  eval_body_ix rels srels (mk_index m []) [] ls (combine cx sv) =
    map (combine (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv) /\
  Forall (fun sv' => length sv' = length (snd (cbody rels cx ls))) (exec m (fst (cbody rels cx ls)) sv).
Proof.
  induction ls as [|l ls IH]; intros rels srels m cx sv H Hs.
  - cbn. split; [reflexivity | constructor; [exact H | constructor]].
  - destruct l as [r ps | r ps | x e | e | x e].
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (ccols cx ps) as [os cx1] eqn:Hc.
      destruct (cbody rels cx1 ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite <- (pcands_correct rels srels m cx sv r ps H (Hs r (or_introl eq_refl))).
      assert (Hs' : forall x, In x (body_rels ls) -> mem x srels = true) by (intros x Hx; apply Hs; right; exact Hx).
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros f _. destruct (String.eqb (fst f) r); [| reflexivity].
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm Hl]. rewrite Hc in Hm, Hl. cbn [fst snd] in Hm, Hl.
        rewrite Hm. destruct (exec_cols os sv (snd f)) as [sv'|]; [| reflexivity]. cbn [option_map].
        destruct (IH rels srels m cx1 sv' (Hl sv' eq_refl) Hs') as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [f [_ Hin]].
        destruct (String.eqb (fst f) r); [| contradiction].
        destruct (ccols_correct ps cx sv (snd f) H) as [_ Hl]. rewrite Hc in Hl. cbn [fst snd] in Hl.
        destruct (exec_cols os sv (snd f)) as [sv'|]; [| contradiction].
        destruct (IH rels srels m cx1 sv' (Hl sv' eq_refl) Hs') as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels cx ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite <- (pcands_correct rels srels m cx sv r ps H (Hs r (or_introl eq_refl))).
      assert (Hs' : forall x, In x (body_rels ls) -> mem x srels = true) by (intros x Hx; apply Hs; right; exact Hx).
      assert (Hx : existsb (matches (combine cx sv) r ps) (pcands m sv r (ckey rels cx r ps)) =
                   existsb (matches_c r (fst (ccols cx ps)) sv) (pcands m sv r (ckey rels cx r ps))).
      { apply existsb_ext. intros f. unfold matches, matches_c.
        destruct (ccols_correct ps cx sv (snd f) H) as [Hm _]. rewrite Hm.
        destruct (exec_cols (fst (ccols cx ps)) sv (snd f)); reflexivity. }
      rewrite Hx. destruct (existsb (matches_c r (fst (ccols cx ps)) sv) (pcands m sv r (ckey rels cx r ps))).
      { split; [reflexivity | constructor]. }
      destruct (IH rels srels m cx sv H Hs') as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [v|]; [| split; [reflexivity | constructor]].
      assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
      destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels cx ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H.
      destruct (eval (combine cx sv) e) as [[]|]; try (split; [reflexivity | constructor]).
      destruct b; [| split; [reflexivity | constructor]].
      destruct (IH rels srels m cx sv H Hs) as [E F]. rewrite Hb in E, F. exact (conj E F).
    + cbn [cbody eval_body_ix body_rels] in *.
      destruct (cbody rels (x :: cx) ls) as [p cx2] eqn:Hb. cbn [fst snd exec].
      rewrite cexp_correct by exact H. destruct (eval (combine cx sv) e) as [l|]; [| split; [reflexivity | constructor]].
      split.
      * rewrite map_flat_map. apply flat_map_ext_in. intros v _.
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [E _]. rewrite Hb in E. exact E.
      * apply Forall_forall. intros sv2 Hin. apply in_flat_map in Hin as [v [_ Hin]].
        assert (H' : length (v :: sv) = length (x :: cx)) by (cbn; f_equal; exact H).
        destruct (IH rels srels m (x :: cx) (v :: sv) H' Hs) as [_ F]. rewrite Hb in F.
        rewrite Forall_forall in F. apply F, Hin.
Qed.

(** ** Compiled rules *)

Record prule : Type := mk_prule {
  pr_head : rel;
  pr_copy : option (rel * nat);    (* a copy rule: its relation and arity *)
  pr_plan : pplan;
  pr_args : list cexpr;
  pr_agg : option cexpr
}.

Definition compile_rule (r : rule) : prule :=
  let (p, cx) := cbody (ix_rels [] (body r)) [] (body r) in
  mk_prule (head r) (copy_of r) p (map (cexp cx) (head_args r)) (option_map (cexp cx) (ragg r)).

(** A compiled rule's output from a relation map (as [flat_out]: copy rules
    take their relation's facts). *)
Definition plan_out (m : rmap) (pr : prule) : db :=
  match pr_copy pr with
  | Some (x, n) => filter (fun f => PeanoNat.Nat.eqb (length (snd f)) n) (rm_get m (VStr x))
  | None =>
      let sl := exec m (pr_plan pr) [] in
      match pr_agg pr with
      | None =>
          flat_map (fun sv => match ceval_list sv (pr_args pr) with
                              | Some vs => [(pr_head pr, vs)]
                              | None => []
                              end) sl
      | Some ce =>
          apply_agg_ps (pr_head pr)
            (flat_map (fun sv => match ceval_list sv (pr_args pr), ceval sv ce with
                                 | Some k, Some v => [(k, v)]
                                 | _, _ => []
                                 end) sl)
      end
  end.

(** The compiled rule computes exactly what the evaluator computes for the
    rule, on any relation map. *)
Theorem plan_out_eq : forall m r, plan_out m (compile_rule r) = flat_out m r.
Proof.
  intros m r. unfold compile_rule, flat_out.
  destruct (cbody_correct (body r) (ix_rels [] (body r)) (body_rels (body r)) m [] [] eq_refl
              (fun x Hx => mem_in x _ Hx)) as [E F].
  cbn [combine] in E.
  destruct (cbody (ix_rels [] (body r)) [] (body r)) as [p cx] eqn:Hb. cbn [fst snd] in E, F.
  unfold plan_out. cbn [pr_copy pr_plan pr_args pr_agg pr_head].
  destruct (copy_of r) as [[x n]|]; [reflexivity |].
  rewrite E. rewrite Forall_forall in F. unfold rule_of. destruct (ragg r) as [e|]; cbn [option_map].
  - f_equal. unfold pairs_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct, cexp_correct by (apply F, Hin). reflexivity.
  - unfold plain_of. rewrite flat_map_map. apply flat_map_ext_in. intros sv Hin.
    rewrite ceval_list_correct by (apply F, Hin). reflexivity.
Qed.

(** ** Strata and incremental ticks with plans *)

(** A stratum with its rules compiled. Recursive strata saturate as before. *)
Definition stratum_mp (fuel : nat) (sp : splan) (prs : list prule) (m : rmap) : option rmap :=
  if sp_own sp then stratum_m fuel sp m
  else
    match fuel with
    | O => None
    | S _ => let m1 := rm_index (sp_ix sp) m in Some (rm_add (flat_map (plan_out m1) prs) m1)
    end.

Lemma stratum_mp_eq : forall fuel sp m,
  stratum_mp fuel sp (map compile_rule (sp_rules sp)) m = stratum_m fuel sp m.
Proof.
  intros fuel sp m. unfold stratum_mp, stratum_m. destruct (sp_own sp); [reflexivity |].
  destruct fuel; [reflexivity |]. rewrite flat_map_map.
  rewrite (flat_map_ext (fun r => plan_out _ (compile_rule r)) (flat_out _)) by (intros r; apply plan_out_eq).
  reflexivity.
Qed.

Fixpoint run_strata_cp (fuel : nat) (sps : list (splan * list prule)) (dirty : option rset) (m : rmap)
    : option rmap :=
  match sps with
  | [] => Some m
  | (sp, prs) :: sps' =>
      if dirty_in dirty (sp_reads sp) then
        match stratum_mp fuel sp prs (rm_clear (sp_heads sp) m) with
        | Some m1 =>
            let ch := filter (fun r => negb (facts_eqb (rfacts m r) (rfacts m1 r))) (sp_heads sp) in
            run_strata_cp fuel sps' (option_map (rs_add_all ch) dirty) m1
        | None => None
        end
      else run_strata_cp fuel sps' dirty m
  end.

Definition plans_of (sps : list splan) : list (splan * list prule) :=
  map (fun sp => (sp, map compile_rule (sp_rules sp))) sps.

Lemma run_strata_cp_eq : forall fuel sps dirty m,
  run_strata_cp fuel (plans_of sps) dirty m = run_strata_c fuel sps dirty m.
Proof.
  intros fuel sps. induction sps as [|sp sps IH]; intros dirty m; [reflexivity |].
  cbn [plans_of map run_strata_cp run_strata_c]. fold (plans_of sps).
  destruct (dirty_in dirty (sp_reads sp)); [| apply IH].
  rewrite stratum_mp_eq. destruct (stratum_m fuel sp (rm_clear (sp_heads sp) m)); [apply IH | reflexivity].
Qed.

(** A program's incremental plan with its strata compiled. *)
Record cplan : Type := mk_cplan {
  cp_ip : iplan;
  cp_strata : list (splan * list prule)
}.

Definition cplan_of (p : prog) : cplan :=
  let ip := iplan_of p in mk_cplan ip (plans_of (ip_strata ip)).

(** [Incr.itick_go], with the strata evaluated through plans. *)
Definition citick_go (cp : cplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  let pl := cp_ip cp in
  let irs := fact_rels inputs in
  let junk := junk_of pl ps in
  match run_strata_cp fuel (cp_strata cp) (option_map (fun ch => rs_of (irs ++ ch)) (ps_dirty ps))
                      (rm_add inputs (ps_map ps)) with
  | Some mf =>
      let m1 := rm_index (ip_nix pl) mf in
      let '(m2, ad, rm, ch) := next_step m1 (ip_next pl) m1 in
      Some (mk_pst (rm_clear (junk ++ irs) m2) (Some (junk ++ ch ++ irs)), norm ad,
            norm (flat_map (rfacts (ps_map ps)) junk ++ rm), norm (flat_map (rfacts mf) (ip_outs pl)))
  | None => None
  end.

Definition citick (cp : cplan) (fuel : nat) (ps : pstate) (inputs : db) : option (pstate * db * db * db) :=
  if itick_ok (cp_ip cp) ps inputs then citick_go cp fuel ps inputs else itick_full (cp_ip cp) fuel ps inputs.

Theorem citick_eq : forall p fuel ps inputs,
  citick (cplan_of p) fuel ps inputs = itick (iplan_of p) fuel ps inputs.
Proof.
  intros p fuel ps inputs. unfold citick, itick, citick_go, itick_go, cplan_of. cbn [cp_ip cp_strata].
  rewrite run_strata_cp_eq. reflexivity.
Qed.

(** So an incremental tick through plans computes [tick]. *)
Corollary citick_spec : forall fuel p ps s inputs,
  wf_prog p = true -> db_ok (decls p) s -> pst_ok fuel p ps s ->
  match citick (cplan_of p) fuel ps inputs with
  | Some (ps', adds, dels, outs) =>
      exists s', tick fuel p s inputs = Some (s', outs) /\ pst_ok fuel p ps' s' /\
                 adds = fresh s' s /\ dels = fresh s s'
  | None => tick fuel p s inputs = None
  end.
Proof. intros fuel p ps s inputs Hwf Hdb Hok. rewrite citick_eq. apply itick_spec; assumption. Qed.
