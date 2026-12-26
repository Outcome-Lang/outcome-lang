(** * Pages of a collected list, read without sorting it

    OL has no limit or top-k. A "newest 20" page is a [collect] of every post
    into its sorted, duplicate-free list, and an [enumerate] of that list kept
    to a window of positions ([bench/apps/feed.ol]):

      newest(r, collect((0 - t, p, s))) :- page(r, _), post(p, t, s).
      entry(r, k, p, s) :- page(r, g), newest(r, xs), (k, o, p, s) in enumerate(xs),
        k >= 20 * g, k < 20 * g + 20.

    Evaluated as written, every page sorts every post and walks every
    position. Two evaluations of a rule here compute exactly the same facts
    with less work:

    - The collect ([collect_fast]). When the collected expression reads only
      the last atom of the body, and the group keys only the literals before
      it, every group's list is the same: [canon] of the values of that
      atom's rows. For a relation of the state whose value determines the
      row ([inj_ok]), an [scoll] keeps that list (its value and length)
      without rows: the carried state says it is of the relation's facts in
      the state ([tk_ok], in [IncrState.ist_ok]), and a write patches it
      ([tk_patch], [tk_patch_ok]), so a page builds its fact without looking
      at the posts, also right after a write. Any other list is a [coll],
      kept with the rows it was built from and the proof that it is of
      them, and reused while the atom's rows are the same list (physically,
      in the extracted code: [SecondaryIndex.secondary_same]). Lists are only
      kept for a relation whose facts some rule enumerates ([tk_heads]).
    - The window ([tw_exec]). A scan of such a fact followed by [enumerate]
      of its list and guards bounding the position from below and above
      reads only the positions inside the bounds ([win_read]), none when
      the window starts past the list's end (the length is known), and the
      positions before the window are skipped without building their pairs.
      Which facts are such facts is checked per fact ([we_has]: the fact
      object the collect made, physically, in the extracted code).

    Both are exact equalities with the rule's ordinary output
    ([IdMap.plan_out_i]) on a map whose state relations hold the state's
    facts, with a cache that stands for that state ([topk_plan_out_eq]). The
    stratum loop here ([citick_go_topk]) therefore computes
    [IdMap.citick_go_id] exactly as [SecondaryTick.citick_go_secondary] does
    ([citick_go_topk_spec]), and calls it for programs without such a
    rule. *)
From Stdlib Require Import List String Bool ZArith Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Incr IncrProof Plan ReadPlan GridPlan IvmTick IdMap IncrMemo SecondaryOrder SecondaryIndex RecIndex SecondaryTick SparseIndex SecondaryPatch.
From OC Require AggMaint AggTick.
Import ListNotations.
Open Scope list_scope.

(** ** Plans, appended and split *)

Lemma tk_flat_map_flat_map : forall {A B C} (g : B -> list C) (f : A -> list B) (l : list A),
  flat_map g (flat_map f l) = flat_map (fun x => flat_map g (f x)) l.
Proof.
  intros A B C g f l. induction l as [|x l IH]; [reflexivity |]. cbn [flat_map]. rewrite flat_map_app, IH. reflexivity.
Qed.

Lemma rexec_app : forall p q sv, rexec (p ++ q) sv = flat_map (rexec q) (rexec p sv).
Proof.
  induction p as [|st p IH]; intros q sv.
  - cbn [app rexec flat_map]. rewrite app_nil_r. reflexivity.
  - destruct st as [r e k os | r e k os | c | c | c]; cbn [app rexec].
    + rewrite tk_flat_map_flat_map. apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (exec_cols os sv (snd f)); [apply IH | reflexivity].
    + destruct (existsb _ _); [reflexivity | apply IH].
    + destruct (ceval sv c); [apply IH | reflexivity].
    + destruct (ceval sv c) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
    + destruct (ceval sv c); [| reflexivity]. rewrite tk_flat_map_flat_map. apply flat_map_ext. intros w. apply IH.
Qed.

Fixpoint split_last {A} (l : list A) : option (list A * A) :=
  match l with
  | [] => None
  | x :: l' =>
      match l' with
      | [] => Some ([], x)
      | _ => match split_last l' with Some (p, y) => Some (x :: p, y) | None => None end
      end
  end.

Lemma split_last_ok : forall A (l : list A) p x, split_last l = Some (p, x) -> l = p ++ [x].
Proof.
  intros A. induction l as [|y l IH]; intros p x H; [discriminate |]. cbn [split_last] in H.
  destruct l as [|z l]; [injection H as <- <-; reflexivity |].
  destruct (split_last (z :: l)) as [[q w]|] eqn:E; [| discriminate]. injection H as <- <-.
  rewrite (IH q w eq_refl). reflexivity.
Qed.

(** ** Columns of an atom that does not read earlier slots *)

Fixpoint noslot (os : list colop) : bool :=
  match os with [] => true | OSlot _ :: _ => false | _ :: os' => noslot os' end.

Lemma exec_cols_noslot : forall os a sv vs, noslot os = true ->
  exec_cols os (a ++ sv) vs = option_map (fun x => x ++ sv) (exec_cols os a vs).
Proof.
  induction os as [|o os IH]; intros a sv vs H; destruct vs as [|v vs]; try reflexivity.
  destruct o as [|c|i|]; cbn [exec_cols noslot] in *; try discriminate.
  - apply IH, H.
  - destruct (value_eqb c v); [apply IH, H | reflexivity].
  - change (v :: a ++ sv) with ((v :: a) ++ sv). apply IH, H.
Qed.

Lemma exec_cols_nb : forall os a vs x, exec_cols os a vs = Some x -> List.length x = List.length a + grid_nbinds os.
Proof.
  unfold grid_nbinds. induction os as [|o os IH]; intros a vs x H; destruct vs as [|v vs]; try discriminate.
  - injection H as <-. cbn. lia.
  - destruct o as [|c|i|]; cbn [exec_cols filter] in *.
    + apply IH in H. exact H.
    + destruct (value_eqb c v); [apply IH in H; exact H | discriminate].
    + destruct (nth_error a i); [| discriminate]. destruct (value_eqb _ v); [apply IH in H; exact H | discriminate].
    + apply IH in H. cbn [List.length] in *. lia.
Qed.

(** The last column binds a new slot (it becomes slot 0). *)
Definition last_bind (os : list colop) : bool :=
  match split_last os with Some (_, OBind) => true | _ => false end.

Lemma exec_cols_last : forall os1 sv ks v sv', exec_cols (os1 ++ [OBind]) sv (ks ++ [v]) = Some sv' ->
  exists s, sv' = v :: s.
Proof.
  induction os1 as [|o os1 IH]; intros sv ks v sv' H.
  - destruct ks as [|k ks]; cbn [app exec_cols] in H.
    + injection H as <-. eauto.
    + destruct ks; discriminate.
  - destruct ks as [|k ks].
    + cbn [app] in H. destruct o as [|c|i|]; cbn [exec_cols] in H.
      * destruct os1; discriminate.
      * destruct (value_eqb c v); [destruct os1; discriminate | discriminate].
      * destruct (nth_error sv i); [destruct (value_eqb _ v); [destruct os1; discriminate | discriminate] | discriminate].
      * destruct os1; discriminate.
    + cbn [app] in H. destruct o as [|c|i|]; cbn [exec_cols] in H.
      * exact (IH _ _ _ _ H).
      * destruct (value_eqb c k); [exact (IH _ _ _ _ H) | discriminate].
      * destruct (nth_error sv i); [destruct (value_eqb _ k); [exact (IH _ _ _ _ H) | discriminate] | discriminate].
      * exact (IH _ _ _ _ H).
Qed.

Lemma last_bind_split : forall os, last_bind os = true -> exists os1, os = os1 ++ [OBind].
Proof.
  intros os H. unfold last_bind in H. destruct (split_last os) as [[os1 o]|] eqn:E; [| discriminate].
  destruct o; try discriminate. exists os1. apply split_last_ok, E.
Qed.

(** ** Expressions that read only the newest slots, or only older ones *)

Fixpoint inner_only (n : nat) (t : ctree) : bool :=
  match t with
  | CVar i => Nat.ltb i n
  | CNone | CConst _ | CNil => true
  | CUn _ a | CFst a | CSnd a | CInl a | CInr a => inner_only n a
  | CBin _ a b | CPair a b | CCons a b => inner_only n a && inner_only n b
  | CCase a l r => inner_only n a && inner_only (S n) l && inner_only (S n) r
  | CIf c a b => inner_only n c && inner_only n a && inner_only n b
  | CLet a b => inner_only n a && inner_only (S n) b
  | CFold l i b => inner_only n l && inner_only n i && inner_only (S (S n)) b
  end.

(** [teval]'s fold, as a function of its own. *)
Fixpoint tfold (sv : list value) (b : ctree) (vi v : value) : option value :=
  match v with
  | VNil => Some vi
  | VCons h t => match tfold sv b vi t with Some va => teval (h :: va :: sv) b | None => None end
  | _ => None
  end.

Lemma teval_fold : forall sv l i b, teval sv (CFold l i b) =
  match teval sv l, teval sv i with Some vl, Some vi => tfold sv b vi vl | _, _ => None end.
Proof.
  intros sv l i b. cbn [teval]. destruct (teval sv l) as [vl|]; [| reflexivity].
  destruct (teval sv i) as [vi|]; [| reflexivity].
  induction vl as [| | | | | | | | h IHh t IHt]; cbn [tfold]; try reflexivity.
  rewrite <- IHt. reflexivity.
Qed.

Lemma inner_only_eval : forall e n pre sv sv', inner_only n e = true -> List.length pre = n ->
  teval (pre ++ sv) e = teval (pre ++ sv') e.
Proof.
  induction e as [i | | v | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | a IHa | a IHa
                 | a IHa l IHl r IHr | c IHc a IHa b IHb | a IHa b IHb | | h IHh t IHt | l IHl i IHi b IHb];
    intros n pre sv sv' H N; cbn [inner_only] in H.
  - cbn [teval]. apply Nat.ltb_lt in H. rewrite !nth_error_app1 by lia. reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [teval]. rewrite (IHa n pre sv sv' H N). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. cbn [teval]. rewrite (IHa n pre sv sv' Ha N), (IHb n pre sv sv' Hb N). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. cbn [teval]. rewrite (IHa n pre sv sv' Ha N), (IHb n pre sv sv' Hb N). reflexivity.
  - cbn [teval]. rewrite (IHa n pre sv sv' H N). reflexivity.
  - cbn [teval]. rewrite (IHa n pre sv sv' H N). reflexivity.
  - cbn [teval]. rewrite (IHa n pre sv sv' H N). reflexivity.
  - cbn [teval]. rewrite (IHa n pre sv sv' H N). reflexivity.
  - apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Ha Hl]. cbn [teval].
    rewrite (IHa n pre sv sv' Ha N). destruct (teval (pre ++ sv') a) as [[|b|z|s|p q|w|w| |x y]|]; try reflexivity.
    + change (w :: pre ++ sv) with ((w :: pre) ++ sv). change (w :: pre ++ sv') with ((w :: pre) ++ sv').
      apply (IHl (S n)); [exact Hl | cbn; lia].
    + change (w :: pre ++ sv) with ((w :: pre) ++ sv). change (w :: pre ++ sv') with ((w :: pre) ++ sv').
      apply (IHr (S n)); [exact Hr | cbn; lia].
  - apply andb_true_iff in H as [H Hb]. apply andb_true_iff in H as [Hc Ha]. cbn [teval].
    rewrite (IHc n pre sv sv' Hc N), (IHa n pre sv sv' Ha N), (IHb n pre sv sv' Hb N). reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. cbn [teval]. rewrite (IHa n pre sv sv' Ha N).
    destruct (teval (pre ++ sv') a) as [w|]; [| reflexivity].
    change (w :: pre ++ sv) with ((w :: pre) ++ sv). change (w :: pre ++ sv') with ((w :: pre) ++ sv').
    apply (IHb (S n)); [exact Hb | cbn; lia].
  - reflexivity.
  - apply andb_true_iff in H as [Ha Hb]. cbn [teval]. rewrite (IHh n pre sv sv' Ha N), (IHt n pre sv sv' Hb N). reflexivity.
  - apply andb_true_iff in H as [H Hb]. apply andb_true_iff in H as [Hl Hi]. rewrite !teval_fold.
    rewrite (IHl n pre sv sv' Hl N), (IHi n pre sv sv' Hi N).
    destruct (teval (pre ++ sv') l) as [vl|]; [| reflexivity]. destruct (teval (pre ++ sv') i) as [vi|]; [| reflexivity].
    induction vl as [| | | | | | | | x IHx y IHy]; cbn [tfold]; try reflexivity.
    rewrite IHy. destruct (tfold (pre ++ sv') b vi y) as [va|]; [| reflexivity].
    change (x :: va :: pre ++ sv) with ((x :: va :: pre) ++ sv). change (x :: va :: pre ++ sv') with ((x :: va :: pre) ++ sv').
    apply (IHb (S (S n))); [exact Hb | cbn; lia].
Qed.

Fixpoint outer_args (n : nat) (es : list cexpr) : option (list ctree) :=
  match es with
  | [] => Some []
  | e :: es' => match grid_outer n (ce_t e), outer_args n es' with Some t, Some ts => Some (t :: ts) | _, _ => None end
  end.

Fixpoint tevals (sv : list value) (ts : list ctree) : option (list value) :=
  match ts with
  | [] => Some []
  | t :: ts' => match teval sv t, tevals sv ts' with Some v, Some vs => Some (v :: vs) | _, _ => None end
  end.

Lemma outer_args_ok : forall es n ts pre sv, outer_args n es = Some ts -> List.length pre = n ->
  ceval_list (pre ++ sv) es = tevals sv ts.
Proof.
  induction es as [|e es IH]; intros n ts pre sv H N; cbn [outer_args] in H.
  - injection H as <-. reflexivity.
  - destruct (grid_outer n (ce_t e)) as [t|] eqn:G; [| discriminate].
    destruct (outer_args n es) as [ts'|] eqn:G'; [| discriminate]. injection H as <-.
    cbn [ceval_list tevals]. rewrite ceval_t, (grid_outer_ok _ _ _ G pre sv N), (IH n ts' pre sv G' N). reflexivity.
Qed.

(** ** A collected list, certified for the rows it was built from *)

Definition inner_pres (r : rel) (os : list colop) (fs : db) : list (list value) :=
  flat_map (fun f => if String.eqb (fst f) r then
    match exec_cols os [] (snd f) with Some pre => [pre] | None => [] end else []) fs.

Definition inner_vals (r : rel) (os : list colop) (t : ctree) (fs : db) : list value :=
  flat_map (fun pre => match teval pre t with Some v => [v] | None => [] end) (inner_pres r os fs).

Definition inner_vals_c (r : rel) (os : list colop) (ce : cexpr) (fs : db) : list value :=
  flat_map (fun pre => match ceval pre ce with Some v => [v] | None => [] end) (inner_pres r os fs).

Lemma inner_vals_c_eq : forall r os ce fs, inner_vals_c r os ce fs = inner_vals r os (ce_t ce) fs.
Proof. intros r os ce fs. apply flat_map_ext. intros pre. rewrite ceval_t. reflexivity. Qed.

(** A number computed when it is first read (OCaml's [Lazy.t], as
    [Rules.drows]). *)
CoInductive dnat : Type := DNat : nat -> dnat.
Definition dforce (d : dnat) : nat := match d with DNat n => n end.

(** The length of a list value, counted in a loop. *)
Fixpoint vlen (acc : nat) (v : value) : nat := match v with VCons _ t => vlen (S acc) t | _ => acc end.

Lemma vlen_list : forall l acc, vlen acc (list_to_value l) = acc + List.length l.
Proof. induction l as [|x l IH]; intros acc; cbn [list_to_value vlen List.length]; [lia | rewrite IH; lia]. Qed.

Definition co_list_of (r : rel) (os : list colop) (t : ctree) (rows : db) : list value := canon (inner_vals r os t rows).

(** The value of the list [canon] of the values of [co_rows] (its list
    itself is not kept), its length, and whether the rows are sorted. *)
Record coll := mk_coll {
  co_rel : rel;
  co_os : list colop;
  co_t : ctree;
  co_rows : db;
  co_val : value;
  co_len : dnat;
  co_sorted : bool;
  co_ok : co_val = list_to_value (co_list_of co_rel co_os co_t co_rows);
  co_len_ok : dforce co_len = List.length (co_list_of co_rel co_os co_t co_rows);
  co_sorted_ok : co_sorted = true -> StronglySorted flt co_rows
}.

Definition co_list (c : coll) : list value := co_list_of (co_rel c) (co_os c) (co_t c) (co_rows c).

Lemma co_val_ok : forall c, co_val c = list_to_value (co_list c).
Proof. intros c. exact (co_ok c). Qed.

Lemma make_val_ok : forall r os ce fs,
  list_to_value (canon (inner_vals_c r os ce fs)) = list_to_value (co_list_of r os (ce_t ce) fs).
Proof. intros. unfold co_list_of. rewrite inner_vals_c_eq. reflexivity. Qed.

Lemma make_len_ok : forall r os ce fs,
  dforce (DNat (vlen 0 (list_to_value (canon (inner_vals_c r os ce fs))))) = List.length (co_list_of r os (ce_t ce) fs).
Proof. intros. cbn [dforce]. rewrite vlen_list. unfold co_list_of. rewrite inner_vals_c_eq. reflexivity. Qed.

Definition coll_make (r : rel) (os : list colop) (ce : cexpr) (fs : db) : coll :=
  let V := list_to_value (canon (inner_vals_c r os ce fs)) in
  mk_coll r os (ce_t ce) fs V (DNat (vlen 0 V)) (sorted_b fs) (make_val_ok r os ce fs) (make_len_ok r os ce fs)
    (sorted_b_sorted fs).

Lemma tk_elems_list : forall l, elems (list_to_value l) = l.
Proof. induction l as [|x l IH]; [reflexivity | cbn [list_to_value elems]; rewrite IH; reflexivity]. Qed.

(** A list value and its length: what a page reads of a kept list. *)
Record klist := mk_klist {
  kl_val : value;
  kl_len : dnat;
  kl_ok : kl_val = list_to_value (elems kl_val);
  kl_len_ok : dforce kl_len = List.length (elems kl_val)
}.

Definition kl_list (x : klist) : list value := elems (kl_val x).

Lemma kl_val_list : forall x, kl_val x = list_to_value (kl_list x).
Proof. intros x. exact (kl_ok x). Qed.

Lemma kl_len_list : forall x, dforce (kl_len x) = List.length (kl_list x).
Proof. intros x. exact (kl_len_ok x). Qed.

Lemma coll_kl_ok : forall c, co_val c = list_to_value (elems (co_val c)).
Proof. intros c. rewrite (co_val_ok c), tk_elems_list. reflexivity. Qed.

Lemma coll_kl_len : forall c, dforce (co_len c) = List.length (elems (co_val c)).
Proof. intros c. rewrite (co_val_ok c), tk_elems_list. exact (co_len_ok c). Qed.

Definition coll_kl (c : coll) : klist := mk_klist (co_val c) (co_len c) (coll_kl_ok c) (coll_kl_len c).

Lemma coll_kl_list : forall c, kl_list (coll_kl c) = co_list c.
Proof. intros c. unfold kl_list, coll_kl. cbn [kl_val]. rewrite (co_val_ok c). apply tk_elems_list. Qed.

(** The same list, for rows found equal to its own. *)
Definition coll_rows (c : coll) (fs : db) (E : fs = co_rows c) : coll :=
  mk_coll (co_rel c) (co_os c) (co_t c) fs (co_val c) (co_len c) (co_sorted c)
    (eq_ind_r (fun x => co_val c = list_to_value (co_list_of (co_rel c) (co_os c) (co_t c) x)) (co_ok c) E)
    (eq_ind_r (fun x => dforce (co_len c) = List.length (co_list_of (co_rel c) (co_os c) (co_t c) x)) (co_len_ok c) E)
    (eq_ind_r (fun x => co_sorted c = true -> StronglySorted flt x) (co_sorted_ok c) E).

Local Definition tk_unop_dec : forall a b : unop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Local Definition tk_binop_dec : forall a b : binop, {a = b} + {a <> b}.
Proof. decide equality. Defined.
Definition ctree_eq_dec : forall a b : ctree, {a = b} + {a <> b}.
Proof. decide equality; auto using Nat.eq_dec, value_eq_dec, tk_unop_dec, tk_binop_dec. Defined.
Definition ctree_eqb (a b : ctree) : bool := if ctree_eq_dec a b then true else false.
Lemma ctree_eqb_eq : forall a b, ctree_eqb a b = true -> a = b.
Proof. intros a b H. unfold ctree_eqb in H. destruct (ctree_eq_dec a b); [exact e | discriminate]. Qed.

Definition coll_key (r : rel) (os : list colop) (t : ctree) (c : coll) : bool :=
  String.eqb (co_rel c) r && colops_eqb (co_os c) os && ctree_eqb (co_t c) t.

Lemma coll_key_ok : forall r os t c, coll_key r os t c = true -> co_rel c = r /\ co_os c = os /\ co_t c = t.
Proof.
  intros r os t c H. unfold coll_key in H. apply andb_true_iff in H as [H Ht]. apply andb_true_iff in H as [Hr Ho].
  apply String.eqb_eq in Hr. apply colops_eqb_eq in Ho. apply ctree_eqb_eq in Ht. auto.
Qed.

(** A kept list, computed when it is first read ([Lazy.t], as
    [Rules.drows]): a write's patch ([tk_patch]) is paid by the next read,
    not by the write. *)
CoInductive dcoll : Type := DColl : coll -> dcoll.
Definition dc_force (d : dcoll) : coll := match d with DColl c => c end.

(** A kept list with its relation and how many writes it waits to follow. *)
Definition centry := (rel * nat * dcoll)%type.

Definition centry_key (r : rel) (os : list colop) (t : ctree) (e : centry) : bool :=
  String.eqb (fst (fst e)) r && coll_key r os t (dc_force (snd e)).

(** At most four lists are kept. *)
Definition coll_store (r : rel) (os : list colop) (t : ctree) (c : coll) (cs : list centry) : list centry :=
  (r, 0, DColl c) :: firstn 3 (filter (fun e => negb (centry_key r os t e)) cs).

Definition coll_obtain (r : rel) (os : list colop) (ce : cexpr) (fs : db) (cs : list centry) : coll * list centry :=
  match find (centry_key r os (ce_t ce)) cs with
  | Some e =>
      let c := dc_force (snd e) in
      match bool_dec (secondary_same fs (co_rows c)) true with
      | left E => let c' := coll_rows c fs (secondary_same_eq _ _ E) in (c', coll_store r os (ce_t ce) c' cs)
      | right _ => let c' := coll_make r os ce fs in (c', coll_store r os (ce_t ce) c' cs)
      end
  | None => let c' := coll_make r os ce fs in (c', coll_store r os (ce_t ce) c' cs)
  end.

Lemma coll_obtain_ok : forall r os ce fs cs,
  co_list (fst (coll_obtain r os ce fs cs)) = canon (inner_vals r os (ce_t ce) fs).
Proof.
  intros r os ce fs cs. unfold coll_obtain.
  destruct (find (centry_key r os (ce_t ce)) cs) as [e|] eqn:F.
  - cbv zeta. destruct (bool_dec _ true) as [E|E]; cbn [fst].
    + apply find_some in F as [_ K]. unfold centry_key in K. apply andb_true_iff in K as [_ K].
      destruct (coll_key_ok _ _ _ _ K) as [Hr [Ho Ht]].
      unfold coll_rows, co_list. cbn [co_rel co_os co_t co_rows]. rewrite Hr, Ho, Ht. reflexivity.
    + reflexivity.
  - reflexivity.
Qed.

(** ** When the value determines the row *)

Fixpoint noskip (os : list colop) : bool :=
  match os with [] => true | OSkip :: _ => false | _ :: os' => noskip os' end.

(** How to read slot [i] back from the value of [t]. *)
Fixpoint recov (t : ctree) (i : nat) : option (value -> option value) :=
  match t with
  | CVar j => if Nat.eqb i j then Some (fun y => Some y) else None
  | CPair a b =>
      match recov a i with
      | Some g => Some (fun y => match y with VPair ya _ => g ya | _ => None end)
      | None =>
          match recov b i with
          | Some g => Some (fun y => match y with VPair _ yb => g yb | _ => None end)
          | None => None
          end
      end
  | CBin OSub (CConst (VInt c)) a =>
      match recov a i with
      | Some g => Some (fun y => match y with VInt z => g (VInt (c - z)) | _ => None end)
      | None => None
      end
  | _ => None
  end.

Lemma recov_ok : forall t i g pre y, recov t i = Some g -> teval pre t = Some y -> g y = nth_error pre i.
Proof.
  induction t as [j | | v | o a IHa | o a IHa b IHb | a IHa b IHb | a IHa | a IHa | a IHa | a IHa
                 | a IHa l IHl r IHr | c IHc a IHa b IHb | a IHa b IHb | | h IHh t IHt | l IHl i' IHi b IHb];
    intros i g pre y R E; cbn [recov] in R; try discriminate.
  - destruct (Nat.eqb i j) eqn:Q; [| discriminate]. injection R as <-. apply Nat.eqb_eq in Q. subst. exact (eq_sym E).
  - destruct o; try discriminate. destruct a as [| | c0 | | | | | | | | | | | | |]; try discriminate.
    destruct c0 as [| | z | | | | | |]; try discriminate.
    destruct (recov b i) as [g'|] eqn:Rb; [| discriminate]. injection R as <-.
    cbn [teval] in E. destruct (teval pre b) as [vb|] eqn:Eb; [| discriminate].
    destruct vb as [| | z' | | | | | |]; try discriminate. cbn [eval_binop] in E. injection E as <-.
    replace (z - (z - z'))%Z with z' by lia. exact (IHb i g' pre (VInt z') Rb Eb).
  - cbn [teval] in E. destruct (teval pre a) as [va|] eqn:Ea; [| discriminate].
    destruct (teval pre b) as [vb|] eqn:Eb; [| discriminate]. injection E as <-.
    destruct (recov a i) as [g'|] eqn:Ra.
    + injection R as <-. exact (IHa i g' pre va Ra Ea).
    + destruct (recov b i) as [g'|] eqn:Rb; [| discriminate]. injection R as <-. exact (IHb i g' pre vb Rb Eb).
Qed.

Definition inj_ok (os : list colop) (t : ctree) : bool :=
  noslot os && noskip os && forallb (fun i => match recov t i with Some _ => true | None => false end) (seq 0 (grid_nbinds os)).

Lemma exec_cols_split : forall os a vs x, noslot os = true -> exec_cols os a vs = Some x ->
  exists pre, x = pre ++ a /\ List.length pre = grid_nbinds os.
Proof.
  intros os a vs x N E. rewrite <- (app_nil_l a), (exec_cols_noslot os [] a vs N) in E.
  destruct (exec_cols os [] vs) as [pre|] eqn:P; [| discriminate]. injection E as <-.
  exists pre. split; [reflexivity |]. apply exec_cols_nb in P. exact P.
Qed.

Lemma exec_cols_inj : forall os a vs1 vs2 x, noslot os = true -> noskip os = true ->
  exec_cols os a vs1 = Some x -> exec_cols os a vs2 = Some x -> vs1 = vs2.
Proof.
  induction os as [|o os IH]; intros a vs1 vs2 x N K E1 E2.
  - destruct vs1, vs2; cbn [exec_cols] in E1, E2; try discriminate; reflexivity.
  - destruct vs1 as [|v1 r1]; [discriminate |]. destruct vs2 as [|v2 r2]; [discriminate |].
    destruct o as [|c|i|]; cbn [exec_cols noslot noskip] in *; try discriminate.
    + destruct (value_eqb c v1) eqn:C1; [| discriminate]. destruct (value_eqb c v2) eqn:C2; [| discriminate].
      apply value_eqb_eq in C1, C2. subst. f_equal. exact (IH a r1 r2 x N K E1 E2).
    + destruct (exec_cols_split os _ _ _ N E1) as [p1 [X1 L1]]. destruct (exec_cols_split os _ _ _ N E2) as [p2 [X2 L2]].
      assert (V : v1 = v2).
      { assert (Q : nth_error x (List.length p1) = Some v1) by (rewrite X1, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        assert (Q' : nth_error x (List.length p2) = Some v2) by (rewrite X2, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        rewrite L1 in Q. rewrite L2 in Q'. rewrite Q in Q'. injection Q' as Q'. exact Q'. }
      subst v2. f_equal. exact (IH (v1 :: a) r1 r2 x N K E1 E2).
Qed.

Lemma inner_inj : forall r os t f g pf pg y, inj_ok os t = true ->
  String.eqb (fst f) r = true -> String.eqb (fst g) r = true ->
  exec_cols os [] (snd f) = Some pf -> exec_cols os [] (snd g) = Some pg ->
  teval pf t = Some y -> teval pg t = Some y -> f = g.
Proof.
  intros r os t [rf vf] [rg vg] pf pg y H Rf Rg Ef Eg Tf Tg. cbn [fst snd] in *.
  unfold inj_ok in H. apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Hn Hk].
  apply String.eqb_eq in Rf, Rg. subst rf rg.
  assert (Lf : List.length pf = grid_nbinds os) by (apply exec_cols_nb in Ef; exact Ef).
  assert (Lg : List.length pg = grid_nbinds os) by (apply exec_cols_nb in Eg; exact Eg).
  assert (P : pf = pg).
  { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i (grid_nbinds os)) as [Lt | Ge].
    - rewrite forallb_forall in Hr. specialize (Hr i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l i) Lt))).
      destruct (recov t i) as [gi|] eqn:Ri; [| discriminate].
      rewrite <- (recov_ok t i gi pf y Ri Tf), <- (recov_ok t i gi pg y Ri Tg). reflexivity.
    - rewrite (proj2 (nth_error_None pf i)) by lia. rewrite (proj2 (nth_error_None pg i)) by lia. reflexivity. }
  subst pg. f_equal. exact (exec_cols_inj os [] vf vg pf Hn Hk Ef Eg).
Qed.

Lemma inner_vals_in : forall r os t X y, In y (inner_vals r os t X) <->
  exists f pre, In f X /\ String.eqb (fst f) r = true /\ exec_cols os [] (snd f) = Some pre /\ teval pre t = Some y.
Proof.
  intros r os t X y. unfold inner_vals, inner_pres. rewrite in_flat_map. split.
  - intros [pre [Ip Iy]]. apply in_flat_map in Ip as [f [If Ip]].
    destruct (String.eqb (fst f) r) eqn:R; [| destruct Ip].
    destruct (exec_cols os [] (snd f)) as [p|] eqn:X1; [| destruct Ip]. destruct Ip as [-> | []].
    destruct (teval pre t) as [v|] eqn:T; [| destruct Iy]. destruct Iy as [<- | []].
    exists f, pre. auto.
  - intros [f [pre [If [R [X1 T]]]]]. exists pre. split.
    + apply in_flat_map. exists f. split; [exact If |]. cbv beta.
      change (In pre (if String.eqb (fst f) r then match exec_cols os [] (snd f) with Some p => [p] | None => [] end else [])). rewrite R, X1.
      left. reflexivity.
    + rewrite T. left. reflexivity.
Qed.

(** ** The collect, from a kept list *)

Definition entry_rows (e : option rentry) : db := match e with Some (d, _) => rows_force d | None => [] end.

(** A fact the collect made, of the list of [we_co]. *)
Record wentry := mk_wentry {
  we_rel : rel;
  we_rows : db;
  we_co : klist;
  we_ok : forall f, In f we_rows -> exists ks, f = (we_rel, ks ++ [kl_val we_co])
}.

Lemma wentry_one_ok : forall (h : rel) (k0 : list value) (x : klist) (f : fact), In f [(h, k0 ++ [kl_val x])] -> exists ks, f = (h, ks ++ [kl_val x]).
Proof. intros h k0 x f [E | []]. exists k0. symmetry. exact E. Qed.

Definition wentry_one (h : rel) (k0 : list value) (x : klist) : db * wentry :=
  let fs := [(h, k0 ++ [kl_val x])] in (fs, mk_wentry h fs x (wentry_one_ok h k0 x)).

Definition we_has (W : wentry) (f : fact) : bool :=
  existsb (fun g => match fact_cmp f g with Eq => true | _ => false end) (we_rows W).

Lemma we_has_ok : forall W f, we_has W f = true -> exists ks, f = (we_rel W, ks ++ [kl_val (we_co W)]).
Proof.
  intros W f H. unfold we_has in H. apply existsb_exists in H as [g [I E]].
  destruct (fact_cmp f g) eqn:C; try discriminate. apply fact_cmp_eq in C. subst g. exact (we_ok W f I).
Qed.

(** *** A kept list of a state relation

    A relation of the state ([AggTick.nh_of]: the next rules define it, no
    stratum does) keeps its list without its rows: the carried state says
    that the list is of the relation's facts in the state ([ss_ok], kept in
    [IncrState.ist_ok]), so a page reads the list without listing or
    comparing the rows, also right after a write, which patches the list
    ([sc_follow]). Such a list is kept only when its value determines the
    row ([inj_ok]), so that a write can patch it; other lists are kept with
    their rows ([coll]), and checked against them. *)
Record scoll := mk_scoll { sc_rel : rel; sc_os : list colop; sc_t : ctree; sc_kl : klist }.

(** Computed when first read ([Lazy.t], as [dcoll]). *)
CoInductive dscoll : Type := DScoll : scoll -> dscoll.
Definition ds_force (d : dscoll) : scoll := match d with DScoll c => c end.

(** A kept list with its relation and how many writes it waits to follow. *)
Definition sentry := (rel * nat * dscoll)%type.

Definition skey (r : rel) (os : list colop) (t : ctree) (e : sentry) : bool :=
  String.eqb (fst (fst e)) r && colops_eqb (sc_os (ds_force (snd e))) os && ctree_eqb (sc_t (ds_force (snd e))) t.

Lemma skey_ok : forall r os t e, skey r os t e = true ->
  fst (fst e) = r /\ sc_os (ds_force (snd e)) = os /\ sc_t (ds_force (snd e)) = t.
Proof.
  intros r os t e H. unfold skey in H. apply andb_true_iff in H as [H Ht]. apply andb_true_iff in H as [Hr Ho].
  apply String.eqb_eq in Hr. apply colops_eqb_eq in Ho. apply ctree_eqb_eq in Ht. auto.
Qed.

(** At most four lists are kept. *)
Definition sc_store (r : rel) (os : list colop) (t : ctree) (sc : scoll) (ss : list sentry) : list sentry :=
  (r, 0, DScoll sc) :: firstn 3 (filter (fun e => negb (skey r os t e)) ss).

Lemma make_kl_ok : forall r os ce fs, let V := list_to_value (canon (inner_vals_c r os ce fs)) in V = list_to_value (elems V).
Proof. intros r os ce fs. cbv zeta. rewrite tk_elems_list. reflexivity. Qed.

Lemma make_kl_len : forall r os ce fs, let V := list_to_value (canon (inner_vals_c r os ce fs)) in
  dforce (DNat (vlen 0 V)) = List.length (elems V).
Proof. intros r os ce fs. cbv zeta. cbn [dforce]. rewrite vlen_list, tk_elems_list. reflexivity. Qed.

Definition scoll_make (r : rel) (os : list colop) (ce : cexpr) (fs : db) : scoll :=
  let V := list_to_value (canon (inner_vals_c r os ce fs)) in
  mk_scoll r os (ce_t ce) (mk_klist V (DNat (vlen 0 V)) (make_kl_ok r os ce fs) (make_kl_len r os ce fs)).

(** The kept list, or one built from the scanned entry's rows (listed only
    then) when its value determines the row; none otherwise. *)
Definition scoll_obtain (r : rel) (os : list colop) (ce : cexpr) (e : option rentry) (ss : list sentry)
  : option (scoll * list sentry) :=
  match find (skey r os (ce_t ce)) ss with
  | Some x => let sc := ds_force (snd x) in Some (sc, sc_store r os (ce_t ce) sc ss)
  | None =>
      if inj_ok os (ce_t ce) then
        let sc := scoll_make r os ce (entry_rows e) in Some (sc, sc_store r os (ce_t ce) sc ss)
      else None
  end.

(** Every kept list of a state relation is of its facts in the state [s],
    and its value determines the row. *)
Definition ss_ok (ss : list sentry) (s : db) : Prop :=
  forall e, In e ss ->
    fst (fst e) = sc_rel (ds_force (snd e)) /\ inj_ok (sc_os (ds_force (snd e))) (sc_t (ds_force (snd e))) = true /\
    kl_list (sc_kl (ds_force (snd e))) = canon (inner_vals (sc_rel (ds_force (snd e))) (sc_os (ds_force (snd e))) (sc_t (ds_force (snd e))) s).

Lemma ss_ok_nil : forall s, ss_ok [] s.
Proof. intros s e []. Qed.

Lemma inner_vals_same : forall r os t X Y, (forall f, fst f = r -> (In f X <-> In f Y)) ->
  canon (inner_vals r os t X) = canon (inner_vals r os t Y).
Proof.
  intros r os t X Y H. apply canon_ext. intros y. rewrite !inner_vals_in. split.
  - intros [f [pre [If [R [Xf T]]]]]. exists f, pre. split; [| auto]. apply (H f (proj1 (String.eqb_eq _ _) R)), If.
  - intros [f [pre [If [R [Xf T]]]]]. exists f, pre. split; [| auto]. apply (H f (proj1 (String.eqb_eq _ _) R)), If.
Qed.

Lemma in_firstn_tk : forall {A} n (l : list A) x, In x (firstn n l) -> In x l.
Proof. intros A n l x H. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact H. Qed.

Lemma sc_store_ok : forall r os t sc ss s, ss_ok ss s -> sc_rel sc = r -> inj_ok (sc_os sc) (sc_t sc) = true ->
  kl_list (sc_kl sc) = canon (inner_vals r (sc_os sc) (sc_t sc) s) -> ss_ok (sc_store r os t sc ss) s.
Proof.
  intros r os t sc ss s H Er Hi Hl e [<- | I].
  - cbn [fst snd ds_force]. rewrite Er. auto.
  - apply in_firstn_tk, filter_In in I as [I _]. exact (H e I).
Qed.

Lemma scoll_obtain_ok : forall r os ce e ss s sc ss', ss_ok ss s ->
  (forall f, In f (entry_rows e) <-> In f s /\ fst f = r) ->
  scoll_obtain r os ce e ss = Some (sc, ss') ->
  kl_list (sc_kl sc) = canon (inner_vals r os (ce_t ce) (entry_rows e)) /\ ss_ok ss' s.
Proof.
  intros r os ce e ss s sc ss' H A E.
  assert (Hs : canon (inner_vals r os (ce_t ce) s) = canon (inner_vals r os (ce_t ce) (entry_rows e))).
  { apply inner_vals_same. intros f Ef. rewrite A. tauto. }
  unfold scoll_obtain in E. destruct (find (skey r os (ce_t ce)) ss) as [x|] eqn:F.
  - injection E as <- <-. apply find_some in F as [Ix K]. destruct (skey_ok _ _ _ _ K) as [Er [Eo Et]].
    destruct (H x Ix) as [Er' [Hi' Hl]]. rewrite Er in Er'. rewrite <- Er', Eo, Et in Hl.
    split; [rewrite Hl; exact Hs |]. apply sc_store_ok; [exact H | symmetry; exact Er' | exact Hi' | rewrite Eo, Et; exact Hl].
  - destruct (inj_ok os (ce_t ce)) eqn:Hi; [| discriminate]. injection E as <- <-.
    assert (L : kl_list (sc_kl (scoll_make r os ce (entry_rows e))) = canon (inner_vals r os (ce_t ce) (entry_rows e))).
    { unfold scoll_make, kl_list. cbn [sc_kl kl_val]. rewrite tk_elems_list, inner_vals_c_eq. reflexivity. }
    split; [exact L |]. apply sc_store_ok; [exact H | reflexivity | exact Hi | cbn [sc_os sc_t]; rewrite L; symmetry; exact Hs].
Qed.

(** *** The collect *)

(** The collect's fact, from the list [x] of the last atom's values. *)
Definition collect_out (h : rel) (outer : list rstep) (ts : list ctree) (x : klist) : option (db * option wentry) :=
  match kl_val x with
  | VNil => Some ([], None)
  | _ =>
      let K := flat_map (fun o => match tevals o ts with Some k => [k] | None => [] end) (grid_rexec outer []) in
      match K with
      | [] => Some ([], None)
      | k0 :: _ =>
          if forallb (fun k => vals_eqb k k0) K then
            let (out, W) := wentry_one h k0 x in Some (out, Some W)
          else None
      end
  end.

(** The kept lists of state relations ([nh]) are of their facts in the
    state; any other list is checked against the scanned rows. *)
Definition collect_fast (nh : list rel) (cs : list centry) (ss : list sentry) (heads : list rel) (pr : prule) (rp : list rstep)
  : option (db * list centry * list sentry * option wentry) :=
  match pr_agg pr with
  | Some ce =>
      if mem (pr_head pr) heads then
        match split_last rp with
        | Some (outer, RScan r e KNone os) =>
            if noslot os && inner_only (grid_nbinds os) (ce_t ce) then
              match outer_args (grid_nbinds os) (pr_args pr) with
              | Some ts =>
                  if rp_empty rp then Some ([], cs, ss, None) else
                  match (if mem r nh then scoll_obtain r os ce e ss else None) with
                  | Some (sc, ss') =>
                      match collect_out (pr_head pr) outer ts (sc_kl sc) with
                      | Some (out, w) => Some (out, cs, ss', w)
                      | None => None
                      end
                  | None =>
                      let (c, cs') := coll_obtain r os ce (entry_rows e) cs in
                      match collect_out (pr_head pr) outer ts (coll_kl c) with
                      | Some (out, w) => Some (out, cs', ss, w)
                      | None => None
                      end
                  end
              | None => None
              end
            else None
        | _ => None
        end
      else None
  | None => None
  end.

Lemma inner_scan : forall r e os o, noslot os = true ->
  rexec [RScan r e KNone os] o =
  map (fun pre => pre ++ o) (inner_pres r os (entry_rows e)).
Proof.
  intros r e os o H. cbn [rexec]. unfold ecands, entry_rows. cbn [kval]. unfold inner_pres. rewrite map_flat_map.
  apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
  rewrite <- (app_nil_l o) at 1. rewrite (exec_cols_noslot os [] o (snd f) H).
  destruct (exec_cols os [] (snd f)); reflexivity.
Qed.

Lemma pairs_split : forall r os t ts fs (O : list (list value)) (args : list cexpr) ce,
  noslot os = true -> inner_only (grid_nbinds os) t = true -> ce_t ce = t ->
  outer_args (grid_nbinds os) args = Some ts ->
  flat_map (fun sv => match ceval_list sv args, ceval sv ce with Some k, Some v => [(k, v)] | _, _ => [] end)
    (flat_map (fun o => map (fun pre => pre ++ o) (inner_pres r os fs)) O) =
  flat_map (fun k => map (fun v => (k, v)) (inner_vals r os t fs))
    (flat_map (fun o => match tevals o ts with Some k => [k] | None => [] end) O).
Proof.
  intros r os t ts fs O args ce Hn Hi Ht Ha. rewrite !tk_flat_map_flat_map. apply flat_map_ext. intros o.
  rewrite flat_map_map.
  assert (L : forall pre, In pre (inner_pres r os fs) -> List.length pre = grid_nbinds os).
  { intros pre I. unfold inner_pres in I. apply in_flat_map in I as [f [_ I]].
    destruct (String.eqb (fst f) r); [| destruct I].
    destruct (exec_cols os [] (snd f)) as [x|] eqn:E; [| destruct I]. destruct I as [<- | []].
    apply exec_cols_nb in E. exact E. }
  rewrite (flat_map_ext_in _ (fun pre => match tevals o ts, teval pre t with Some k, Some v => [(k, v)] | _, _ => [] end))
    by (intros pre I; rewrite (outer_args_ok args _ ts pre o Ha (L pre I)), ceval_t, Ht,
          (inner_only_eval t _ pre o [] Hi (L pre I)), app_nil_r; reflexivity).
  destruct (tevals o ts) as [k|]; cbn [flat_map].
  - rewrite app_nil_r. unfold inner_vals. rewrite map_flat_map. apply flat_map_ext. intros pre.
    destruct (teval pre t); reflexivity.
  - apply flat_map_nil_in. intros pre _. reflexivity.
Qed.

Lemma forallb_pairs : forall (V : list value) K k0, V <> [] ->
  forallb (fun kv : list value * value => vals_eqb (fst kv) k0) (flat_map (fun k => map (fun v => (k, v)) V) K) =
  forallb (fun k => vals_eqb k k0) K.
Proof.
  assert (C : forall (b : bool) (l : list value), l <> [] -> forallb (fun _ => b) l = b).
  { intros b l NL. destruct l as [|x l]; [contradiction |]. cbn [forallb]. destruct b; [| reflexivity].
    cbn [andb]. clear. induction l as [|x l IH]; [reflexivity | cbn [forallb andb]; exact IH]. }
  assert (Mp : forall (f : list value * value -> bool) (g : value -> list value * value) (l : list value),
            forallb f (map g l) = forallb (fun x => f (g x)) l).
  { intros f g l. induction l as [|x l IH]; [reflexivity | cbn [map forallb]; rewrite IH; reflexivity]. }
  intros V K k0 NV. induction K as [|k K IH]; [reflexivity |]. cbn [flat_map]. rewrite forallb_app, IH. cbn [forallb].
  f_equal. rewrite Mp. cbn [fst]. apply C, NV.
Qed.

Lemma snd_pairs_in : forall (V : list value) K w, K <> [] ->
  (In w (map (@snd (list value) value) (flat_map (fun k => map (fun v => (k, v)) V) K)) <-> In w V).
Proof.
  intros V K w NK. rewrite map_flat_map. rewrite in_flat_map. split.
  - intros [k [_ I]]. rewrite map_map in I. cbn [snd] in I. rewrite map_id in I. exact I.
  - intros I. destruct K as [|k K]; [contradiction |]. exists k. split; [left; reflexivity |].
    rewrite map_map. cbn [snd]. rewrite map_id. exact I.
Qed.


Lemma agg_one : forall h (V : list value) k0 K', V <> [] -> forallb (fun k => vals_eqb k k0) (k0 :: K') = true ->
  apply_agg_ps h (flat_map (fun k => map (fun v => (k, v)) V) (k0 :: K')) = [(h, k0 ++ [list_to_value (canon V)])].
Proof.
  intros h V k0 K' NV Hall. rewrite <- (forallb_pairs V (k0 :: K') k0 NV) in Hall.
  destruct V as [|v V']; [contradiction |].
  unfold apply_agg_ps. cbn [flat_map map app] in Hall |- *. rewrite Hall.
  do 5 f_equal. apply canon_ext. intros x. apply (snd_pairs_in (v :: V') (k0 :: K') x). discriminate.
Qed.

Lemma collect_out_eq : forall h outer ts x V out w, kl_list x = canon V ->
  collect_out h outer ts x = Some (out, w) ->
  out = apply_agg_ps h (flat_map (fun k => map (fun v => (k, v)) V)
          (flat_map (fun o => match tevals o ts with Some k => [k] | None => [] end) (rexec outer []))).
Proof.
  intros h outer ts x V out w Hl H. unfold collect_out in H. cbv zeta in H. rewrite grid_rexec_eq in H.
  assert (Hv : kl_val x = list_to_value (canon V)) by (rewrite (kl_val_list x), Hl; reflexivity).
  assert (V0 : kl_val x = VNil -> V = []).
  { intros E. rewrite Hv in E. destruct V as [|v V]; [reflexivity |]. exfalso.
    assert (I : In v (canon (v :: V))) by (apply canon_in; left; reflexivity).
    destruct (canon (v :: V)); [destruct I | discriminate]. }
  assert (NV : kl_val x <> VNil -> V <> []) by (intros N E; apply N; rewrite Hv, E; reflexivity).
  remember (flat_map (fun o => match tevals o ts with Some k => [k] | None => [] end) (rexec outer [])) as K eqn:EK.
  remember (kl_val x) as cv eqn:Ecv.
  destruct cv as [| | | | | | | | a b].
  8: { injection H as <- _. rewrite (V0 eq_refl).
       symmetry. replace (flat_map (fun k => map (fun v => (k, v)) (@nil value)) K) with (@nil (list value * value))
         by (symmetry; apply flat_map_nil_in; reflexivity). reflexivity. }
  all: assert (NV' : V <> []) by (apply NV; discriminate);
    destruct K as [|k0 K']; [injection H as <- _; reflexivity |];
    destruct (forallb (fun k => vals_eqb k k0) (k0 :: K')) eqn:Hall; [| discriminate];
    unfold wentry_one in H; injection H as <- _; rewrite (agg_one _ V k0 K' NV' Hall), <- Ecv, Hv; reflexivity.
Qed.

(** The scanned entries of the state relations [nh] hold their facts in
    the state [s]. *)
Definition scans_ag (nh : list rel) (rp : list rstep) (s : db) : Prop :=
  forall r e k os, In (RScan r e k os) rp -> In r nh -> forall f, In f (entry_rows e) <-> In f s /\ fst f = r.

Theorem collect_fast_eq : forall nh cs ss heads pr rp out cs' ss' w s, ss_ok ss s -> scans_ag nh rp s ->
  collect_fast nh cs ss heads pr rp = Some (out, cs', ss', w) ->
  out = (if rp_empty rp then [] else heads_out pr (grid_rexec rp [])) /\ ss_ok ss' s.
Proof.
  intros nh cs ss heads pr rp out cs' ss' w s Hss Hag H. unfold collect_fast in H.
  destruct (pr_agg pr) as [ce|] eqn:Eagg; [| discriminate].
  destruct (mem (pr_head pr) heads); [| discriminate].
  destruct (split_last rp) as [[outer [r e k os| | | |]]|] eqn:Es; try discriminate.
  destruct k; try discriminate.
  destruct (noslot os && inner_only (grid_nbinds os) (ce_t ce)) eqn:Ec; [| discriminate].
  apply andb_true_iff in Ec as [Hn Hi].
  destruct (outer_args (grid_nbinds os) (pr_args pr)) as [ts|] eqn:Ea; [| discriminate].
  destruct (rp_empty rp) eqn:Ee.
  { injection H as Eo _ Ess _. subst out ss'. split; [reflexivity | exact Hss]. }
  apply split_last_ok in Es. subst rp.
  assert (G : forall x, kl_list x = canon (inner_vals r os (ce_t ce) (entry_rows e)) ->
    forall o w0, collect_out (pr_head pr) outer ts x = Some (o, w0) ->
    o = heads_out pr (grid_rexec (outer ++ [RScan r e KNone os]) [])).
  { intros x Hl o w0 Hc. rewrite (collect_out_eq _ _ _ x _ o w0 Hl Hc).
    unfold heads_out. rewrite Eagg, grid_rexec_eq, rexec_app.
    rewrite (flat_map_ext _ _ (fun o => inner_scan r e os o Hn)).
    rewrite (pairs_split r os (ce_t ce) ts (entry_rows e) _ (pr_args pr) ce Hn Hi eq_refl Ea). reflexivity. }
  destruct (mem r nh) eqn:Bn; [destruct (scoll_obtain r os ce e ss) as [[sc ss1]|] eqn:Bs |].
  1: { apply mem_In in Bn.
    assert (A : forall f, In f (entry_rows e) <-> In f s /\ fst f = r)
      by (apply (Hag r e KNone os); [apply in_or_app; right; left; reflexivity | exact Bn]).
    destruct (scoll_obtain_ok r os ce e ss s sc ss1 Hss A Bs) as [Hl Hs'].
    destruct (collect_out (pr_head pr) outer ts (sc_kl sc)) as [[o w0]|] eqn:Ec; [| discriminate].
    injection H as Eo _ Ess _. subst out ss'. split; [exact (G _ Hl o w0 Ec) | exact Hs']. }
  all: pose proof (coll_obtain_ok r os ce (entry_rows e) cs) as Ho;
    destruct (coll_obtain r os ce (entry_rows e) cs) as [c cs1]; cbn [fst] in Ho;
    destruct (collect_out (pr_head pr) outer ts (coll_kl c)) as [[o w0]|] eqn:Ec; [| discriminate];
    injection H as Eo _ Ess _; subst out ss'; split; [| exact Hss];
    apply (G (coll_kl c)) with (w0 := w0); [rewrite coll_kl_list; exact Ho | exact Ec].
Qed.

(** ** The window of an enumerated list *)

Fixpoint enum_from (k : Z) (l : list value) : list value :=
  match l with [] => [] | x :: l' => VPair (VInt k) x :: enum_from (k + 1) l' end.

(** [enumerate] of the list at slot 0, as [Elab] writes it: its length, then
    a fold from the last element that numbers them. *)
Definition count_body : ctree := CBin OAdd (CVar 1) (CConst (VInt 1)).
Definition pairs_body : ctree :=
  CPair (CBin OSub (CFst (CVar 1)) (CConst (VInt 1))) (CCons (CPair (CFst (CVar 1)) (CVar 0)) (CSnd (CVar 1))).
Definition enum_tree : ctree :=
  CLet (CFold (CVar 0) (CConst (VInt 0)) count_body)
       (CSnd (CFold (CVar 1) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil) pairs_body)).

Lemma count_fold : forall l sv, tfold sv count_body (VInt 0) (list_to_value l) = Some (VInt (Z.of_nat (List.length l))).
Proof.
  induction l as [|x l IH]; intros sv; [reflexivity |]. cbn [list_to_value tfold]. rewrite IH.
  unfold count_body. cbn [teval nth_error eval_binop List.length]. f_equal. f_equal. lia.
Qed.

Lemma pairs_fold : forall l sv n, tfold sv pairs_body (VPair (VInt (n - 1)) VNil) (list_to_value l) =
  Some (VPair (VInt (n - 1 - Z.of_nat (List.length l))) (list_to_value (enum_from (n - Z.of_nat (List.length l)) l))).
Proof.
  induction l as [|x l IH]; intros sv n.
  - cbn [tfold list_to_value enum_from List.length Z.of_nat]. rewrite !Z.sub_0_r. reflexivity.
  - cbn [list_to_value tfold]. rewrite IH. unfold pairs_body. cbn [teval nth_error eval_binop].
    cbn [List.length enum_from list_to_value].
    replace (n - Z.of_nat (S (List.length l)))%Z with (n - 1 - Z.of_nat (List.length l))%Z by lia.
    replace (n - 1 - Z.of_nat (List.length l) + 1)%Z with (n - Z.of_nat (List.length l))%Z by lia.
    replace (n - 1 - Z.of_nat (S (List.length l)))%Z with (n - 1 - Z.of_nat (List.length l) - 1)%Z by lia.
    reflexivity.
Qed.

Lemma enum_tree_eval : forall l sv, teval (list_to_value l :: sv) enum_tree = Some (list_to_value (enum_from 0 l)).
Proof.
  intros l sv. unfold enum_tree.
  change (teval (list_to_value l :: sv) (CLet (CFold (CVar 0) (CConst (VInt 0)) count_body)
            (CSnd (CFold (CVar 1) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil) pairs_body)))) with
    (match teval (list_to_value l :: sv) (CFold (CVar 0) (CConst (VInt 0)) count_body) with
     | Some va => teval (va :: list_to_value l :: sv)
                    (CSnd (CFold (CVar 1) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil) pairs_body))
     | None => None end).
  rewrite teval_fold.
  change (teval (list_to_value l :: sv) (CVar 0)) with (Some (list_to_value l)).
  change (teval (list_to_value l :: sv) (CConst (VInt 0))) with (Some (VInt 0)).
  cbv beta iota. rewrite count_fold. cbv beta iota.
  change (teval (VInt (Z.of_nat (List.length l)) :: list_to_value l :: sv)
            (CSnd (CFold (CVar 1) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil) pairs_body))) with
    (match teval (VInt (Z.of_nat (List.length l)) :: list_to_value l :: sv)
             (CFold (CVar 1) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil) pairs_body) with
     | Some (VPair _ vb) => Some vb | _ => None end).
  rewrite teval_fold.
  change (teval (VInt (Z.of_nat (List.length l)) :: list_to_value l :: sv) (CVar 1)) with (Some (list_to_value l)).
  change (teval (VInt (Z.of_nat (List.length l)) :: list_to_value l :: sv) (CPair (CBin OSub (CVar 0) (CConst (VInt 1))) CNil))
    with (Some (VPair (VInt (Z.of_nat (List.length l) - 1)) VNil)).
  cbv beta iota. rewrite pairs_fold. rewrite Z.sub_diag. reflexivity.
Qed.

Fixpoint enum_win (lo hi k : Z) (l : list value) : list value :=
  match l with
  | [] => []
  | x :: l' => if Z.ltb hi k then [] else
               if Z.leb lo k then VPair (VInt k) x :: enum_win lo hi (k + 1) l' else enum_win lo hi (k + 1) l'
  end.

Definition in_win (lo hi : Z) (v : value) : bool :=
  match v with VPair (VInt k) _ => Z.leb lo k && Z.leb k hi | _ => false end.

Lemma enum_past : forall l lo hi k, (hi < k)%Z -> filter (in_win lo hi) (enum_from k l) = [].
Proof.
  induction l as [|x l IH]; intros lo hi k H; [reflexivity |]. cbn [enum_from filter in_win].
  replace (Z.leb k hi) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r. apply IH. lia.
Qed.

Lemma enum_win_filter : forall l lo hi k, enum_win lo hi k l = filter (in_win lo hi) (enum_from k l).
Proof.
  induction l as [|x l IH]; intros lo hi k; [reflexivity |]. cbn [enum_win enum_from filter in_win].
  destruct (Z.ltb_spec hi k) as [H | H].
  - replace (Z.leb k hi) with false by (symmetry; apply Z.leb_gt; lia). rewrite andb_false_r. symmetry. apply enum_past. lia.
  - replace (Z.leb k hi) with true by (symmetry; apply Z.leb_le; lia). rewrite andb_true_r.
    destruct (Z.leb lo k); rewrite IH; reflexivity.
Qed.

Lemma enum_win_past : forall l lo hi k, (hi < k)%Z -> enum_win lo hi k l = [].
Proof. intros. rewrite enum_win_filter. apply enum_past. assumption. Qed.

Lemma enum_skip : forall j l lo hi k, (k + Z.of_nat j <= lo)%Z ->
  enum_win lo hi k l = enum_win lo hi (k + Z.of_nat j) (skipn j l).
Proof.
  induction j as [|j IH]; intros l lo hi k H.
  - cbn [skipn Z.of_nat]. rewrite Z.add_0_r. reflexivity.
  - destruct l as [|x l]; [reflexivity |]. cbn [skipn enum_win].
    destruct (Z.ltb_spec hi k) as [Hh | Hh].
    + symmetry. apply enum_win_past. lia.
    + replace (Z.leb lo k) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite (IH l lo hi (k + 1)%Z) by lia. f_equal. lia.
Qed.

(** The positions [lo..hi] of the list, read from the first one; none
    when the first one is past the end. *)
Fixpoint vskip (n : nat) (v : value) : value :=
  match n with 0 => v | S n => match v with VCons _ t => vskip n t | _ => VNil end end.

Lemma vskip_list : forall n l, vskip n (list_to_value l) = list_to_value (skipn n l).
Proof. induction n as [|n IH]; intros [|x l]; cbn [vskip skipn list_to_value]; try reflexivity. apply IH. Qed.

Fixpoint venum_win (lo hi k : Z) (v : value) : list value :=
  match v with
  | VCons x t => if Z.ltb hi k then [] else
                 if Z.leb lo k then VPair (VInt k) x :: venum_win lo hi (k + 1) t else venum_win lo hi (k + 1) t
  | _ => []
  end.

Lemma venum_win_list : forall l lo hi k, venum_win lo hi k (list_to_value l) = enum_win lo hi k l.
Proof. induction l as [|x l IH]; intros lo hi k; cbn [list_to_value venum_win enum_win]; [reflexivity |]. rewrite !IH. reflexivity. Qed.

Lemma co_len_list : forall c, dforce (co_len c) = List.length (co_list c).
Proof. intros c. exact (co_len_ok c). Qed.

(** The positions [lo..hi] of the list, read from the first one; none
    when the first one is past the end. *)
Definition win_read (lo hi : Z) (c : klist) : list value :=
  (* compared as integers: a [nat] is a machine integer in the extracted code,
     and the window may come from a request *)
  if Z.leb (Z.of_nat (dforce (kl_len c))) lo then [] else
  let a := Z.to_nat lo in venum_win lo hi (Z.of_nat a) (vskip a (kl_val c)).

Lemma win_read_eq : forall lo hi c, win_read lo hi c = enum_win lo hi 0 (kl_list c).
Proof.
  intros lo hi c. unfold win_read. rewrite (kl_len_list c), (kl_val_list c), vskip_list, venum_win_list.
  destruct (Z.leb_spec lo 0) as [Hl | Hl].
  - replace (Z.to_nat lo) with 0%nat by lia. cbn [skipn Z.of_nat].
    destruct (Z.leb_spec (Z.of_nat (List.length (kl_list c))) lo) as [H | H]; [| reflexivity].
    destruct (kl_list c); [reflexivity | cbn [List.length] in H; lia].
  - assert (E : (0 + Z.of_nat (Z.to_nat lo) <= lo)%Z) by lia.
    rewrite (enum_skip (Z.to_nat lo) (kl_list c) lo hi 0 E). rewrite Z.add_0_l.
    destruct (Z.leb_spec (Z.of_nat (List.length (kl_list c))) lo) as [H | H]; [| reflexivity].
    rewrite skipn_all2 by lia. reflexivity.
Qed.

(** *** Guards that bound the position

    After [x in enumerate(xs)] ([x] at slot 0), [wb_go] follows the lets and
    guards: the let of the first component of [x] is the position; a guard
    that is a lower or an upper bound on it ([GridPlan.grid_lower],
    [grid_upper]), by an expression of the slots before [x], is a bound. *)
Definition is_fst_of (el : nat) (t : ctree) : bool :=
  match t with CFst (CVar i) => Nat.eqb i el | _ => false end.

Lemma is_fst_of_ok : forall el t, is_fst_of el t = true -> t = CFst (CVar el).
Proof.
  intros el t H. destruct t as [| | | | | | a | | | | | | | | |]; try discriminate.
  destruct a as [i| | | | | | | | | | | | | | |]; try discriminate. cbn [is_fst_of] in H. apply Nat.eqb_eq in H. subst. reflexivity.
Qed.

Definition half_at (s : nat) (o : option grid_half) : option grid_half :=
  match o with Some h => if Nat.eqb (gh_slot h) s then Some h else None | None => None end.

Fixpoint wb_go (rest : list rstep) (nb el : nat) (ks : option nat) (lo hi : option grid_half)
  : option grid_half * option grid_half :=
  match rest with
  | RLet e :: rest' => wb_go rest' (S nb) (S el) (if is_fst_of el (ce_t e) then Some 0 else option_map S ks) lo hi
  | RIf e :: rest' =>
      match ks with
      | Some s =>
          wb_go rest' nb el ks
            (match lo with Some _ => lo | None => half_at s (grid_lower nb (ce_t e)) end)
            (match hi with Some _ => hi | None => half_at s (grid_upper nb (ce_t e)) end)
      | None => wb_go rest' nb el ks lo hi
      end
  | _ => (lo, hi)
  end.

Lemma wb_keep_lo : forall rest nb el ks h hi lo' hi', wb_go rest nb el ks (Some h) hi = (lo', hi') -> lo' = Some h.
Proof.
  induction rest as [|st rest IH]; intros nb el ks h hi lo' hi' W; cbn [wb_go] in W; [injection W as <- _; reflexivity |].
  destruct st; try (injection W as <- _; reflexivity).
  - exact (IH _ _ _ _ _ _ _ W).
  - destruct ks; exact (IH _ _ _ _ _ _ _ W).
Qed.

Lemma wb_keep_hi : forall rest nb el ks lo h lo' hi', wb_go rest nb el ks lo (Some h) = (lo', hi') -> hi' = Some h.
Proof.
  induction rest as [|st rest IH]; intros nb el ks lo h lo' hi' W; cbn [wb_go] in W; [injection W as _ <-; reflexivity |].
  destruct st; try (injection W as _ <-; reflexivity).
  - exact (IH _ _ _ _ _ _ _ W).
  - destruct ks; exact (IH _ _ _ _ _ _ _ W).
Qed.

(** The slot of the position still holds it after a let. *)
Lemma wb_let_pos : forall el c ks pre sv k x v,
  nth_error pre el = Some (VPair (VInt k) x) -> (forall s, ks = Some s -> nth_error pre s = Some (VInt k)) ->
  ceval (pre ++ sv) c = Some v ->
  forall s, (if is_fst_of el (ce_t c) then Some 0 else option_map S ks) = Some s -> nth_error (v :: pre) s = Some (VInt k).
Proof.
  intros el c ks pre sv k x v Hel Hks C s Es. destruct (is_fst_of el (ce_t c)) eqn:F.
  - injection Es as <-. cbn [nth_error]. f_equal. apply is_fst_of_ok in F.
    rewrite ceval_t, F in C. cbn [teval] in C.
    rewrite nth_error_app1 in C by (apply nth_error_Some; congruence). rewrite Hel in C. injection C as <-. reflexivity.
  - destruct ks as [s0|]; [| discriminate]. injection Es as <-. cbn [nth_error]. apply Hks. reflexivity.
Qed.

Lemma wb_kill_lo : forall rest nb el ks hi h hi' pre sv k x,
  wb_go rest nb el ks None hi = (Some h, hi') ->
  List.length pre = nb -> nth_error pre el = Some (VPair (VInt k) x) ->
  (forall s, ks = Some s -> nth_error pre s = Some (VInt k)) ->
  match grid_low h sv with Some l => (k < l)%Z | None => True end ->
  rexec rest (pre ++ sv) = [].
Proof.
  induction rest as [|st rest IH]; intros nb el ks hi h hi' pre sv k x W N Hel Hks Hb; cbn [wb_go] in W.
  - discriminate.
  - destruct st as [r e kk os | r e kk os | c | c | c]; try discriminate.
    + cbn [rexec]. destruct (ceval (pre ++ sv) c) as [v|] eqn:C; [| reflexivity].
      change (v :: pre ++ sv) with ((v :: pre) ++ sv).
      apply (IH (S nb) (S el) _ hi h hi' (v :: pre) sv k x W); [cbn [List.length]; lia | exact Hel | | exact Hb].
      exact (wb_let_pos el c ks pre sv k x v Hel Hks C).
    + cbn [rexec]. destruct ks as [s|].
      * destruct (half_at s (grid_lower nb (ce_t c))) as [h0|] eqn:Hh.
        -- pose proof (wb_keep_lo _ _ _ _ _ _ _ _ W) as E. injection E as E. subst h0.
           destruct (ceval (pre ++ sv) c) as [[]|] eqn:C; try reflexivity. destruct b; [| reflexivity]. exfalso.
           unfold half_at in Hh. destruct (grid_lower nb (ce_t c)) as [h1|] eqn:G; [| discriminate].
           destruct (Nat.eqb (gh_slot h1) s) eqn:Es; [| discriminate]. injection Hh as Hh. subst h1.
           apply Nat.eqb_eq in Es.
           rewrite ceval_t in C. destruct (grid_lower_ok _ _ _ G pre sv N C) as [z [l [Hz [Hl Hle]]]].
           rewrite Es, (Hks s eq_refl) in Hz. injection Hz as Hz. subst z. rewrite Hl in Hb. lia.
        -- destruct (ceval (pre ++ sv) c) as [[]|]; try reflexivity. destruct b; [| reflexivity].
           exact (IH nb el (Some s) _ h hi' pre sv k x W N Hel Hks Hb).
      * destruct (ceval (pre ++ sv) c) as [[]|]; try reflexivity. destruct b; [| reflexivity].
        exact (IH nb el None hi h hi' pre sv k x W N Hel Hks Hb).
Qed.

Lemma wb_kill_hi : forall rest nb el ks lo h lo' pre sv k x,
  wb_go rest nb el ks lo None = (lo', Some h) ->
  List.length pre = nb -> nth_error pre el = Some (VPair (VInt k) x) ->
  (forall s, ks = Some s -> nth_error pre s = Some (VInt k)) ->
  match grid_high h sv with Some u => (u < k)%Z | None => True end ->
  rexec rest (pre ++ sv) = [].
Proof.
  induction rest as [|st rest IH]; intros nb el ks lo h lo' pre sv k x W N Hel Hks Hb; cbn [wb_go] in W.
  - discriminate.
  - destruct st as [r e kk os | r e kk os | c | c | c]; try discriminate.
    + cbn [rexec]. destruct (ceval (pre ++ sv) c) as [v|] eqn:C; [| reflexivity].
      change (v :: pre ++ sv) with ((v :: pre) ++ sv).
      apply (IH (S nb) (S el) _ lo h lo' (v :: pre) sv k x W); [cbn [List.length]; lia | exact Hel | | exact Hb].
      exact (wb_let_pos el c ks pre sv k x v Hel Hks C).
    + cbn [rexec]. destruct ks as [s|].
      * destruct (half_at s (grid_upper nb (ce_t c))) as [h0|] eqn:Hh.
        -- pose proof (wb_keep_hi _ _ _ _ _ _ _ _ W) as E. injection E as E. subst h0.
           destruct (ceval (pre ++ sv) c) as [[]|] eqn:C; try reflexivity. destruct b; [| reflexivity]. exfalso.
           unfold half_at in Hh. destruct (grid_upper nb (ce_t c)) as [h1|] eqn:G; [| discriminate].
           destruct (Nat.eqb (gh_slot h1) s) eqn:Es; [| discriminate]. injection Hh as Hh. subst h1.
           apply Nat.eqb_eq in Es.
           rewrite ceval_t in C. destruct (grid_upper_ok _ _ _ G pre sv N C) as [z [u [Hz [Hu Hle]]]].
           rewrite Es, (Hks s eq_refl) in Hz. injection Hz as Hz. subst z. rewrite Hu in Hb. lia.
        -- destruct (ceval (pre ++ sv) c) as [[]|]; try reflexivity. destruct b; [| reflexivity].
           exact (IH nb el (Some s) _ h lo' pre sv k x W N Hel Hks Hb).
      * destruct (ceval (pre ++ sv) c) as [[]|]; try reflexivity. destruct b; [| reflexivity].
        exact (IH nb el None lo h lo' pre sv k x W N Hel Hks Hb).
Qed.

Lemma wb_kill : forall rest hl hu sv x k, wb_go rest 1 0 None None None = (Some hl, Some hu) ->
  match grid_low hl sv, grid_high hu sv with
  | Some lo, Some hi => in_win lo hi (VPair (VInt k) x) = false
  | _, _ => True
  end ->
  rexec rest (VPair (VInt k) x :: sv) = [].
Proof.
  intros rest hl hu sv x k W H. change (VPair (VInt k) x :: sv) with ([VPair (VInt k) x] ++ sv).
  assert (Hks : forall s, (None : option nat) = Some s -> nth_error [VPair (VInt k) x] s = Some (VInt k)) by discriminate.
  destruct (grid_low hl sv) as [lo|] eqn:Gl.
  - destruct (grid_high hu sv) as [hi|] eqn:Gh.
    + cbn [in_win] in H. apply andb_false_iff in H as [H | H]; apply Z.leb_gt in H.
      * apply (wb_kill_lo rest 1 0 None None hl (Some hu) [VPair (VInt k) x] sv k x W eq_refl eq_refl Hks).
        rewrite Gl. exact H.
      * apply (wb_kill_hi rest 1 0 None None hu (Some hl) [VPair (VInt k) x] sv k x W eq_refl eq_refl Hks).
        rewrite Gh. exact H.
    + apply (wb_kill_hi rest 1 0 None None hu (Some hl) [VPair (VInt k) x] sv k x W eq_refl eq_refl Hks).
      rewrite Gh. exact Logic.I.
  - apply (wb_kill_lo rest 1 0 None None hl (Some hu) [VPair (VInt k) x] sv k x W eq_refl eq_refl Hks).
    rewrite Gl. exact Logic.I.
Qed.

Definition win_elems (hl hu : grid_half) (c : klist) (sv : list value) : list value :=
  match grid_low hl sv, grid_high hu sv with Some lo, Some hi => win_read lo hi c | _, _ => [] end.

Lemma enum_from_shape : forall l k v, In v (enum_from k l) -> exists j x, v = VPair (VInt j) x.
Proof. induction l as [|x l IH]; intros k v H; [destruct H |]. destruct H as [<- | H]; [eauto | exact (IH _ _ H)]. Qed.

Lemma flat_filter_in : forall {A B} (test : A -> bool) (body : A -> list B) l,
  (forall x, In x l -> test x = false -> body x = []) -> flat_map body (filter test l) = flat_map body l.
Proof.
  intros A B test body l H. induction l as [|x l IH]; [reflexivity |].
  assert (R : flat_map body (filter test l) = flat_map body l) by (apply IH; intros y Hy; apply H; right; exact Hy).
  cbn [filter]. destruct (test x) eqn:T; cbn [flat_map]; rewrite R; [reflexivity |].
  rewrite (H x (or_introl eq_refl) T). reflexivity.
Qed.

Lemma win_elems_eq : forall rest hl hu c sv (R : value -> list (list value)),
  wb_go rest 1 0 None None None = (Some hl, Some hu) ->
  (forall v, R v = rexec rest (v :: sv)) ->
  flat_map R (win_elems hl hu c sv) = flat_map R (enum_from 0 (kl_list c)).
Proof.
  intros rest hl hu c sv R W HR. unfold win_elems.
  destruct (grid_low hl sv) as [lo|] eqn:Gl; [destruct (grid_high hu sv) as [hi|] eqn:Gh |].
  - rewrite win_read_eq, enum_win_filter. apply flat_filter_in. intros v Hin F.
    destruct (enum_from_shape _ _ _ Hin) as [j [x ->]]. rewrite HR. apply (wb_kill rest hl hu sv x j W).
    rewrite Gl, Gh. exact F.
  - symmetry. apply flat_map_nil_in. intros v Hin. destruct (enum_from_shape _ _ _ Hin) as [j [x ->]]. rewrite HR.
    apply (wb_kill rest hl hu sv x j W). rewrite Gl, Gh. exact Logic.I.
  - symmetry. apply flat_map_nil_in. intros v Hin. destruct (enum_from_shape _ _ _ Hin) as [j [x ->]]. rewrite HR.
    apply (wb_kill rest hl hu sv x j W). rewrite Gl. exact Logic.I.
Qed.

(** *** A plan with windows *)

Inductive tstep : Type :=
| TOrd (st : rstep)
(* a scan whose facts' last column is bound, then [enumerate] of it: the
   window [hl..hu] of the facts the collect made *)
| TWin (r : rel) (e : option rentry) (k : kref) (os : list colop) (W : wentry) (ein : cexpr) (hl hu : grid_half).

Fixpoint tw_exec (p : list tstep) (sv : list value) : list (list value) :=
  match p with
  | [] => [sv]
  | TWin r e k os W ein hl hu :: rest =>
      flat_map (fun f =>
        if String.eqb (fst f) r then
          match exec_cols os sv (snd f) with
          | Some sv' =>
              if we_has W f then flat_map (fun v => tw_exec rest (v :: sv')) (win_elems hl hu (we_co W) sv')
              else match ceval sv' ein with
                   | Some l => flat_map (fun v => tw_exec rest (v :: sv')) (elems l)
                   | None => []
                   end
          | None => []
          end
        else []) (ecands e sv r k)
  | TOrd st :: rest =>
      match st with
      | RScan r e k os =>
          flat_map (fun f => if String.eqb (fst f) r then
            match exec_cols os sv (snd f) with Some sv' => tw_exec rest sv' | None => [] end else []) (ecands e sv r k)
      | RNot r e k os => if existsb (matches_c r os sv) (ecands e sv r k) then [] else tw_exec rest sv
      | RLet e => match ceval sv e with Some v => tw_exec rest (v :: sv) | None => [] end
      | RIf e => match ceval sv e with Some (VBool true) => tw_exec rest sv | _ => [] end
      | RIn e => match ceval sv e with Some l => flat_map (fun v => tw_exec rest (v :: sv)) (elems l) | None => [] end
      end
  end.

Inductive tw_ok : list tstep -> list rstep -> Prop :=
| two_nil : tw_ok [] []
| two_ord : forall st p rp, tw_ok p rp -> tw_ok (TOrd st :: p) (st :: rp)
| two_win : forall r e k os W ein hl hu p rp, last_bind os = true -> ctree_eqb (ce_t ein) enum_tree = true ->
    wb_go rp 1 0 None None None = (Some hl, Some hu) -> tw_ok p rp ->
    tw_ok (TWin r e k os W ein hl hu :: p) (RScan r e k os :: RIn ein :: rp).

Theorem tw_exec_eq : forall p rp, tw_ok p rp -> forall sv, tw_exec p sv = rexec rp sv.
Proof.
  intros p rp H. induction H as [| st p rp Hp IH | r e k os W ein hl hu p rp Hb He Hw Hp IH]; intros sv.
  - reflexivity.
  - destruct st as [r e k os | r e k os | c | c | c]; cbn [tw_exec rexec].
    + apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
      destruct (exec_cols os sv (snd f)); [apply IH | reflexivity].
    + destruct (existsb _ _); [reflexivity | apply IH].
    + destruct (ceval sv c); [apply IH | reflexivity].
    + destruct (ceval sv c) as [[]|]; try reflexivity. destruct b; [apply IH | reflexivity].
    + destruct (ceval sv c); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
  - cbn [tw_exec rexec]. apply flat_map_ext. intros f. destruct (String.eqb (fst f) r); [| reflexivity].
    destruct (exec_cols os sv (snd f)) as [sv'|] eqn:X; [| reflexivity].
    destruct (we_has W f) eqn:Hw'.
    + destruct (we_has_ok W f Hw') as [ks Ef].
      destruct (last_bind_split os Hb) as [os1 Eo]. rewrite Ef, Eo in X. cbn [snd] in X.
      destruct (exec_cols_last os1 sv ks _ sv' X) as [s Es]. subst sv'.
      rewrite (win_elems_eq rp hl hu (we_co W) _ (fun v => tw_exec p (v :: kl_val (we_co W) :: s)) Hw (fun v => IH _)).
      rewrite ceval_t, (ctree_eqb_eq _ _ He), (kl_val_list (we_co W)), enum_tree_eval, tk_elems_list.
      apply flat_map_ext. intros v. rewrite <- (kl_val_list (we_co W)). apply IH.
    + destruct (ceval sv' ein); [| reflexivity]. apply flat_map_ext. intros w. apply IH.
Qed.

Definition we_find (r : rel) (wins : list wentry) : option wentry := find (fun W => String.eqb (we_rel W) r) wins.

(** The plan with a window at each scan of a fact the collect made that is
    enumerated and bounded; whether there is one. *)
Fixpoint tw_prepare (wins : list wentry) (rp : list rstep) : list tstep * bool :=
  match rp with
  | [] => ([], false)
  | st :: tail =>
      match st, tail with
      | RScan r e k os, RIn ein :: rest =>
          if last_bind os && ctree_eqb (ce_t ein) enum_tree then
            match wb_go rest 1 0 None None None, we_find r wins with
            | (Some hl, Some hu), Some W => let (p, _) := tw_prepare wins rest in (TWin r e k os W ein hl hu :: p, true)
            | _, _ => let (p, b) := tw_prepare wins tail in (TOrd st :: p, b)
            end
          else let (p, b) := tw_prepare wins tail in (TOrd st :: p, b)
      | _, _ => let (p, b) := tw_prepare wins tail in (TOrd st :: p, b)
      end
  end.

Lemma tw_prepare_ok : forall wins rp, tw_ok (fst (tw_prepare wins rp)) rp.
Proof.
  intros wins.
  assert (G : forall n rp, List.length rp <= n -> tw_ok (fst (tw_prepare wins rp)) rp).
  { induction n as [|n IH]; intros rp L.
    - destruct rp; [constructor | cbn [List.length] in L; lia].
    - destruct rp as [|st tail]; [constructor |]. cbn [List.length] in L.
      assert (Ord : tw_ok (fst (let (p, b) := tw_prepare wins tail in (TOrd st :: p, b))) (st :: tail)).
      { pose proof (IH tail ltac:(lia)) as T. destruct (tw_prepare wins tail) as [p b]. constructor. exact T. }
      cbn [tw_prepare].
      destruct st as [r e k os | | | |]; try exact Ord.
      destruct tail as [|st2 rest]; [exact Ord |]. destruct st2 as [| | | |ein]; try exact Ord.
      destruct (last_bind os && ctree_eqb (ce_t ein) enum_tree) eqn:B; [| exact Ord].
      apply andb_true_iff in B as [Bb Be].
      destruct (wb_go rest 1 0 None None None) as [[hl|] [hu|]] eqn:Wb; try exact Ord.
      destruct (we_find r wins) as [W|]; [| exact Ord].
      cbn [List.length] in L. pose proof (IH rest ltac:(lia)) as T.
      destruct (tw_prepare wins rest) as [p b]. cbn [fst] in T |- *. apply two_win; assumption. }
  intros rp. exact (G (List.length rp) rp (le_n _)).
Qed.

Definition window_fast (wins : list wentry) (pr : prule) (rp : list rstep) : option db :=
  match wins with
  | [] => None
  | _ =>
      let (p, b) := tw_prepare wins rp in
      if b then Some (if rp_empty rp then [] else heads_out pr (tw_exec p [])) else None
  end.

Theorem window_fast_eq : forall wins pr rp out, window_fast wins pr rp = Some out ->
  out = if rp_empty rp then [] else heads_out pr (grid_rexec rp []).
Proof.
  intros wins pr rp out H. unfold window_fast in H. destruct wins as [|W0 wins']; [discriminate |].
  pose proof (tw_prepare_ok (W0 :: wins') rp) as T.
  destruct (tw_prepare (W0 :: wins') rp) as [p b]. destruct b; [| discriminate]. injection H as <-.
  cbn [fst] in T. rewrite grid_rexec_eq, (tw_exec_eq p rp T). reflexivity.
Qed.

(** ** One rule, one stratum, one tick *)

(** [tk_heads]: the relations a rule enumerates (from the plan); none: the
    program has no window, and ticks are [citick_go_secondary]'s. [tk_colls]
    and [tk_state] are kept across ticks; [tk_wins], the facts the collect
    made, within one. *)
Record tk_cache := mk_tk { tk_heads : list rel; tk_colls : list centry; tk_wins : list wentry; tk_state : list sentry }.

Definition tk_reset (tk : tk_cache) : tk_cache := mk_tk (tk_heads tk) [] [] [].

(** What the carried state needs of the cache: its lists of state relations
    are of their facts in the state [s]. *)
Definition tk_ok (tk : tk_cache) (s : db) : Prop := ss_ok (tk_state tk) s.

Lemma tk_reset_ok : forall tk s, tk_ok (tk_reset tk) s.
Proof. intros tk s. apply ss_ok_nil. Qed.

Definition collect_wanted (tk : tk_cache) (pr : prule) : bool :=
  match pr_agg pr with Some _ => mem (pr_head pr) (tk_heads tk) | None => false end.

Definition topk_plan_out (budget : nat) (allowed : rel -> bool) (nh : list rel) (T : itab) (M : imap) (ipr : iprule)
    (tk : tk_cache) (cache : secondary_cache) : db * tk_cache * secondary_cache :=
  let ordinary := fun (_ : unit) => let (fs, c') := secondary_plan_out budget allowed T M ipr cache in (fs, tk, c') in
  match pr_copy (ipr_pr ipr) with
  | Some _ => ordinary tt
  | None =>
      if collect_wanted tk (ipr_pr ipr) then
        match collect_fast nh (tk_colls tk) (tk_state tk) (tk_heads tk) (ipr_pr ipr) (iresolve T M (ipr_steps ipr)) with
        | Some (fs, cs, ss, w) =>
            (fs, mk_tk (tk_heads tk) cs (match w with Some W => W :: tk_wins tk | None => tk_wins tk end) ss, cache)
        | None => ordinary tt
        end
      else
        match tk_wins tk with
        | [] => ordinary tt
        | wins =>
            match window_fast wins (ipr_pr ipr) (iresolve T M (ipr_steps ipr)) with
            | Some fs => (fs, tk, cache)
            | None => ordinary tt
            end
        end
  end.

(** The rule's ordinary output, for a cache whose lists of state relations
    are of the state [s], and a map whose state relations ([nh]) hold their
    facts in [s]. *)
Theorem topk_plan_out_eq : forall budget allowed nh T M ipr tk cache s,
  tk_ok tk s -> scans_ag nh (iresolve T M (ipr_steps ipr)) s ->
  fst (fst (topk_plan_out budget allowed nh T M ipr tk cache)) = plan_out_i T M ipr /\
  tk_ok (snd (fst (topk_plan_out budget allowed nh T M ipr tk cache))) s.
Proof.
  intros budget allowed nh T M ipr tk cache s Hk Hag. unfold topk_plan_out.
  assert (O : fst (fst ((fun _ : unit => let (fs, c') := secondary_plan_out budget allowed T M ipr cache in (fs, tk, c')) tt))
              = plan_out_i T M ipr /\
              tk_ok (snd (fst ((fun _ : unit => let (fs, c') := secondary_plan_out budget allowed T M ipr cache in (fs, tk, c')) tt))) s).
  { cbv beta. pose proof (secondary_plan_out_eq budget allowed T M ipr cache) as H.
    destruct (secondary_plan_out budget allowed T M ipr cache). split; [exact H | exact Hk]. }
  destruct (pr_copy (ipr_pr ipr)) eqn:Ec; [exact O |].
  destruct (collect_wanted tk (ipr_pr ipr)).
  - destruct (collect_fast _ _ _ _ _ _) as [[[[fs cs] ss] w]|] eqn:F; [| exact O].
    destruct (collect_fast_eq _ _ _ _ _ _ _ _ _ _ s Hk Hag F) as [E Hs].
    cbn [fst snd]. split; [| exact Hs]. rewrite E. unfold plan_out_i. rewrite Ec. reflexivity.
  - destruct (tk_wins tk) as [|W0 wins]; [exact O |].
    destruct (window_fast _ _ _) as [fs|] eqn:F; [| exact O].
    cbn [fst snd]. split; [| exact Hk]. rewrite (window_fast_eq _ _ _ _ F). unfold plan_out_i. rewrite Ec. reflexivity.
Qed.

Fixpoint topk_outputs (budget : nat) (allowed : rel -> bool) (nh : list rel) (T : itab) (M : imap) (prs : list iprule)
    (tk : tk_cache) (cache : secondary_cache) : db * tk_cache * secondary_cache :=
  match prs with
  | [] => ([], tk, cache)
  | pr :: rest =>
      let '(fs, tk1, c1) := topk_plan_out budget allowed nh T M pr tk cache in
      let '(tail, tk2, c2) := topk_outputs budget allowed nh T M rest tk1 c1 in (fs ++ tail, tk2, c2)
  end.

Lemma topk_outputs_eq : forall prs budget allowed nh T M tk cache s,
  tk_ok tk s -> (forall ipr, In ipr prs -> scans_ag nh (iresolve T M (ipr_steps ipr)) s) ->
  fst (fst (topk_outputs budget allowed nh T M prs tk cache)) = flat_map (plan_out_i T M) prs /\
  tk_ok (snd (fst (topk_outputs budget allowed nh T M prs tk cache))) s.
Proof.
  induction prs as [|pr prs IH]; intros budget allowed nh T M tk cache s Hk Hs; [split; [reflexivity | exact Hk] |].
  cbn [topk_outputs flat_map].
  destruct (topk_plan_out_eq budget allowed nh T M pr tk cache s Hk (Hs pr (or_introl eq_refl))) as [H Hk1].
  destruct (topk_plan_out _ _ _ _ _ _ _ _) as [[fs tk1] c1]. cbn [fst snd] in H, Hk1.
  destruct (IH budget allowed nh T M tk1 c1 s Hk1 (fun ipr I => Hs ipr (or_intror I))) as [Ht Hk2].
  destruct (topk_outputs _ _ _ _ _ _ _ _) as [[tail tk2] c2]. cbn [fst snd] in Ht, Hk2 |- *.
  split; [rewrite H, Ht; reflexivity | exact Hk2].
Qed.

Definition istratum_topk (budget : nat) (allowed : rel -> bool) (nh : list rel) (fuel : nat) (isp : isplan)
  (T : itab) (M : imap) (K : rcache) (tk : tk_cache) (cache : secondary_cache) (R : rec_cache)
  : (((option (itab * imap) * rcache) * tk_cache) * secondary_cache) * rec_cache :=
  if sp_own (is_sp isp) then
    let '(res, c', R') := istratum_secondary budget allowed fuel isp T M K cache R in (res, tk, c', R')
  else
  match fuel with
  | 0 => ((None, K), tk, cache, R)
  | S _ =>
      let M1 := iindex_cols (is_cix isp) (iindex (is_ix isp) M) in
      let '(fs, tk', cache') := topk_outputs budget allowed nh T M1 (is_iprs isp) tk cache in
      ((Some (iadd fs (T,M1)), K), tk', cache', R)
  end.

Lemma istratum_topk_eq : forall budget allowed nh fuel isp T M K tk cache R s, rcache_ok K -> tk_ok tk s ->
  (forall ipr, In ipr (is_iprs isp) -> scans_ag nh (iresolve T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) (ipr_steps ipr)) s) ->
  fst (fst (fst (fst (istratum_topk budget allowed nh fuel isp T M K tk cache R)))) = istratum fuel isp T M /\
  rcache_ok (snd (fst (fst (fst (istratum_topk budget allowed nh fuel isp T M K tk cache R))))) /\
  tk_ok (snd (fst (fst (istratum_topk budget allowed nh fuel isp T M K tk cache R)))) s.
Proof.
  intros budget allowed nh fuel isp T M K tk cache R s HK Hk Hs. unfold istratum_topk.
  destruct (sp_own (is_sp isp)) eqn:E.
  - pose proof (istratum_secondary_eq budget allowed fuel isp T M K cache R HK) as H.
    destruct (istratum_secondary _ _ _ _ _ _ _ _ _) as [[res c'] R']. cbn [fst snd] in H |- *.
    destruct H as [H1 H2]. split; [exact H1 | split; [exact H2 | exact Hk]].
  - unfold istratum. rewrite E. destruct fuel; [cbn [fst snd]; split; [reflexivity | split; [exact HK | exact Hk]] |].
    pose proof (topk_outputs_eq (is_iprs isp) budget allowed nh T (iindex_cols (is_cix isp) (iindex (is_ix isp) M)) tk cache s Hk Hs) as H.
    destruct (topk_outputs _ _ _ _ _ _ _ _) as [[fs tk'] cache']. cbn [fst snd] in H |- *. destruct H as [H Hk'].
    rewrite H. split; [reflexivity | split; [exact HK | exact Hk']].
Qed.

Fixpoint irun_topk (budget : nat) (allowed : rel -> bool) (nh : list rel) (fuel i : nat) (isps : list isplan)
  (DS : NatSet.t) (T : itab) (M : imap) (K : rcache) (tk : tk_cache) (cache : secondary_cache) (R : rec_cache)
  : (((option (itab * imap) * rcache) * tk_cache) * secondary_cache) * rec_cache :=
  match isps with
  | [] => ((Some (T,M), K), tk, cache, R)
  | isp :: rest =>
      if NatSet.mem i DS then
        let '(result, K1, tk1, c1, R1) := istratum_topk budget allowed nh fuel isp T (iclear (is_heads isp) M) K tk cache R in
        match result with
        | Some (T1,M1) =>
            let changed := filter (fun hr => negb (facts_eqb (iget M (fst hr)) (iget M1 (fst hr)))) (is_hrd isp) in
            irun_topk budget allowed nh fuel (S i) rest (fold_left (fun ds hr => ds_addl (snd hr) ds) changed DS) T1 M1 K1 tk1 c1 R1
        | None => ((None,K1), tk1, c1, R1)
        end
      else irun_topk budget allowed nh fuel (S i) rest DS T M K tk cache R
  end.

(** A rule's scans of state relations read their facts in the state, when
    its map holds them. *)
Lemma iresolve_scans_ag : forall nh T0 T M m s pr, tab_ext T0 T -> iag T M m ->
  agree_on (fun x => In x nh) m s -> scans_ag nh (iresolve T M (ipr_steps (iprule_of T0 pr))) s.
Proof.
  intros nh T0 T M m s pr Hx HA Ag r e k os Hin Hr f.
  unfold iresolve, iprule_of in Hin. cbn [ipr_steps] in Hin. rewrite map_map in Hin.
  apply in_map_iff in Hin as [st [E _]].
  destruct st as [r' k' os' | r' k' os' | c | c | c]; cbn [istep_of] in E; try discriminate.
  injection E as Er Ee Ek Eo. subst r' k' os'. rewrite <- Ee, (ilook_ag T0 T M m r Hx HA).
  rewrite <- (Ag r f Hr). unfold entry_rows, rm_get. destruct (RMap.find (VStr r) m) as [[d ix]|]; reflexivity.
Qed.

Theorem irun_topk_eq : forall ic budget allowed fuel s ss isps i DS T M m K tk cache R,
  Forall2 (fun s0 isp => isplan_of (decls (ip_prog (cp_ip (ic_cp ic)))) (ip_nh (cp_ip (ic_cp ic))) (ic_T0 ic) (cp_rd (ic_cp ic)) (splan_of s0, map compile_rule s0) = Some isp) ss isps ->
  strata_sep ss (AggTick.nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m ->
  agree_on (fun x => In x (AggTick.nh_of ic)) m s ->
  rcache_ok K -> tk_ok tk s ->
  fst (fst (fst (fst (irun_topk budget allowed (AggTick.nh_of ic) fuel i isps DS T M K tk cache R)))) = irun fuel i isps DS T M /\
  rcache_ok (snd (fst (fst (fst (irun_topk budget allowed (AggTick.nh_of ic) fuel i isps DS T M K tk cache R))))) /\
  tk_ok (snd (fst (fst (irun_topk budget allowed (AggTick.nh_of ic) fuel i isps DS T M K tk cache R)))) s.
Proof.
  intros ic budget allowed fuel s ss isps i DS T M m K tk cache R H.
  revert i DS T M m K tk cache R.
  induction H as [|s0 isp ss isps Hi H IH]; intros i DS T M m K tk cache R Hsep Ht Hx HA W Kd Ag HK Hk.
  { cbn. auto. }
  destruct (strata_sep_cons s0 ss _ Hsep) as [Hh [_ Hsep']].
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp [Eprs [Eip [Eh _]]]].
  cbn [irun_topk irun]. destruct (NatSet.mem i DS) eqn:Hm.
  2: { apply (IH (S i) DS T M m); assumption. }
  set (M0 := iclear (is_heads isp) M).
  assert (HA0 : iag T M0 (rm_clear (heads s0) m)).
  { apply (iclear_ag T M m (heads s0)); [exact Ht | exact HA |]. exact (tids_ext _ T _ _ Hx Eh). }
  (* what any evaluation of this stratum leaves *)
  assert (Step : forall T1 M2, istratum fuel isp T M0 = Some (T1, M2) ->
    exists m1, tab_ok T1 /\ tab_ext T T1 /\ iag T1 M2 m1 /\ rm_wf m1 /\ keyed m1 /\
      (forall x, ~ In x (heads s0) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x)))).
  { intros T1 M2 E. pose proof (istratum_ag fuel _ _ _ _ _ _ isp T M0 _ Hi eq_refl (rm_wf_clear _ _ W) (keyed_clear _ _ Kd) Ht Hx HA0) as G. rewrite E in G.
    change (map compile_rule s0) with (map compile_rule (sp_rules (splan_of s0))) in G.
    rewrite stratum_mp_eq in G.
    destruct (stratum_m fuel (splan_of s0) (rm_clear (heads s0) m)) as [m1|] eqn:Es; [| contradiction].
    destruct G as [Ht1 [Hx1 HA1]]. destruct (stratum_step fuel s0 m m1 W Kd Es) as [W1 [K1 [F1 _]]].
    exists m1. auto 8. }
  assert (Agn : forall m1, (forall x, ~ In x (heads s0) -> forall f, In f (rm_get m1 (VStr x)) <-> In f (rm_get m (VStr x))) ->
    agree_on (fun x => In x (AggTick.nh_of ic)) m1 s).
  { intros m1 F1 x f Hx0. rewrite (F1 x). - exact (Ag x f Hx0). - intros Hxh. exact (proj2 (Hh x Hxh) Hx0). }
  (* the stratum's rules read the state relations' facts *)
  assert (Hs : forall ipr, In ipr (is_iprs isp) ->
    scans_ag (AggTick.nh_of ic) (iresolve T (iindex_cols (is_cix isp) (iindex (is_ix isp) M0)) (ipr_steps ipr)) s).
  { intros ipr Hin. rewrite Eip in Hin. apply in_map_iff in Hin as [pr [<- _]].
    apply (iresolve_scans_ag _ (ic_T0 ic) T _ (sp_index (splan_of s0) (rm_clear (heads s0) m))); [exact Hx | |].
    - exact (AggTick.sp_ix_ag _ _ _ _ _ _ isp T M m Hi Ht Hx HA).
    - intros x f Hx0. rewrite rm_get_sp_index, rm_get_clear.
      destruct (mem x (heads s0)) eqn:Mx; [exfalso; apply mem_In in Mx; exact (proj2 (Hh x Mx) Hx0) |].
      exact (Ag x f Hx0). }
  pose proof (istratum_topk_eq budget allowed (AggTick.nh_of ic) fuel isp T M0 K tk cache R s HK Hk Hs) as E.
  destruct (istratum_topk budget allowed (AggTick.nh_of ic) fuel isp T M0 K tk cache R) as [[[[result K1] tk1] c1] R1].
  cbn [fst snd] in E. destruct E as [E [HK1 Hk1]]. rewrite <- E.
  destruct result as [[T1 M2]|]; [| cbn [fst snd]; split; [reflexivity | split; assumption]].
  destruct (Step T1 M2 (eq_sym E)) as [m1 [Ht1 [Hx1 [HA1 [W1 [K1' F1]]]]]].
  apply (IH (S i) _ T1 M2 m1); try assumption; [exact (tab_ext_trans _ _ _ Hx Hx1) | exact (Agn m1 F1)].
Qed.

Definition citick_go_topk (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (tk : tk_cache) (cache : secondary_cache) (R : rec_cache)
  : (((option id_result * rcache) * tk_cache) * secondary_cache) * rec_cache :=
  match tk_heads tk with
  | [] =>
      let '(res, K', c', R') := citick_go_secondary budget ic Po fuel T M chd inputs K cache R in (res, K', tk, c', R')
  | _ =>
      let cp := ic_cp ic in
      let irs := fact_rels inputs in
      let (T1,M1) := iadd inputs (T,M) in
      let '(result, K', tk1, c1, R') := irun_topk budget (secondary_allowed ic) (AggTick.nh_of ic) fuel 0 (ic_isps ic)
        (ds_of (cp_rd cp) (rs_of (irs ++ chd))) T1 M1 K tk cache R in
      match result with
      | Some (T2,Mf) =>
          let Mi := iindex (ic_nix ic) Mf in
          let q := match Po with Some P => skip_qi T2 P chd Mf | None => fun _ => false end in
          let '(T3,M2,ad,rm,ch) := next_step_qk c1 q T2 Mi (ic_icns ic) Mi in
          let (T4,M3) := iclear_n T3 irs M2 in
          let adds := norm ad in let dels := norm ([] ++ rm) in
          ((Some (T4,M3,[] ++ ch ++ irs,adds,dels,norm (flat_map (iget Mf) (ic_outs ic)),Mf), K'),
           mk_tk (tk_heads tk1) (tk_colls tk1) [] (tk_state tk1), secondary_without irs c1, R')
      | None => ((None, K'), tk_reset tk1, [], [])
      end
  end.

(** [IdMap.citick_go_id], for a map that holds the state [s]'s facts of
    its relations ([AggTick.nh_of]) and a cache whose lists are of [s]; the
    cache after the tick is again of [s] (the tick's strata do not change the
    state; [tk_patch] follows its delta). *)
Theorem citick_go_topk_spec : forall budget ic Po fuel T M chd inputs K tk cache R p m s,
  icplan_ok ic -> ic_cp ic = cplan_of p ->
  strata_sep (strata p) (AggTick.nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun x => In x (AggTick.nh_of ic)) m s ->
  (forall x, In x (fact_rels inputs) -> ~ In x (AggTick.nh_of ic)) ->
  rcache_ok K -> tk_ok tk s ->
  fst (fst (fst (fst (citick_go_topk budget ic Po fuel T M chd inputs K tk cache R)))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst (citick_go_topk budget ic Po fuel T M chd inputs K tk cache R))))) /\
  tk_ok (snd (fst (fst (citick_go_topk budget ic Po fuel T M chd inputs K tk cache R)))) s.
Proof.
  intros budget ic Po fuel T M chd inputs K tk cache R p m s Hic Hcp Hsep Ht Hx HA W Kd Ag Hin HK Hk.
  unfold citick_go_topk. destruct (tk_heads tk) as [|h0 hs].
  - pose proof (citick_go_secondary_spec budget ic Po fuel T M chd inputs K cache R HK) as S.
    destruct (citick_go_secondary _ _ _ _ _ _ _ _ _ _ _) as [[[res K'] c'] R']. cbn [fst snd] in S |- *.
    destruct S as [S1 S2]. split; [exact S1 | split; [exact S2 | exact Hk]].
  - unfold citick_go_id.
    destruct (iadd_ag inputs T M m Ht HA) as [Ht1 [Hx1 HA1]].
    destruct (iadd inputs (T, M)) as [T1 M1] eqn:Eadd. cbn [fst snd] in Ht1, Hx1, HA1.
    set (m1 := rm_add inputs m) in *.
    assert (W1 : rm_wf m1) by (apply rm_wf_add, W).
    assert (K1 : keyed m1) by (apply keyed_add; assumption).
    assert (Ag1 : agree_on (fun x => In x (AggTick.nh_of ic)) m1 s).
    { intros x f Hx0. unfold m1. rewrite (in_rm_add inputs m x f W), (Ag x f Hx0). split; [| tauto].
      intros [H0 | [Hf Hr]]; [exact H0 |]. exfalso. apply (Hin x); [| exact Hx0].
      unfold fact_rels. apply uniq_iff, in_map_iff. exists f. split; assumption. }
    destruct (irun_topk_eq ic budget (secondary_allowed ic) fuel s (strata p) (ic_isps ic) 0
                (ds_of (cp_rd (ic_cp ic)) (rs_of (fact_rels inputs ++ chd))) T1 M1 m1 K tk cache R
                (AggTick.strata_forall2 ic p Hic Hcp) Hsep Ht1 (tab_ext_trans _ _ _ Hx Hx1) HA1 W1 K1 Ag1 HK Hk)
      as [E [HK' Hk']].
    destruct (irun_topk _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[[result K'] tk1] c1] R']. cbn [fst snd] in E, HK', Hk'.
    rewrite <- E. destruct result as [[T2 Mf]|]; [| cbn [fst snd]; split; [reflexivity | split; [exact HK' | apply tk_reset_ok]]].
    cbv zeta. rewrite next_step_qk_eq.
    destruct (next_step_qi _ _ _ _ _) as [[[[T3 M2] ad] rm] ch]. destruct (iclear_n _ _ _) as [T4 M3].
    cbn [fst snd]. split; [reflexivity | split; [exact HK' | exact Hk']].
Qed.


(** ** A kept list follows its rows through a tick's delta

    A tick that writes the collected relation would otherwise leave the list
    to be sorted again at the next page. When the collected value determines
    the row ([inj_ok]: every column is bound or a constant, and every bound
    column can be read back from the value), the list of the rows after the
    delta is the old list without the deleted rows' values and with the added
    rows' values ([patch_list_ok]); the rows become the old rows with the
    delta applied ([SecondaryPatch.apply_rows]). Both walk only up to the
    last position that changes and share the rest; the next page finds the
    relation's rows equal to them (the same facts) and keeps the list. *)

Fixpoint lins (x : value) (l : list value) : list value :=
  match l with
  | [] => [x]
  | h :: t => match value_cmp x h with Lt => x :: l | Eq => l | Gt => h :: lins x t end
  end.

Fixpoint ldel (x : value) (l : list value) : list value :=
  match l with
  | [] => []
  | h :: t => match value_cmp x h with Lt => l | Eq => t | Gt => h :: ldel x t end
  end.

Fixpoint vins (x v : value) : value :=
  match v with
  | VCons h t => match value_cmp x h with Lt => VCons x v | Eq => v | Gt => VCons h (vins x t) end
  | _ => VCons x VNil
  end.

Fixpoint vdel (x v : value) : value :=
  match v with
  | VCons h t => match value_cmp x h with Lt => v | Eq => t | Gt => VCons h (vdel x t) end
  | _ => v
  end.

Lemma vins_list : forall l x, vins x (list_to_value l) = list_to_value (lins x l).
Proof.
  induction l as [|h t IH]; intros x; [reflexivity |]. cbn [list_to_value vins lins].
  destruct (value_cmp x h); cbn [list_to_value]; try reflexivity. rewrite IH. reflexivity.
Qed.

Lemma vdel_list : forall l x, vdel x (list_to_value l) = list_to_value (ldel x l).
Proof.
  induction l as [|h t IH]; intros x; [reflexivity |]. cbn [list_to_value vdel ldel].
  destruct (value_cmp x h); cbn [list_to_value]; try reflexivity. rewrite IH. reflexivity.
Qed.

Lemma vlt_irrefl : forall x, ~ vlt x x.
Proof. intros x H. unfold vlt in H. rewrite value_cmp_refl in H. discriminate. Qed.

Lemma lins_in : forall l x y, In y (lins x l) <-> y = x \/ In y l.
Proof.
  induction l as [|h t IH]; intros x y; cbn [lins].
  - cbn [In]. split; [intros [E | []]; left; symmetry; exact E | intros [E | []]; left; symmetry; exact E].
  - destruct (value_cmp x h) eqn:C.
    + apply value_cmp_eq in C. subst x. cbn [In]. split; [intros H; right; exact H | intros [-> | H]; [left; reflexivity | exact H]].
    + cbn [In]. split; [intros [E | H]; [left; symmetry; exact E | right; exact H] | intros [E | H]; [left; symmetry; exact E | right; exact H]].
    + cbn [In]. rewrite IH. tauto.
Qed.

Lemma lins_sorted : forall l x, StronglySorted vlt l -> StronglySorted vlt (lins x l).
Proof.
  induction l as [|h t IH]; intros x S; cbn [lins]; [repeat constructor |].
  inversion S as [|h' t' St Ft]; subst. destruct (value_cmp x h) eqn:C.
  - exact S.
  - constructor; [exact S |]. constructor; [exact C |]. eapply Forall_impl; [| exact Ft].
    intros y Hy. exact (value_cmp_trans _ _ _ C Hy).
  - constructor; [apply IH, St |]. apply Forall_forall. intros y Hy. apply lins_in in Hy as [-> | Hy].
    + unfold vlt. rewrite (value_cmp_antisym x h), C. reflexivity.
    + rewrite Forall_forall in Ft. exact (Ft y Hy).
Qed.

Lemma ldel_in : forall l x y, StronglySorted vlt l -> (In y (ldel x l) <-> In y l /\ y <> x).
Proof.
  induction l as [|h t IH]; intros x y S; cbn [ldel].
  - cbn [In]. tauto.
  - inversion S as [|h' t' St Ft]; subst. rewrite Forall_forall in Ft. destruct (value_cmp x h) eqn:C.
    + apply value_cmp_eq in C. subst x. cbn [In]. split.
      * intros I. split; [right; exact I |]. intros ->. exact (vlt_irrefl _ (Ft h I)).
      * intros [[-> | I] N]; [contradiction | exact I].
    + split; [| intros [I _]; exact I]. intros I. split; [exact I |]. intros ->.
      destruct I as [E | I].
      * subst h. rewrite value_cmp_refl in C. discriminate.
      * exact (vlt_irrefl _ (value_cmp_trans _ _ _ C (Ft x I))).
    + cbn [In]. rewrite (IH x y St). split.
      * intros [<- | [I N]]; [split; [left; reflexivity |] | split; [right; exact I | exact N]].
        intros E. subst. rewrite value_cmp_refl in C. discriminate.
      * intros [[<- | I] N]; [left; reflexivity | right; split; assumption].
Qed.

Lemma ldel_sorted : forall l x, StronglySorted vlt l -> StronglySorted vlt (ldel x l).
Proof.
  induction l as [|h t IH]; intros x S; cbn [ldel]; [constructor |]. inversion S as [|h' t' St Ft]; subst.
  destruct (value_cmp x h); [exact St | exact S |]. constructor; [apply IH, St |].
  apply Forall_forall. intros y Hy. apply (ldel_in t x y St) in Hy as [Hy _]. rewrite Forall_forall in Ft. exact (Ft y Hy).
Qed.

Definition lins_all (xs l : list value) : list value := fold_left (fun l x => lins x l) xs l.
Definition ldel_all (xs l : list value) : list value := fold_left (fun l x => ldel x l) xs l.
Definition vins_all (xs : list value) (v : value) : value := fold_left (fun v x => vins x v) xs v.
Definition vdel_all (xs : list value) (v : value) : value := fold_left (fun v x => vdel x v) xs v.

Lemma vins_all_list : forall xs l, vins_all xs (list_to_value l) = list_to_value (lins_all xs l).
Proof. induction xs as [|x xs IH]; intros l; [reflexivity |]. cbn [vins_all lins_all fold_left]. rewrite vins_list. apply IH. Qed.

Lemma vdel_all_list : forall xs l, vdel_all xs (list_to_value l) = list_to_value (ldel_all xs l).
Proof. induction xs as [|x xs IH]; intros l; [reflexivity |]. cbn [vdel_all ldel_all fold_left]. rewrite vdel_list. apply IH. Qed.

Lemma lins_all_ok : forall xs l, StronglySorted vlt l ->
  StronglySorted vlt (lins_all xs l) /\ forall y, In y (lins_all xs l) <-> In y xs \/ In y l.
Proof.
  induction xs as [|x xs IH]; intros l S; [split; [exact S | cbn [In]; tauto] |].
  cbn [lins_all fold_left]. destruct (IH (lins x l) (lins_sorted l x S)) as [S' M].
  split; [exact S' |]. intros y. rewrite M, lins_in. cbn [In]. split.
  - intros [H | [H | H]]; [left; right; exact H | left; left; symmetry; exact H | right; exact H].
  - intros [[H | H] | H]; [right; left; symmetry; exact H | left; exact H | right; right; exact H].
Qed.

Lemma ldel_all_ok : forall xs l, StronglySorted vlt l ->
  StronglySorted vlt (ldel_all xs l) /\ forall y, In y (ldel_all xs l) <-> In y l /\ ~ In y xs.
Proof.
  induction xs as [|x xs IH]; intros l S; [split; [exact S | cbn [In]; tauto] |].
  cbn [ldel_all fold_left]. destruct (IH (ldel x l) (ldel_sorted l x S)) as [S' M].
  split; [exact S' |]. intros y. rewrite M, (ldel_in l x y S). cbn [In]. split.
  - intros [[I N] N']. split; [exact I |]. intros [E | E]; [apply N; symmetry; exact E | exact (N' E)].
  - intros [I N]. split; [split; [exact I |] |]; intros E; apply N; [left; symmetry; exact E | right; exact E].
Qed.

(** *** The list after the delta *)

Definition patch_ready (c : coll) (ra rd : db) : bool :=
  co_sorted c && inj_ok (co_os c) (co_t c) && sorted_b ra && sorted_b rd.

Lemma patch_list_ok : forall c ra rd, patch_ready c ra rd = true ->
  lins_all (inner_vals (co_rel c) (co_os c) (co_t c) ra) (ldel_all (inner_vals (co_rel c) (co_os c) (co_t c) rd) (co_list c))
  = co_list_of (co_rel c) (co_os c) (co_t c) (apply_rows (co_rows c) ra rd).
Proof.
  intros c ra rd H. unfold patch_ready in H.
  apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [H Ha]. apply andb_true_iff in H as [Hs Hi].
  pose proof (co_sorted_ok c Hs) as SP. apply sorted_b_sorted in Ha, Hd.
  set (vals := inner_vals (co_rel c) (co_os c) (co_t c)).
  destruct (ldel_all_ok (vals rd) (co_list c) (canon_sorted _)) as [S1 M1].
  destruct (lins_all_ok (vals ra) _ S1) as [S2 M2].
  apply sorted_unique; [exact S2 | apply canon_sorted |]. intros y.
  unfold co_list_of. rewrite M2, M1, canon_in. unfold co_list, co_list_of. rewrite canon_in. fold vals.
  unfold vals. rewrite !inner_vals_in. split.
  - intros [[f [pre [If [R [X T]]]]] | [[f [pre [If [R [X T]]]]] N]].
    + exists f, pre. split; [apply (apply_rows_in _ ra rd f SP Hd); left; exact If | auto].
    + exists f, pre. split; [| auto]. apply (apply_rows_in _ ra rd f SP Hd). right. split; [exact If |].
      intros Id. apply N. exists f, pre. auto.
  - intros [f [pre [If [R [X T]]]]]. apply (apply_rows_in _ ra rd f SP Hd) in If as [Ia | [Ip Nd]].
    + left. exists f, pre. auto.
    + right. split; [exists f, pre; auto |]. intros [g [pg [Ig [Rg [Xg Tg]]]]]. apply Nd.
      rewrite (inner_inj _ _ _ f g pre pg y Hi R Rg X Xg T Tg). exact Ig.
Qed.

Lemma patch_val_ok : forall c ra rd, patch_ready c ra rd = true ->
  vins_all (inner_vals (co_rel c) (co_os c) (co_t c) ra) (vdel_all (inner_vals (co_rel c) (co_os c) (co_t c) rd) (co_val c))
  = list_to_value (co_list_of (co_rel c) (co_os c) (co_t c) (apply_rows (co_rows c) ra rd)).
Proof. intros c ra rd H. rewrite (co_val_ok c), vdel_all_list, vins_all_list, (patch_list_ok c ra rd H). reflexivity. Qed.

Lemma patch_len_ok : forall c ra rd, patch_ready c ra rd = true ->
  dforce (DNat (vlen 0 (vins_all (inner_vals (co_rel c) (co_os c) (co_t c) ra)
                          (vdel_all (inner_vals (co_rel c) (co_os c) (co_t c) rd) (co_val c)))))
  = List.length (co_list_of (co_rel c) (co_os c) (co_t c) (apply_rows (co_rows c) ra rd)).
Proof. intros c ra rd H. cbn [dforce]. rewrite (patch_val_ok c ra rd H), vlen_list. reflexivity. Qed.

Lemma patch_sorted_ok : forall c ra rd, patch_ready c ra rd = true ->
  true = true -> StronglySorted flt (apply_rows (co_rows c) ra rd).
Proof.
  intros c ra rd H _. unfold patch_ready in H.
  apply andb_true_iff in H as [H Hd]. apply andb_true_iff in H as [H Ha]. apply andb_true_iff in H as [Hs Hi].
  apply apply_rows_sorted; [exact (co_sorted_ok c Hs) | apply sorted_b_sorted, Ha].
Qed.

Definition coll_patch_with (c : coll) (ra rd : db) (H : patch_ready c ra rd = true) : coll :=
  let V := vins_all (inner_vals (co_rel c) (co_os c) (co_t c) ra) (vdel_all (inner_vals (co_rel c) (co_os c) (co_t c) rd) (co_val c)) in
  mk_coll (co_rel c) (co_os c) (co_t c) (apply_rows (co_rows c) ra rd) V (DNat (vlen 0 V)) true
    (patch_val_ok c ra rd H) (patch_len_ok c ra rd H) (patch_sorted_ok c ra rd H).

Definition coll_patch (c : coll) (ra rd : db) : option coll :=
  match bool_dec (patch_ready c ra rd) true with
  | left H => Some (coll_patch_with c ra rd H)
  | right _ => None
  end.

(** Each kept list after a tick's delta: unchanged if its relation is; else,
    after a small delta and while it waits for fewer than eight writes, the
    list of the rows after the delta, computed when it is next read (or the
    old list when it cannot follow: the next read then finds other rows and
    rebuilds it); otherwise dropped. *)
Definition coll_follow (adds dels : db) (e : centry) : list centry :=
  let '(r, n, d) := e in
  let ra := rel_rows r adds in
  let rd := rel_rows r dels in
  match ra, rd with
  | [], [] => [e]
  | _, _ =>
      if (n <? 8) && small_delta 64 ra rd then
        [(r, S n, DColl (let c := dc_force d in match coll_patch c ra rd with Some c' => c' | None => c end))]
      else []
  end.

(** *** A kept list of a state relation after the delta

    A list of a state relation is of the state's facts ([ss_ok]), so after
    the tick's delta, the list of the next state's facts is the old list
    without the deleted rows' values and with the added rows' values
    ([sc_patch_list]), with no rows to keep. Its length is counted as the
    values go out and in ([vpatch]): a page right after a write reads
    neither the rows nor the whole list. *)

Fixpoint vins_c (x v : value) : value * bool :=
  match v with
  | VCons h t => match value_cmp x h with
                 | Lt => (VCons x v, true)
                 | Eq => (v, false)
                 | Gt => let (t', b) := vins_c x t in (VCons h t', b)
                 end
  | _ => (VCons x VNil, true)
  end.

Fixpoint vdel_c (x v : value) : value * bool :=
  match v with
  | VCons h t => match value_cmp x h with
                 | Lt => (v, false)
                 | Eq => (t, true)
                 | Gt => let (t', b) := vdel_c x t in (VCons h t', b)
                 end
  | _ => (v, false)
  end.

Lemma vins_c_list : forall l x, exists b, vins_c x (list_to_value l) = (list_to_value (lins x l), b) /\
  List.length (lins x l) = if b then S (List.length l) else List.length l.
Proof.
  induction l as [|h t IH]; intros x; cbn [list_to_value vins_c lins].
  - exists true. split; reflexivity.
  - destruct (value_cmp x h).
    + exists false. split; reflexivity.
    + exists true. split; reflexivity.
    + destruct (IH x) as [b [E L]]. rewrite E. exists b. split; [reflexivity |].
      cbn [List.length]. rewrite L. destruct b; reflexivity.
Qed.

Lemma vdel_c_list : forall l x, exists b, vdel_c x (list_to_value l) = (list_to_value (ldel x l), b) /\
  List.length l = if b then S (List.length (ldel x l)) else List.length (ldel x l).
Proof.
  induction l as [|h t IH]; intros x; cbn [list_to_value vdel_c ldel].
  - exists false. split; reflexivity.
  - destruct (value_cmp x h).
    + exists true. split; reflexivity.
    + exists false. split; reflexivity.
    + destruct (IH x) as [b [E L]]. rewrite E. exists b. split; [reflexivity |].
      cbn [List.length]. rewrite L. destruct b; reflexivity.
Qed.

Definition vins_n (st : value * nat) (x : value) : value * nat :=
  let (v', b) := vins_c x (fst st) in (v', if b then S (snd st) else snd st).
Definition vdel_n (st : value * nat) (x : value) : value * nat :=
  let (v', b) := vdel_c x (fst st) in (v', if b then pred (snd st) else snd st).

Lemma vins_n_list : forall l x, vins_n (list_to_value l, List.length l) x = (list_to_value (lins x l), List.length (lins x l)).
Proof. intros l x. unfold vins_n. cbn [fst snd]. destruct (vins_c_list l x) as [b [E L]]. rewrite E, L. reflexivity. Qed.

Lemma vdel_n_list : forall l x, vdel_n (list_to_value l, List.length l) x = (list_to_value (ldel x l), List.length (ldel x l)).
Proof.
  intros l x. unfold vdel_n. cbn [fst snd]. destruct (vdel_c_list l x) as [b [E L]]. rewrite E, L.
  destruct b; reflexivity.
Qed.

(** The list without the values [ys] and with the values [xs], and its
    length, from the list [v] of length [n]. *)
Definition vpatch (xs ys : list value) (v : value) (n : nat) : value * nat :=
  fold_left vins_n xs (fold_left vdel_n ys (v, n)).

Lemma vins_n_all : forall xs l, fold_left vins_n xs (list_to_value l, List.length l) =
  (list_to_value (lins_all xs l), List.length (lins_all xs l)).
Proof. induction xs as [|x xs IH]; intros l; [reflexivity |]. cbn [lins_all fold_left]. rewrite vins_n_list. apply IH. Qed.

Lemma vdel_n_all : forall ys l, fold_left vdel_n ys (list_to_value l, List.length l) =
  (list_to_value (ldel_all ys l), List.length (ldel_all ys l)).
Proof. induction ys as [|y ys IH]; intros l; [reflexivity |]. cbn [ldel_all fold_left]. rewrite vdel_n_list. apply IH. Qed.

Lemma vpatch_list : forall xs ys l, vpatch xs ys (list_to_value l) (List.length l) =
  (list_to_value (lins_all xs (ldel_all ys l)), List.length (lins_all xs (ldel_all ys l))).
Proof. intros xs ys l. unfold vpatch. rewrite vdel_n_all, vins_n_all. reflexivity. Qed.

Lemma vpatch_kl : forall xs ys x,
  fst (vpatch xs ys (kl_val x) (dforce (kl_len x))) = list_to_value (elems (fst (vpatch xs ys (kl_val x) (dforce (kl_len x))))) /\
  dforce (DNat (snd (vpatch xs ys (kl_val x) (dforce (kl_len x))))) = List.length (elems (fst (vpatch xs ys (kl_val x) (dforce (kl_len x))))).
Proof.
  intros xs ys x. rewrite (kl_len_list x), (kl_val_list x), vpatch_list. cbn [fst snd dforce].
  rewrite tk_elems_list. split; reflexivity.
Qed.

Definition kl_patch (xs ys : list value) (x : klist) : klist :=
  let p := vpatch xs ys (kl_val x) (dforce (kl_len x)) in
  mk_klist (fst p) (DNat (snd p)) (proj1 (vpatch_kl xs ys x)) (proj2 (vpatch_kl xs ys x)).

Lemma kl_patch_list : forall xs ys x, kl_list (kl_patch xs ys x) = lins_all xs (ldel_all ys (kl_list x)).
Proof.
  intros xs ys x. unfold kl_patch. unfold kl_list at 1. cbv zeta. cbn [kl_val].
  rewrite (kl_len_list x), (kl_val_list x), vpatch_list. cbn [fst]. apply tk_elems_list.
Qed.

Definition scoll_patch (sc : scoll) (ra rd : db) : scoll :=
  mk_scoll (sc_rel sc) (sc_os sc) (sc_t sc)
    (kl_patch (inner_vals (sc_rel sc) (sc_os sc) (sc_t sc) ra) (inner_vals (sc_rel sc) (sc_os sc) (sc_t sc) rd) (sc_kl sc)).

(** On the relation's facts, [X'] is [X] with [ra] added and [rd] removed. *)
Lemma sc_patch_list : forall r os t X X' ra rd, inj_ok os t = true ->
  (forall f, fst f = r -> (In f X' <-> In f ra \/ (In f X /\ ~ In f rd))) ->
  lins_all (inner_vals r os t ra) (ldel_all (inner_vals r os t rd) (canon (inner_vals r os t X))) = canon (inner_vals r os t X').
Proof.
  intros r os t X X' ra rd Hi D.
  destruct (ldel_all_ok (inner_vals r os t rd) (canon (inner_vals r os t X)) (canon_sorted _)) as [S1 M1].
  destruct (lins_all_ok (inner_vals r os t ra) _ S1) as [S2 M2].
  apply sorted_unique; [exact S2 | apply canon_sorted |]. intros y.
  rewrite M2, M1, !canon_in, !inner_vals_in. split.
  - intros [[f [pre [If [R [Xf T]]]]] | [[f [pre [If [R [Xf T]]]]] N]].
    + exists f, pre. split; [| auto]. apply (D f (proj1 (String.eqb_eq _ _) R)). left. exact If.
    + exists f, pre. split; [| auto]. apply (D f (proj1 (String.eqb_eq _ _) R)). right. split; [exact If |].
      intros Id. apply N. exists f, pre. auto.
  - intros [f [pre [If [R [Xf T]]]]]. apply (D f (proj1 (String.eqb_eq _ _) R)) in If as [Ia | [Ip Nd]].
    + left. exists f, pre. auto.
    + right. split; [exists f, pre; auto |]. intros [g [pg [Ig [Rg [Xg Tg]]]]]. apply Nd.
      rewrite (inner_inj _ _ _ f g pre pg y Hi R Rg Xf Xg T Tg). exact Ig.
Qed.

(** Each kept list of a state relation after a tick's delta: unchanged if
    its relation is; else, after a small delta and while it waits for fewer
    than eight writes, patched when it is next read; otherwise dropped. *)
Definition sc_follow (adds dels : db) (e : sentry) : list sentry :=
  let '(r, n, d) := e in
  let ra := rel_rows r adds in
  let rd := rel_rows r dels in
  match ra, rd with
  | [], [] => [e]
  | _, _ => if (n <? 8) && small_delta 64 ra rd then [(r, S n, DScoll (scoll_patch (ds_force d) ra rd))] else []
  end.

Lemma rel_rows_in_tk : forall r l f, In f (rel_rows r l) <-> In f l /\ fst f = r.
Proof.
  intros r l f. unfold rel_rows. rewrite filter_In.
  split; intros [H E]; (split; [exact H |]); [apply String.eqb_eq, E | apply String.eqb_eq, E].
Qed.

Lemma sc_follow_ok : forall adds dels s s' e,
  fst (fst e) = sc_rel (ds_force (snd e)) -> inj_ok (sc_os (ds_force (snd e))) (sc_t (ds_force (snd e))) = true ->
  kl_list (sc_kl (ds_force (snd e))) = canon (inner_vals (sc_rel (ds_force (snd e))) (sc_os (ds_force (snd e))) (sc_t (ds_force (snd e))) s) ->
  (forall f, In f s' <-> In f adds \/ (In f s /\ ~ In f dels)) ->
  ss_ok (sc_follow adds dels e) s'.
Proof.
  intros adds dels s s' [[r n] d] Er Hi Hl D. cbn [fst snd] in Er, Hi, Hl.
  assert (Dr : forall f, fst f = sc_rel (ds_force d) ->
    (In f s' <-> In f (rel_rows r adds) \/ (In f s /\ ~ In f (rel_rows r dels)))).
  { intros f Ef. rewrite <- Er in Ef. rewrite D, !rel_rows_in_tk. tauto. }
  unfold sc_follow. cbv beta iota zeta.
  remember (rel_rows r adds) as ra eqn:Ea. remember (rel_rows r dels) as rd eqn:Ed.
  assert (Patch : ss_ok (if (n <? 8) && small_delta 64 ra rd then [(r, S n, DScoll (scoll_patch (ds_force d) ra rd))] else []) s').
  { destruct ((n <? 8) && small_delta 64 ra rd); [| intros e []].
    intros e [<- | []]. cbn [fst snd ds_force]. unfold scoll_patch. cbn [sc_rel sc_os sc_t sc_kl].
    split; [exact Er |]. split; [exact Hi |].
    rewrite kl_patch_list, Hl. apply sc_patch_list; [exact Hi | exact Dr]. }
  destruct ra as [|a ra'], rd as [|b rd']; try exact Patch.
  intros e [<- | []]. cbn [fst snd]. split; [exact Er |]. split; [exact Hi |].
  rewrite Hl. apply inner_vals_same. intros f Ef. rewrite (Dr f Ef). cbn [In]. tauto.
Qed.

Definition tk_patch (adds dels : db) (tk : tk_cache) : tk_cache :=
  match adds, dels with
  | [], [] => tk
  | _, _ => mk_tk (tk_heads tk) (flat_map (coll_follow adds dels) (tk_colls tk)) (tk_wins tk)
              (flat_map (sc_follow adds dels) (tk_state tk))
  end.

(** The cache after a tick's delta stands for the next state. *)
Theorem tk_patch_ok : forall adds dels tk s s', StronglySorted flt s -> StronglySorted flt s' ->
  adds = fresh s' s -> dels = fresh s s' -> tk_ok tk s -> tk_ok (tk_patch adds dels tk) s'.
Proof.
  intros adds dels tk s s' Ss Ss' Ea Ed Hk.
  assert (D : forall f, In f s' <-> In f adds \/ (In f s /\ ~ In f dels)).
  { intros f. rewrite Ea, Ed, (fresh_iff s' s f Ss' Ss), (fresh_iff s s' f Ss Ss').
    destruct (in_dec fact_eq_dec f s); destruct (in_dec fact_eq_dec f s'); tauto. }
  assert (G : ss_ok (flat_map (sc_follow adds dels) (tk_state tk)) s').
  { intros e He. apply in_flat_map in He as [e0 [I0 He]]. destruct (Hk e0 I0) as [A [B C]].
    exact (sc_follow_ok adds dels s s' e0 A B C D e He). }
  unfold tk_ok, tk_patch. destruct adds as [|a adds'], dels as [|b dels']; try exact G.
  intros e He. destruct (Hk e He) as [Er [Hi Hl]]. split; [exact Er |]. split; [exact Hi |].
  rewrite Hl. apply inner_vals_same. intros f _. rewrite D. cbn [In]. tauto.
Qed.

(** ** Which relations are enumerated *)

Fixpoint enum_heads (p : pplan) : list rel :=
  match p with
  | PScan r _ os :: (PIn ein :: _) as tail =>
      if last_bind os && ctree_eqb (ce_t ein) enum_tree then r :: enum_heads tail else enum_heads tail
  | _ :: tail => enum_heads tail
  | [] => []
  end.

(** The relations some nonrecursive rule both collects into (as [collect_fast]
    can) and scans to enumerate. *)
Definition topk_heads (ic : icplan) : list rel :=
  let prs := flat_map (fun isp => if sp_own (is_sp isp) then [] else is_prs isp) (ic_isps ic) in
  let enumerated := flat_map (fun pr => enum_heads (pr_plan pr)) prs in
  flat_map (fun pr => match pr_agg pr with
                      | Some _ => if mem (pr_head pr) enumerated then [pr_head pr] else []
                      | None => [] end) prs.

Definition tk_init (ic : icplan) : tk_cache := mk_tk (topk_heads ic) [] [] [].

Lemma tk_init_ok : forall ic s, tk_ok (tk_init ic) s.
Proof. intros ic s. apply ss_ok_nil. Qed.

Print Assumptions topk_plan_out_eq.
Print Assumptions citick_go_topk_spec.
Print Assumptions tk_patch_ok.

(** ** With the aggregate stores

    A program with an enumerated collect ([tk_heads]) and no aggregate
    stratum the stores can serve runs the tick above; one with no enumerated
    collect runs [AggTick.citick_go_agg]. One with both runs
    [AggTick.citick_go_aggx]: the stores serve their strata, and every other
    stratum runs as here ([run_topk], with the first-key indexes the stores
    keep of their fold heads), the kept lists carried along the strata as
    the run's own cache. *)

(** [istratum_topk], with the first-key indexes the stores hold of the
    heads they keep ([AggTick.ahint]) instead of building them. *)
Definition istratum_topk_h (budget : nat) (allowed : rel -> bool) (nh : list rel) (fuel : nat) (isp : isplan)
  (T : itab) (M : imap) (K : rcache) (tk : tk_cache) (cache : secondary_cache) (R : rec_cache) (hint : nat -> option kindex)
  : (((option (itab * imap) * rcache) * tk_cache) * secondary_cache) * rec_cache :=
  if sp_own (is_sp isp) then
    let '(res, c', R') := istratum_secondary budget allowed fuel isp T M K cache R in (res, tk, c', R')
  else
  match fuel with
  | 0 => ((None, K), tk, cache, R)
  | S _ =>
      let M1 := iindex_cols (is_cix isp) (AggTick.iindex_h hint (is_ix isp) M) in
      let '(fs, tk', cache') := topk_outputs budget allowed nh T M1 (is_iprs isp) tk cache in
      ((Some (iadd fs (T,M1)), K), tk', cache', R)
  end.

Lemma istratum_topk_h_eq : forall budget allowed nh fuel isp T M K tk cache R hint, AggTick.hint_ok hint M ->
  istratum_topk_h budget allowed nh fuel isp T M K tk cache R hint = istratum_topk budget allowed nh fuel isp T M K tk cache R.
Proof.
  intros budget allowed nh fuel isp T M K tk cache R hint H. unfold istratum_topk_h, istratum_topk.
  destruct (sp_own (is_sp isp)); [reflexivity |]. destruct fuel; [reflexivity |].
  rewrite (AggTick.iindex_h_eq hint _ M H). reflexivity.
Qed.

Definition run_topk (budget : nat) (allowed : rel -> bool) (nh : list rel) : AggTick.srun tk_cache :=
  istratum_topk_h budget allowed nh.

(** It is a runner [AggTick.irun_agg] can take: the kept lists of the
    state relations stay of the state's facts. *)
Lemma run_topk_ok : forall ic budget allowed, AggTick.run_ok ic tk_ok (run_topk budget allowed (AggTick.nh_of ic)).
Proof.
  intros ic budget allowed fuel s0 isp T M m K tk cache R hint s Hi Ht Hx HA W Hh Ag HK Hk Hhint.
  unfold run_topk. rewrite (istratum_topk_h_eq budget allowed _ fuel isp T _ K tk cache R hint Hhint).
  destruct (isplan_of_spec _ _ _ _ _ _ isp Hi) as [Esp [Eprs [Eip _]]].
  apply istratum_topk_eq; [exact HK | exact Hk |].
  intros ipr Hin. rewrite Eip in Hin. apply in_map_iff in Hin as [pr [<- _]].
  apply (iresolve_scans_ag _ (ic_T0 ic) T _ (sp_index (splan_of s0) (rm_clear (heads s0) m))); [exact Hx | |].
  - exact (AggTick.sp_ix_ag _ _ _ _ _ _ isp T M m Hi Ht Hx HA).
  - intros y f Hy. rewrite rm_get_sp_index, rm_get_clear.
    destruct (mem y (heads s0)) eqn:My; [exfalso; apply mem_In in My; exact (Hh y My Hy) |].
    exact (Ag y f Hy).
Qed.

(** The tick with both; the facts of windows are kept only within it. *)
Definition citick_go_aggtk (cf : AggTick.aconf) (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (tk : tk_cache) (cache : secondary_cache)
  (R : rec_cache) (AC : AggTick.acache)
  : ((((option id_result * rcache) * tk_cache) * secondary_cache) * rec_cache) * AggTick.acache :=
  let '(res, K', tk1, c', R', AC') :=
    AggTick.citick_go_aggx (run_topk budget (secondary_allowed ic) (AggTick.nh_of ic)) cf ic Po fuel T M chd inputs
      K tk cache R AC in
  match res with
  | Some _ => (res, K', mk_tk (tk_heads tk1) (tk_colls tk1) [] (tk_state tk1), c', R', AC')
  | None => (res, K', tk_reset tk1, c', R', AC')
  end.

Theorem citick_go_aggtk_spec : forall cf budget ic Po fuel T M chd inputs K tk cache R AC p m s,
  icplan_ok ic -> ic_cp ic = cplan_of p -> StronglySorted flt s ->
  strata_sep (strata p) (AggTick.nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun x => In x (AggTick.nh_of ic)) m s ->
  (forall x, In x (fact_rels inputs) -> ~ In x (AggTick.nh_of ic)) ->
  (forall x, In x (fact_rels inputs) -> rs_mem x (cp_hset (ic_cp ic)) = false) ->
  rcache_ok K -> AggTick.agg_ok ic AC s -> AggTick.sync_all M AC -> tk_ok tk s ->
  let r := citick_go_aggtk cf budget ic Po fuel T M chd inputs K tk cache R AC in
  fst (fst (fst (fst (fst r)))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst (fst r))))) /\
  tk_ok (snd (fst (fst (fst r)))) s /\
  AggTick.agg_ok ic (snd r) s /\
  match fst (fst (fst (fst (fst r)))) with Some (_, M', _, _, _, _, _) => AggTick.sync_all M' (snd r) | None => True end.
Proof.
  intros cf budget ic Po fuel T M chd inputs K tk cache R AC p m s Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HAC HSy Hk r.
  pose proof (AggTick.citick_go_aggx_spec tk_cache (run_topk budget (secondary_allowed ic) (AggTick.nh_of ic)) tk_ok
                cf ic Po fuel T M chd inputs K tk cache R AC p m s (run_topk_ok ic budget (secondary_allowed ic))
                Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK Hk HAC HSy) as S. cbv zeta in S.
  unfold r, citick_go_aggtk.
  destruct (AggTick.citick_go_aggx (run_topk budget (secondary_allowed ic) (AggTick.nh_of ic)) cf ic Po fuel T M chd inputs
              K tk cache R AC) as [[[[[res K'] tk1] c'] R'] AC'].
  cbn [fst snd] in S. destruct S as [S1 [S2 [S3 [S4 S5]]]].
  destruct res as [res0|]; cbn [fst snd].
  - split; [exact S1 | split; [exact S2 | split; [exact S3 | split; [exact S4 | exact S5]]]].
  - split; [exact S1 | split; [exact S2 | split; [apply tk_reset_ok | split; [exact S4 | exact I]]]].
Qed.

(** The tick of a program: with both caches, or the one it uses. *)
Definition citick_go_pages (cf : AggTick.aconf) (budget : nat) (ic : icplan) (Po : option imap) (fuel : nat)
  (T : itab) (M : imap) (chd : list rel) (inputs : db) (K : rcache) (tk : tk_cache) (cache : secondary_cache)
  (R : rec_cache) (AC : AggTick.acache)
  : ((((option id_result * rcache) * tk_cache) * secondary_cache) * rec_cache) * AggTick.acache :=
  match tk_heads tk with
  | [] =>
      let '(res, K', c', R', AC') := AggTick.citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC in
      (res, K', tk, c', R', AC')
  | _ :: _ =>
      match AggTick.cf_hints cf with
      | [] =>
          let '(res, K', tk', c', R') := citick_go_topk budget ic Po fuel T M chd inputs K tk cache R in
          (res, K', tk', c', R', AggTick.acache_empty)
      | _ :: _ => citick_go_aggtk cf budget ic Po fuel T M chd inputs K tk cache R AC
      end
  end.

Theorem citick_go_pages_spec : forall cf budget ic Po fuel T M chd inputs K tk cache R AC p m s,
  icplan_ok ic -> ic_cp ic = cplan_of p -> StronglySorted flt s ->
  strata_sep (strata p) (AggTick.nh_of ic) = true ->
  tab_ok T -> tab_ext (ic_T0 ic) T -> iag T M m -> rm_wf m -> keyed m -> agree_on (fun x => In x (AggTick.nh_of ic)) m s ->
  (forall x, In x (fact_rels inputs) -> ~ In x (AggTick.nh_of ic)) ->
  (forall x, In x (fact_rels inputs) -> rs_mem x (cp_hset (ic_cp ic)) = false) ->
  rcache_ok K -> AggTick.agg_ok ic AC s -> AggTick.sync_all M AC -> tk_ok tk s ->
  let r := citick_go_pages cf budget ic Po fuel T M chd inputs K tk cache R AC in
  fst (fst (fst (fst (fst r)))) = citick_go_id ic Po fuel T M chd inputs /\
  rcache_ok (snd (fst (fst (fst (fst r))))) /\
  tk_ok (snd (fst (fst (fst r)))) s /\
  AggTick.agg_ok ic (snd r) s /\
  match fst (fst (fst (fst (fst r)))) with Some (_, M', _, _, _, _, _) => AggTick.sync_all M' (snd r) | None => True end.
Proof.
  intros cf budget ic Po fuel T M chd inputs K tk cache R AC p m s Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HAC HSy Hk r.
  unfold r, citick_go_pages. destruct (tk_heads tk) as [|h0 hs].
  - pose proof (AggTick.citick_go_agg_spec cf budget ic Po fuel T M chd inputs K cache R AC p m s
                  Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HAC HSy) as S. cbv zeta in S.
    destruct (AggTick.citick_go_agg cf budget ic Po fuel T M chd inputs K cache R AC) as [[[[res K'] c'] R'] AC'].
    cbn [fst snd] in S |- *. destruct S as [S1 [S2 [S3 S4]]].
    split; [exact S1 | split; [exact S2 | split; [exact Hk | split; [exact S3 | exact S4]]]].
  - destruct (AggTick.cf_hints cf) as [|c0 cs].
    + pose proof (citick_go_topk_spec budget ic Po fuel T M chd inputs K tk cache R p m s
                    Hic Hcp Hsep Ht Hx HA W Kd Ag Hin HK Hk) as S.
      destruct (citick_go_topk budget ic Po fuel T M chd inputs K tk cache R) as [[[[res K'] tk'] c'] R'].
      cbn [fst snd] in S |- *. destruct S as [S1 [S2 S3]]. split; [exact S1 | split; [exact S2 | split; [exact S3 |]]].
      split; [intros e He; destruct He |].
      destruct res as [[[[[[[? ?] ?] ?] ?] ?] ?]|]; [apply AggTick.sync_all_empty | exact I].
    + exact (citick_go_aggtk_spec cf budget ic Po fuel T M chd inputs K tk cache R AC p m s
               Hic Hcp Ss Hsep Ht Hx HA W Kd Ag Hin Hset HK HAC HSy Hk).
Qed.

Print Assumptions citick_go_aggtk_spec.
Print Assumptions citick_go_pages_spec.
