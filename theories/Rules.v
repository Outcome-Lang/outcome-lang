(** * Relations, rules, programs, the static checker, and tick semantics. *)

From Stdlib Require Import ZArith String List Bool.
From Stdlib Require Import MSets MSetRBT Orders RelationClasses Morphisms SetoidList Sorting.Sorted.
From Stdlib Require Import Sorting.Mergesort Sorting.Permutation.
From OC Require Import Types Order Expr.
Import ListNotations.

Definition rel := string.

(** Arguments of body atoms. *)
Inductive pat : Type :=
| PVar (x : string)
| PWild
| PConst (v : value).

Inductive literal : Type :=
| LPos (r : rel) (ps : list pat)     (* R(p1, ..., pn): joins and binds *)
| LNeg (r : rel) (ps : list pat)     (* not R(p1, ..., pn) *)
| LBind (x : string) (e : expr)      (* x = e *)
| LGuard (e : expr)                  (* guard e *)
| LIn (x : string) (e : expr).       (* x in e: one solution per element of the list e *)

(** The elements of a list value, in order. *)
Fixpoint elems (v : value) : list value :=
  match v with VCons h t => h :: elems t | _ => [] end.

Lemma elems_typed : forall l t v, check_value l (TList t) = true -> In v (elems l) -> check_value v t = true.
Proof.
  induction l as [| | | | | | | | h IHh tl IHtl]; intros t v Hl Hin; simpl in *; try contradiction; try discriminate.
  apply andb_true_iff in Hl as [Hh Ht]. destruct Hin as [<- | Hin]; [exact Hh | eapply IHtl; eauto].
Qed.

Inductive when : Type := Now | Next.

(** With [ragg = Some e], the rule aggregates: [head_args] are the group
    keys, and the head gets one more column holding the canonical list of all
    values of [e] over the body's solutions with those keys (SQL's GROUP BY
    with a sorted, duplicate-free [collect]). *)
Record rule : Type := mkRuleA {
  head : rel;
  head_args : list expr;
  rwhen : when;
  body : list literal;
  ragg : option expr
}.

Definition mkRule (h : rel) (args : list expr) (w : when) (b : list literal) : rule :=
  mkRuleA h args w b None.

Inductive role : Type := Input | State | Derived | Output.

Record reldecl : Type := mkDecl {
  rname : rel;
  rcols : list ty;
  rrole : role
}.

(** [strata] are the [@now] rules, in evaluation order. [next_rules] are the
    [@next] rules, evaluated once on the final database of a tick. *)
Record prog : Type := mkProg {
  decls : list reldecl;
  strata : list (list rule);
  next_rules : list rule
}.

Definition fact := (rel * list value)%type.
Definition db := list fact.

(** A row list whose construction is deferred until it is read. The standard
    extraction of coinductive values supplies OCaml's memoized [Lazy.t]. *)
CoInductive drows : Type := Rows : db -> drows.
Definition rows_force (s : drows) : list fact := match s with Rows fs => fs end.
Coercion rows_force : drows >-> list.

Lemma rows_eta : forall s, Rows (rows_force s) = s.
Proof. intros [fs]. reflexivity. Qed.

(** Preserve strict construction at the reference/restore boundary. *)
Definition ready_rows (fs : db) : drows := Rows fs.

Definition role_eqb (a b : role) : bool :=
  match a, b with
  | Input, Input | State, State | Derived, Derived | Output, Output => true
  | _, _ => false
  end.

Fixpoint find_decl (D : list reldecl) (r : rel) : option reldecl :=
  match D with
  | [] => None
  | d :: D' => if String.eqb (rname d) r then Some d else find_decl D' r
  end.

Definition cols (D : list reldecl) (r : rel) : option (list ty) :=
  option_map rcols (find_decl D r).

(** ** Static checker

    Typing a rule body left to right also enforces range restriction: a
    variable that is not yet bound has no type, so any use of it fails. A
    binding [x = e] may not rebind a variable: within a rule, each variable
    names one value. *)

Fixpoint check_pats (G : ctx) (ps : list pat) (ts : list ty) : option ctx :=
  match ps, ts with
  | [], [] => Some G
  | p :: ps', t :: ts' =>
      match p with
      | PWild => check_pats G ps' ts'
      | PConst c => if check_value c t then check_pats G ps' ts' else None
      | PVar x =>
          match lookup G x with
          | Some t' => if ty_eqb t' t then check_pats G ps' ts' else None
          | None => check_pats ((x, t) :: G) ps' ts'
          end
      end
  | _, _ => None
  end.

(** In a negated atom, variables must already be bound (wildcards are allowed
    and mean "any value"). *)
Fixpoint check_neg_pats (G : ctx) (ps : list pat) (ts : list ty) : bool :=
  match ps, ts with
  | [], [] => true
  | p :: ps', t :: ts' =>
      match p with
      | PWild => check_neg_pats G ps' ts'
      | PConst c => check_value c t && check_neg_pats G ps' ts'
      | PVar x =>
          match lookup G x with
          | Some t' => ty_eqb t' t && check_neg_pats G ps' ts'
          | None => false
          end
      end
  | _, _ => false
  end.

Fixpoint check_body (D : list reldecl) (G : ctx) (ls : list literal) : option ctx :=
  match ls with
  | [] => Some G
  | l :: ls' =>
      match l with
      | LPos r ps =>
          match cols D r with
          | Some ts =>
              match check_pats G ps ts with
              | Some G' => check_body D G' ls'
              | None => None
              end
          | None => None
          end
      | LNeg r ps =>
          match cols D r with
          | Some ts => if check_neg_pats G ps ts then check_body D G ls' else None
          | None => None
          end
      | LBind x e =>
          match lookup G x, typeof G e with
          | None, Some t => check_body D ((x, t) :: G) ls'
          | _, _ => None
          end
      | LGuard e =>
          match typeof G e with
          | Some TBool => check_body D G ls'
          | _ => None
          end
      | LIn x e =>
          match lookup G x, typeof G e with
          | None, Some (TList t) => check_body D ((x, t) :: G) ls'
          | _, _ => None
          end
      end
  end.

Fixpoint check_exprs (G : ctx) (es : list expr) (ts : list ty) : bool :=
  match es, ts with
  | [], [] => true
  | e :: es', t :: ts' =>
      match typeof G e with
      | Some t' => ty_eqb t' t && check_exprs G es' ts'
      | None => false
      end
  | _, _ => false
  end.

(** [@now] rules write derived or output relations; [@next] rules write state. *)
Definition head_role_ok (w : when) (ro : role) : bool :=
  match w, ro with
  | Now, Derived | Now, Output | Next, State => true
  | _, _ => false
  end.

(** Group keys followed by one [list t] column. *)
Fixpoint check_agg_cols (G : ctx) (es : list expr) (t : ty) (ts : list ty) : bool :=
  match es, ts with
  | [], [t'] => ty_eqb t' (TList t)
  | e :: es', t' :: ts' =>
      match typeof G e with
      | Some te => ty_eqb te t' && check_agg_cols G es' t ts'
      | None => false
      end
  | _, _ => false
  end.

Definition check_head (G : ctx) (r : rule) (ts : list ty) : bool :=
  match ragg r with
  | None => check_exprs G (head_args r) ts
  | Some e =>
      match typeof G e with
      | Some t => check_agg_cols G (head_args r) t ts
      | None => false
      end
  end.

Definition check_rule (D : list reldecl) (r : rule) : bool :=
  match find_decl D (head r), check_body D [] (body r) with
  | Some d, Some G =>
      head_role_ok (rwhen r) (rrole d) && check_head G r (rcols d)
  | _, _ => false
  end.

(** ** Stratification checker

    A rule in stratum [i] may read positively only relations defined in strata
    [<= i], and negatively only relations defined in strata [< i]. A rule that
    creates values (an [x = e] binding, or a head argument that is not a
    variable or constant) may not read relations of its own stratum at all, so
    recursion within a tick only ever recombines existing values. *)

Definition heads (rs : list rule) : list rel := map head rs.

Definition mem (r : rel) (l : list rel) : bool := existsb (String.eqb r) l.

Definition copy_arg (e : expr) : bool :=
  match e with EVar _ | EConst _ _ => true | _ => false end.

Definition is_bind (l : literal) : bool :=
  match l with LBind _ _ | LIn _ _ => true | _ => false end.

(** Aggregating rules count as value-creating: like negation, they need their
    whole input to be final, so they may only read earlier strata. *)
Definition generative (r : rule) : bool :=
  negb (forallb copy_arg (head_args r)) || existsb is_bind (body r)
  || match ragg r with Some _ => true | None => false end.

(** [here] = relations defined in this stratum, [later] = in later strata. *)
Definition strat_ok_rule (here later : list rel) (r : rule) : bool :=
  forallb (fun l =>
    match l with
    | LPos x _ => negb (mem x later) && (negb (generative r) || negb (mem x here))
    | LNeg x _ => negb (mem x later) && negb (mem x here)
    | _ => true
    end) (body r).

Fixpoint strat_ok (ss : list (list rule)) : bool :=
  match ss with
  | [] => true
  | s :: ss' =>
      forallb (strat_ok_rule (heads s) (flat_map heads ss')) s && strat_ok ss'
  end.

Definition wf_prog (p : prog) : bool :=
  forallb (check_rule (decls p)) (concat (strata p))
  && forallb (fun r => match rwhen r with Now => true | Next => false end)
             (concat (strata p))
  && forallb (check_rule (decls p)) (next_rules p)
  && forallb (fun r => match rwhen r with Next => true | Now => false end)
             (next_rules p)
  && strat_ok (strata p).

(** ** Semantics *)

Fixpoint match_pats (E : env) (ps : list pat) (vs : list value) : option env :=
  match ps, vs with
  | [], [] => Some E
  | p :: ps', v :: vs' =>
      match p with
      | PWild => match_pats E ps' vs'
      | PConst c => if value_eqb c v then match_pats E ps' vs' else None
      | PVar x =>
          match lookup E x with
          | Some v' => if value_eqb v' v then match_pats E ps' vs' else None
          | None => match_pats ((x, v) :: E) ps' vs'
          end
      end
  | _, _ => None
  end.

Definition matches (E : env) (r : rel) (ps : list pat) (f : fact) : bool :=
  String.eqb (fst f) r &&
  match match_pats E ps (snd f) with Some _ => true | None => false end.

(** All environments satisfying the body, extending [E]. *)
Fixpoint eval_body (d : db) (ls : list literal) (E : env) : list env :=
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => eval_body d ls' E'
              | None => []
              end
            else []) d
      | LNeg r ps =>
          if existsb (matches E r ps) d then [] else eval_body d ls' E
      | LBind x e =>
          match eval E e with
          | Some v => eval_body d ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => eval_body d ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => eval_body d ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

Fixpoint eval_exprs (E : env) (es : list expr) : option (list value) :=
  match es with
  | [] => Some []
  | e :: es' =>
      match eval E e, eval_exprs E es' with
      | Some v, Some vs => Some (v :: vs)
      | _, _ => None
      end
  end.

(** Filtering facts by relation (and a per-fact test [q]). Facts of one
    relation sit next to each other in a database, so the test on the relation
    is redone only when the relation name changes ([Safety.filter_rel_eq]
    shows this is plain [filter]). *)
Fixpoint filter_rel_go (p : rel -> bool) (q : fact -> bool) (last : rel) (b : bool) (d : db) : db :=
  match d with
  | [] => []
  | f :: d' =>
      let b' := if String.eqb (fst f) last then b else p (fst f) in
      if b' && q f then f :: filter_rel_go p q (fst f) b' d' else filter_rel_go p q (fst f) b' d'
  end.

Definition filter_rel (p : rel -> bool) (q : fact -> bool) (d : db) : db :=
  match d with
  | [] => []
  | f :: _ => filter_rel_go p q (fst f) (p (fst f)) d
  end.

(** ** Join indexes

    A positive or negated literal whose first argument is already bound only
    needs the facts of its relation with that first value; one with nothing
    bound only needs the facts of its relation. Both are looked up in
    verified search trees instead of scanning the whole database.
    [Safety.sols_iff] shows the solutions are exactly the same. *)

Definition first_key (f : fact) : value :=
  VPair (VStr (fst f)) (match snd f with v :: _ => v | [] => VUnit end).

(** The key of a fact's relation slice. *)
Definition rel_key (f : fact) : value := VStr (fst f).

Definition getl (o : option (list fact)) : list fact :=
  match o with Some l => l | None => [] end.

(** *** Keyed indexes

    A keyed index maps a key (computed from each fact by a key function) to
    the facts with that key. Databases are sorted (by relation first), so for
    both keys used here, [first_key] and [rel_key], facts with one key sit
    together and keys come in increasing order: the index is built in one
    pass by cutting the facts into runs of equal keys and laying the runs out
    as a balanced search tree. Unsorted input (never produced by the
    evaluator, but allowed) falls back to a plain list of runs.
    [Safety.build_kindex_spec] gives the meaning. *)

Inductive ixt : Type :=
| IxLeaf
| IxNode (l : ixt) (k : value) (fs : list fact) (r : ixt).

Fixpoint ixt_find (k : value) (t : ixt) : list fact :=
  match t with
  | IxLeaf => []
  | IxNode l k' fs r =>
      match value_cmp k k' with Lt => ixt_find k l | Eq => fs | Gt => ixt_find k r end
  end.

(** The facts of every run with key [k]. *)
Fixpoint runs_find (k : value) (l : list (value * list fact)) : list fact :=
  match l with
  | [] => []
  | (k', fs) :: l' => match value_cmp k k' with Eq => fs ++ runs_find k l' | _ => runs_find k l' end
  end.

(** A tree of the first [n] runs (as balanced as halving makes it), and the
    runs left over. *)
Fixpoint ixt_mk (fuel n : nat) (l : list (value * list fact)) : ixt * list (value * list fact) :=
  match fuel with
  | O => (IxLeaf, l)
  | S f =>
      match n with
      | O => (IxLeaf, l)
      | S _ =>
          let nl := Nat.div2 n in
          let (lt, rest) := ixt_mk f nl l in
          match rest with
          | [] => (lt, [])
          | (k, fs) :: rest' =>
              let (rt, rest'') := ixt_mk f (n - 1 - nl) rest' in (IxNode lt k fs rt, rest'')
          end
      end
  end.

(** *** Loops for long lists

    The functions below that walk a list as long as a relation are written
    as loops (each recursive call the last thing done, to itself): the
    browser runs the extracted code as JavaScript (ol.js), whose stack holds
    about ten thousand calls, and a recursion as deep as its list overflows
    it from about ten thousand facts. Each is proved equal to the plain
    recursive definition it replaces ([key_runs_eq], [merge_eq],
    [fresh_eq], [norm_eq], [length_tr_eq]). *)

(** [length], counted in a loop. *)
Definition length_tr {A : Type} (l : list A) : nat := fold_left (fun n _ => S n) l 0.

Lemma length_tr_eq : forall A (l : list A), length_tr l = length l.
Proof. intros A l. unfold length_tr. apply fold_left_S_0. Qed.

(** Runs of adjacent facts with equal keys, by plain recursion: what
    [key_runs] computes. *)
Fixpoint key_runs_ref (key : fact -> value) (d : db) : list (value * list fact) :=
  match d with
  | [] => []
  | f :: d' =>
      match key_runs_ref key d' with
      | (k, fs) :: rs =>
          match value_cmp (key f) k with
          | Eq => (k, f :: fs) :: rs
          | _ => (key f, [f]) :: (k, fs) :: rs
          end
      | [] => [(key f, [f])]
      end
  end.

(** A fact put in front of the runs of the facts after it. *)
Definition kr_step (key : fact -> value) (rs : list (value * list fact)) (f : fact) : list (value * list fact) :=
  match rs with
  | (k, fs) :: rs' =>
      match value_cmp (key f) k with
      | Eq => (k, f :: fs) :: rs'
      | _ => (key f, [f]) :: rs
      end
  | [] => [(key f, [f])]
  end.

(** Runs of adjacent facts with equal keys, built from the last fact back:
    a reversal and a fold, both loops. *)
Definition key_runs (key : fact -> value) (d : db) : list (value * list fact) :=
  fold_left (kr_step key) (rev_append d []) [].

Lemma key_runs_eq : forall key d, key_runs key d = key_runs_ref key d.
Proof.
  intros key d. unfold key_runs. rewrite <- rev_alt.
  induction d as [|f d IH]; [reflexivity |].
  cbn [rev]. rewrite fold_left_app, IH. cbn [fold_left key_runs_ref].
  unfold kr_step. destruct (key_runs_ref key d) as [|[k fs] rs]; reflexivity.
Qed.

Lemma key_runs_nil : forall key, key_runs key [] = [].
Proof. reflexivity. Qed.

Lemma key_runs_cons : forall key f d,
  key_runs key (f :: d) =
  match key_runs key d with
  | (k, fs) :: rs =>
      match value_cmp (key f) k with
      | Eq => (k, f :: fs) :: rs
      | _ => (key f, [f]) :: (k, fs) :: rs
      end
  | [] => [(key f, [f])]
  end.
Proof. intros key f d. rewrite !key_runs_eq. reflexivity. Qed.

Arguments key_runs : simpl never.

Fixpoint keys_sorted (l : list (value * list fact)) : bool :=
  match l with
  | (k, _) :: ((((k', _) :: _) as t)) =>
      match value_cmp k k' with Lt => keys_sorted t | _ => false end
  | _ => true
  end.

Inductive kindex : Type :=
| IxTree (t : ixt) (rest : list (value * list fact))
| IxRuns (l : list (value * list fact))
(* a first-key index, and indexes keyed by other columns ([cols_key]) *)
| IxCols (base : kindex) (more : list (list nat * kindex)).

Definition build_kindex (key : fact -> value) (d : db) : kindex :=
  let rs := key_runs key d in
  if keys_sorted rs then
    let n := length_tr rs in
    let (t, rest) := ixt_mk n n rs in IxTree t rest
  else IxRuns rs.

(** [build_kindex], as it reads with [length]. *)
Lemma build_kindex_eq : forall key d, build_kindex key d =
  if keys_sorted (key_runs key d) then
    let (t, rest) := ixt_mk (length (key_runs key d)) (length (key_runs key d)) (key_runs key d) in IxTree t rest
  else IxRuns (key_runs key d).
Proof. intros key d. unfold build_kindex. cbv zeta. rewrite length_tr_eq. reflexivity. Qed.

Fixpoint kix_find (k : value) (ix : kindex) : list fact :=
  match ix with
  | IxTree t rest => ixt_find k t ++ runs_find k rest
  | IxRuns l => runs_find k l
  | IxCols b _ => kix_find k b
  end.

(** *** Indexes by columns

    A fact's values at some positions, with its relation, as one key. A
    lookup whose pattern has those positions bound finds just the facts
    with those values (a fact's first value alone is the first key, which
    every index has). *)

Definition cols_key (cs : list nat) (f : fact) : value :=
  VPair (VStr (fst f)) (list_to_value (map (fun i => nth i (snd f) VUnit) cs)).

Fixpoint cols_assoc (cs : list nat) (l : list (list nat * kindex)) : option kindex :=
  match l with
  | [] => None
  | (cs', t) :: l' => if list_eq_dec Nat.eq_dec cs cs' then Some t else cols_assoc cs l'
  end.

Definition kix_cols (cs : list nat) (ix : kindex) : option kindex :=
  match ix with IxCols _ more => cols_assoc cs more | _ => None end.

(** The facts cut into runs of one key at [cs]. Indexes are by the first
    columns ([0; 1; ...]), so a relation's facts, sorted, have their keys in
    order and the runs make a search tree in one pass (any columns would
    do, more slowly: [build_kindex] then keeps a list of runs). *)
Definition build_cols (cs : list nat) (fs : list fact) : kindex := build_kindex (cols_key cs) fs.

(** How many of the positions [is] are [i], [i + 1], ... in order. *)
Fixpoint prefix_len (is : list nat) (i : nat) : nat :=
  match is with
  | j :: is' => if Nat.eqb j i then S (prefix_len is' (S i)) else 0
  | [] => 0
  end.

Definition add_cols (cs : list nat) (t : kindex) (ix : kindex) : kindex :=
  match ix with
  | IxCols b more => IxCols b ((cs, t) :: more)
  | _ => IxCols ix [(cs, t)]
  end.

(** *** Relation maps

    A relation map takes each relation [r] (as the key [VStr r], in a verified
    AVL map ordered by [Order.rk_cmp]: names by length first, so most
    comparisons in a lookup do not read the names' characters) to its facts
    and, once some rule needs it, their first-key index. *)

Definition rentry : Type := (drows * option kindex)%type.
Definition rmap : Type := RMap.t rentry.

Definition rm_get (m : rmap) (k : value) : list fact :=
  match RMap.find k m with Some e => fst e | None => [] end.

(** The facts with first key [k]: through the relation's first-key index
    when it has one, else by a scan of its facts. *)
Definition rm_first (m : rmap) (k : value) : list fact :=
  match k with
  | VPair rk _ =>
      match RMap.find rk m with
      | Some (_, Some ki) => kix_find k ki
      | Some (fs, None) => filter (fun f => value_eqb (first_key f) k) fs
      | None => []
      end
  | _ => []
  end.

(** Adds a run of facts under a key (no copy when the key is new). *)
Definition rm_put (m : rmap) (kr : value * list fact) : rmap :=
  RMap.add (fst kr) (Rows (match rm_get m (fst kr) with [] => snd kr | old => snd kr ++ old end), None) m.

Definition build_rmap (d : db) : rmap := fold_left rm_put (key_runs rel_key d) (RMap.empty rentry).

(** Builds the first-key index of relation [r] if it has none yet. *)
Definition rm_index1 (m : rmap) (r : rel) : rmap :=
  match RMap.find (VStr r) m with
  | Some (fs, None) => RMap.add (VStr r) (fs, Some (build_kindex first_key fs)) m
  | _ => m
  end.

Definition rm_index (rels : list rel) (m : rmap) : rmap := fold_left rm_index1 rels m.

(** An index of relation [r] by columns [cs] (with its first-key index). *)
Fixpoint ixt_size (t : ixt) : nat :=
  match t with IxLeaf => 0 | IxNode l _ _ r => S (ixt_size l + ixt_size r) end.

(** How many runs a first-key index has. *)
Fixpoint kix_runs (ix : kindex) : nat :=
  match ix with
  | IxTree t rest => ixt_size t + length_tr rest
  | IxRuns l => length_tr l
  | IxCols b _ => kix_runs b
  end.

(** An index by more columns pays when the first key's runs are long (more
    than ten facts each, on average). It is decided when the first-key index
    is built ([rm_index_cols1] on a relation without one): counting then adds
    a pass to one that builds the index anyway, and an index built already
    is left as it is. (renderer-ivm had six, and decided again on every
    stratum: a server whose relations change every tick paid for the
    counting on every stratum and the building on every change, Friendzi's
    ticks about 30% slower. Measured on olr and Friendzi: six costs Friendzi
    about 15%, ten about 1%, sixteen about 1% but olr gains less.) *)
Definition cols_pay (fs : list fact) (ix : kindex) : bool := Nat.ltb (10 * kix_runs ix) (length_tr fs).

(** A relation's index, with its index by [cs] when that pays. *)
Definition cols_entry (cs : list nat) (fs : list fact) (ix : kindex) : kindex :=
  if cols_pay fs ix then add_cols cs (build_cols cs fs) ix else ix.

Definition rm_index_cols1 (m : rmap) (rc : rel * list nat) : rmap :=
  let (r, cs) := rc in
  match RMap.find (VStr r) m with
  | Some (fs, None) => RMap.add (VStr r) (fs, Some (cols_entry cs fs (build_kindex first_key fs))) m
  | Some (_, Some _) => m
  | None => m
  end.

Definition rm_index_cols (rcs : list (rel * list nat)) (m : rmap) : rmap := fold_left rm_index_cols1 rcs m.

(** The facts of [r] whose values at [cs] are [vs]: through an index by
    those columns when there is one, else by a scan. *)
Definition rm_cols (m : rmap) (r : rel) (cs : list nat) (vs : list value) : list fact :=
  let k := VPair (VStr r) (list_to_value vs) in
  match RMap.find (VStr r) m with
  | Some (fs, Some ix) =>
      match kix_cols cs ix with
      | Some t => kix_find k t
      | None => filter (fun f => value_eqb (cols_key cs f) k) fs
      end
  | Some (fs, None) => filter (fun f => value_eqb (cols_key cs f) k) fs
  | None => []
  end.

(** Whether [r] has an index by [cs]. *)
Definition rm_has_cols (m : rmap) (r : rel) (cs : list nat) : bool :=
  match RMap.find (VStr r) m with
  | Some (_, Some ix) => match kix_cols cs ix with Some _ => true | None => false end
  | _ => false
  end.

(** *** The index of a rule or a stratum

    A relation map, and the relations [ix_srels] it is right about. *)

Record index : Type := mk_index {
  ix_map : rmap;
  ix_srels : list rel
}.

Definition build_index (rels srels : list rel) (d : db) : index :=
  mk_index (rm_index rels (build_rmap (filter_rel (fun x => mem x srels) (fun _ => true) d))) srels.

Definition ix_find (k : value) (ix : index) : list fact := rm_first (ix_map ix) k.

Definition rel_find (r : rel) (ix : index) : list fact := rm_get (ix_map ix) (VStr r).

Definition bound_val (E : env) (p : pat) : option value :=
  match p with PVar x => lookup E x | PConst c => Some c | PWild => None end.

Fixpoint pat_vars (ps : list pat) : list string :=
  match ps with
  | [] => []
  | PVar x :: ps' => x :: pat_vars ps'
  | _ :: ps' => pat_vars ps'
  end.

(** Relations worth indexing by first key: those of positive and negated
    literals whose first argument is bound when they are reached. This only
    affects speed, not results. *)
Definition first_bound (bound : list string) (ps : list pat) : bool :=
  match ps with
  | PVar x :: _ => existsb (String.eqb x) bound
  | PConst _ :: _ => true
  | _ => false
  end.

Fixpoint ix_rels (bound : list string) (ls : list literal) : list rel :=
  match ls with
  | [] => []
  | LPos r ps :: ls' =>
      (if first_bound bound ps then [r] else []) ++ ix_rels (pat_vars ps ++ bound) ls'
  | LNeg r ps :: ls' =>
      (if first_bound bound ps then [r] else []) ++ ix_rels bound ls'
  | LBind x _ :: ls' => ix_rels (x :: bound) ls'
  | LIn x _ :: ls' => ix_rels (x :: bound) ls'
  | _ :: ls' => ix_rels bound ls'
  end.

(** The relations a body reads (positively or negatively). *)
Fixpoint body_rels (ls : list literal) : list rel :=
  match ls with
  | [] => []
  | LPos r _ :: ls' => r :: body_rels ls'
  | LNeg r _ :: ls' => r :: body_rels ls'
  | _ :: ls' => body_rels ls'
  end.

(** The facts a literal on [r] with patterns [ps] has to look at: through
    the first-key index when its first argument is bound, else the
    relation's slice, else the whole database. *)
(** The facts of [r] with first value [v0], from its entry: when the
    second value is known too ([o1]) and the entry has an index by both
    first columns, just the facts with both. *)
(** The columns of a two-column index (a constant, built once). *)
Definition c01 : list nat := [0; 1].

Definition first2_e (e : option rentry) (r : rel) (v0 : value) (o1 : option value) : list fact :=
  let k0 := VPair (VStr r) v0 in
  match e with
  | Some (_, Some ix) =>
      match o1 with
      | Some v1 =>
          match kix_cols c01 ix with
          | Some t => kix_find (VPair (VStr r) (list_to_value [v0; v1])) t
          | None => kix_find k0 ix
          end
      | None => kix_find k0 ix
      end
  | Some (fs, None) => filter (fun f => value_eqb (first_key f) k0) fs
  | None => []
  end.

Definition first2 (m : rmap) (r : rel) (v0 : value) (o1 : option value) : list fact :=
  first2_e (RMap.find (VStr r) m) r v0 o1.

(** The second pattern's value, when bound. *)
Definition second_val (E : env) (ps : list pat) : option value :=
  match ps with _ :: p1 :: _ => bound_val E p1 | _ => None end.

(** [first2_e] with the second value read only when there is an index by
    two columns to use it ([first2_E_eq]). *)
Definition first2_E (e : option rentry) (r : rel) (v0 : value) (E : env) (ps : list pat) : list fact :=
  match e with
  | Some (_, Some ix) =>
      match kix_cols c01 ix with
      | Some t =>
          match second_val E ps with
          | Some v1 => kix_find (VPair (VStr r) (list_to_value [v0; v1])) t
          | None => kix_find (VPair (VStr r) v0) ix
          end
      | None => kix_find (VPair (VStr r) v0) ix
      end
  | Some (fs, None) => filter (fun f => value_eqb (first_key f) (VPair (VStr r) v0)) fs
  | None => []
  end.

Lemma first2_E_eq : forall e r v0 E ps, first2_E e r v0 E ps = first2_e e r v0 (second_val E ps).
Proof.
  intros e r v0 E ps. unfold first2_E, first2_e.
  destruct e as [[fs [ix|]]|]; try reflexivity. destruct (kix_cols c01 ix), (second_val E ps); reflexivity.
Qed.

Definition first2M (m : rmap) (r : rel) (v0 : value) (E : env) (ps : list pat) : list fact :=
  first2_E (RMap.find (VStr r) m) r v0 E ps.

Lemma first2M_eq : forall m r v0 E ps, first2M m r v0 E ps = first2 m r v0 (second_val E ps).
Proof. intros. unfold first2M, first2. apply first2_E_eq. Qed.

Definition cands (rels srels : list rel) (ix : index) (d : db) (E : env)
    (r : rel) (ps : list pat) : list fact :=
  match (if mem r rels then match ps with p0 :: _ => bound_val E p0 | [] => None end else None) with
  | Some v => first2M (ix_map ix) r v E ps
  | None => if mem r srels then rel_find r ix else d
  end.

Fixpoint eval_body_ix (rels srels : list rel) (ix : index) (d : db)
    (ls : list literal) (E : env) : list env :=
  match ls with
  | [] => [E]
  | l :: ls' =>
      match l with
      | LPos r ps =>
          flat_map (fun f =>
            if String.eqb (fst f) r then
              match match_pats E ps (snd f) with
              | Some E' => eval_body_ix rels srels ix d ls' E'
              | None => []
              end
            else []) (cands rels srels ix d E r ps)
      | LNeg r ps =>
          if existsb (matches E r ps) (cands rels srels ix d E r ps) then []
          else eval_body_ix rels srels ix d ls' E
      | LBind x e =>
          match eval E e with
          | Some v => eval_body_ix rels srels ix d ls' ((x, v) :: E)
          | None => []
          end
      | LGuard e =>
          match eval E e with
          | Some (VBool true) => eval_body_ix rels srels ix d ls' E
          | _ => []
          end
      | LIn x e =>
          match eval E e with
          | Some l => flat_map (fun v => eval_body_ix rels srels ix d ls' ((x, v) :: E)) (elems l)
          | None => []
          end
      end
  end.

(** The solutions of a rule's body, through an index when it has joins. *)
Definition sols (d : db) (r : rule) : list env :=
  match body_rels (body r) with
  | [] => eval_body d (body r) []
  | srels =>
      let rels := ix_rels [] (body r) in
      eval_body_ix rels srels (build_index rels srels d) d (body r) []
  end.

Definition apply_plain (d : db) (r : rule) : db :=
  flat_map (fun E =>
    match eval_exprs E (head_args r) with
    | Some vs => [(head r, vs)]
    | None => []
    end) (sols d r).

Definition vals_eqb (a b : list value) : bool :=
  if list_eq_dec value_eq_dec a b then true else false.

(** Each body solution as a (key, value) pair. *)
Definition agg_pairs (d : db) (r : rule) (e : expr) : list (list value * value) :=
  flat_map (fun E =>
    match eval_exprs E (head_args r), eval E e with
    | Some k, Some v => [(k, v)]
    | _, _ => []
    end) (sols d r).

Definition group (ps : list (list value * value)) (k : list value) : list value :=
  canon (flat_map (fun kv => if vals_eqb (fst kv) k then [snd kv] else []) ps).

Fixpoint vals_cmp (a b : list value) : comparison :=
  match a, b with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: a', y :: b' => match value_cmp x y with Eq => vals_cmp a' b' | c => c end
  end.

Lemma vals_cmp_enc : forall a b, vals_cmp a b = value_cmp (list_to_value a) (list_to_value b).
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; simpl; auto.
  rewrite IH. reflexivity.
Qed.

(** Grouping for aggregation: sort the (key, value) pairs by key with the
    merge sort below ([ksort]), then cut the result into runs of
    equal keys. *)
Module KeyOrder <: Orders.TotalLeBool'.
  Definition t := (list value * value)%type.
  (* compares the key lists directly: no value is built per comparison; a
     key of one integer (the common case) is compared as an integer *)
  Definition leb (a b : t) : bool :=
    match fst a, fst b with
    | [VInt x], [VInt y] => Z.leb x y
    | ka, kb => match vals_cmp ka kb with Gt => false | _ => true end
    end.
  Lemma leb_spec : forall a b, leb a b = match vals_cmp (fst a) (fst b) with Gt => false | _ => true end.
  Proof.
    intros [ka va] [kb vb]. unfold leb. cbn [fst].
    destruct ka as [|u ka]; [reflexivity |]. destruct u as [| | x | | | | | |]; try reflexivity. destruct ka; [| reflexivity].
    destruct kb as [|w kb]; [reflexivity |]. destruct w as [| | y | | | | | |]; try reflexivity. destruct kb; [| reflexivity].
    cbn [vals_cmp value_cmp]. unfold Z.leb. destruct (Z.compare x y); reflexivity.
  Qed.
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. rewrite !leb_spec. rewrite !vals_cmp_enc. rewrite (value_cmp_antisym (list_to_value (fst a))).
    destruct (value_cmp (list_to_value (fst a)) (list_to_value (fst b))); auto.
  Qed.
End KeyOrder.


(** A merge sort of (key, value) pairs by key, written out (no functor, so
    each comparison is a direct call): passes merge neighbouring runs until
    one is left. [Safety.ksort_perm] and [Safety.ksort_sorted] give what
    grouping needs. *)
Fixpoint kmerge (l1 l2 : list (list value * value)) : list (list value * value) :=
  let fix kmerge_aux (l2 : list (list value * value)) : list (list value * value) :=
    match l1, l2 with
    | [], _ => l2
    | _, [] => l1
    | a :: l1', b :: l2' => if KeyOrder.leb a b then a :: kmerge l1' l2 else b :: kmerge_aux l2'
    end
  in kmerge_aux l2.

Fixpoint kpairs (ls : list (list (list value * value))) : list (list (list value * value)) :=
  match ls with
  | a :: b :: rest => kmerge a b :: kpairs rest
  | _ => ls
  end.

Fixpoint kall (fuel : nat) (ls : list (list (list value * value))) : list (list value * value) :=
  match ls with
  | [] => []
  | [a] => a
  | _ => match fuel with O => concat ls | S f => kall f (kpairs ls) end
  end.

Definition ksort (l : list (list value * value)) : list (list value * value) :=
  kall (length l) (map (fun x => [x]) l).

Fixpoint runs (ps : list (list value * value)) : list (list value * list value) :=
  match ps with
  | [] => []
  | (k, v) :: ps' =>
      match runs ps' with
      | (k', vs) :: rest => if vals_eqb k k' then (k, v :: vs) :: rest else (k, [v]) :: (k', vs) :: rest
      | [] => [(k, [v])]
      end
  end.

Definition apply_agg_ps (h : rel) (ps : list (list value * value)) : db :=
  match ps with
  | [] => []
  | (k0, _) :: _ =>
      (* One group (the common per-request case): no sorting needed. *)
      if forallb (fun kv => vals_eqb (fst kv) k0) ps
      then [(h, k0 ++ [list_to_value (canon (map snd ps))])]
      else map (fun kvs => (h, fst kvs ++ [list_to_value (canon (snd kvs))]))
               (runs (ksort ps))
  end.

Definition apply_agg (d : db) (r : rule) (e : expr) : db := apply_agg_ps (head r) (agg_pairs d r e).

Definition apply_rule (d : db) (r : rule) : db :=
  match ragg r with
  | None => apply_plain d r
  | Some e => apply_agg d r e
  end.

Definition fact_eq_dec : forall a b : fact, {a = b} + {a <> b}.
Proof. decide equality; auto using list_eq_dec, value_eq_dec, string_dec. Defined.

Definition fact_eqb (a b : fact) : bool := if fact_eq_dec a b then true else false.

(** ** Databases as sorted lists

    Databases are sets represented as lists. States are kept strictly sorted
    by [fact_cmp], so adding facts is a linear merge; rule outputs that are
    already sorted (like a rule that carries a relation over unchanged) need
    no sorting at all. *)

Definition fact_cmp_def (f g : fact) : comparison :=
  match str_cmp (fst f) (fst g) with Eq => vals_cmp (snd f) (snd g) | c => c end.

(** [fact_cmp] is [fact_cmp_def]; the extracted code first answers [Eq]
    for one fact compared with itself (the same object: [fact_cmp_refl]),
    which incremental ticks do for every fact a stratum kept. *)
Definition fact_cmp (f g : fact) : comparison := fact_cmp_def f g.

(** A fact as one value; [fact_cmp] is [value_cmp] on encodings. *)
Definition enc (f : fact) : value := VPair (VStr (fst f)) (list_to_value (snd f)).


Lemma fact_cmp_enc : forall f g, fact_cmp f g = value_cmp (enc f) (enc g).
Proof. intros [r a] [r' b]. unfold fact_cmp, fact_cmp_def, enc. simpl. rewrite vals_cmp_enc. reflexivity. Qed.

Lemma list_to_value_inj : forall a b, list_to_value a = list_to_value b -> a = b.
Proof.
  induction a as [|x a IH]; destruct b as [|y b]; simpl; intros H; try discriminate; auto.
  inversion H; subst. f_equal. auto.
Qed.

Lemma enc_inj : forall f g, enc f = enc g -> f = g.
Proof.
  intros [r vs] [r' ws] H. unfold enc in H. simpl in H.
  inversion H as [[Hr Hv]]. subst. apply list_to_value_inj in Hv. subst. auto.
Qed.

Definition flt (f g : fact) : Prop := fact_cmp f g = Lt.

Lemma fact_cmp_eq : forall f g, fact_cmp f g = Eq -> f = g.
Proof. intros f g H. rewrite fact_cmp_enc in H. apply enc_inj, value_cmp_eq, H. Qed.

Lemma fact_cmp_refl : forall f, fact_cmp f f = Eq.
Proof. intros f. rewrite fact_cmp_enc. apply value_cmp_refl. Qed.

Lemma fact_cmp_antisym : forall f g, fact_cmp g f = CompOpp (fact_cmp f g).
Proof. intros f g. rewrite !fact_cmp_enc. apply value_cmp_antisym. Qed.

Lemma flt_trans : forall f g h, flt f g -> flt g h -> flt f h.
Proof. unfold flt. intros f g h. rewrite !fact_cmp_enc. apply value_cmp_trans. Qed.

Lemma flt_irrefl : forall f, ~ flt f f.
Proof. unfold flt. intros f H. rewrite fact_cmp_refl in H. discriminate. Qed.

Module FactOT <: OrderedType.
  Definition t := fact.
  Definition eq := @Logic.eq fact.
  #[global] Instance eq_equiv : Equivalence eq := eq_equivalence.
  Definition lt := flt.
  #[global] Instance lt_strorder : StrictOrder lt.
  Proof. split; [intros x; apply flt_irrefl | intros x y z; apply flt_trans]. Qed.
  #[global] Instance lt_compat : Proper (eq ==> eq ==> iff) lt.
  Proof. intros x x' Hx y y' Hy. unfold eq in *. subst. reflexivity. Qed.
  Definition compare := fact_cmp.
  Lemma compare_spec : forall x y, CompareSpec (eq x y) (lt x y) (lt y x) (compare x y).
  Proof.
    intros x y. unfold compare, eq, lt, flt.
    destruct (fact_cmp x y) eqn:E; constructor.
    - apply fact_cmp_eq. auto.
    - auto.
    - rewrite fact_cmp_antisym, E. reflexivity.
  Qed.
  Definition eq_dec := fact_eq_dec.
End FactOT.

Module FactSet := MSetRBT.Make FactOT.

Fixpoint sorted_b (l : db) : bool :=
  match l with
  | x :: ((y :: _) as t) => match fact_cmp x y with Lt => sorted_b t | _ => false end
  | _ => true
  end.

Module FactOrder <: Orders.TotalLeBool'.
  Definition t := fact.
  Definition leb (a b : fact) : bool := cle fact fact_cmp a b.
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. unfold leb, cle. rewrite (fact_cmp_antisym a b).
    destruct (fact_cmp a b); auto.
  Qed.
End FactOrder.

Module FactSort := Sort FactOrder.

(** *** [FactSort.sort] in loops

    The same merge sort ([fact_sort_eq]): its stack of pending merges is as
    deep as the logarithm of the list's length; its merge ([smerge]) is a
    loop, putting the facts it passes onto an accumulator in reverse. *)

(** Passes the facts of [l2] that go before [a] (onto [acc], in reverse);
    then [l2] has none left ([SmDone]) or the rest starts with one that goes
    after [a] ([SmNext]). *)
Inductive sm_res : Type :=
| SmDone (acc : db)
| SmNext (acc : db) (l2 : db).

Fixpoint sm_step (a : fact) (acc l2 : db) : sm_res :=
  match l2 with
  | [] => SmDone acc
  | b :: l2' => if FactOrder.leb a b then SmNext acc l2 else sm_step a (b :: acc) l2'
  end.

Fixpoint smerge_go (acc l1 l2 : db) : db :=
  match l1 with
  | [] => rev_append acc l2
  | a :: l1' =>
      match sm_step a acc l2 with
      | SmDone acc' => rev_append acc' l1
      | SmNext acc' l2' => smerge_go (a :: acc') l1' l2'
      end
  end.

Definition smerge (l1 l2 : db) : db := smerge_go [] l1 l2.

Fixpoint smerge_list_to_stack (stack : list (option db)) (l : db) : list (option db) :=
  match stack with
  | [] => [Some l]
  | None :: stack' => Some l :: stack'
  | Some l' :: stack' => None :: smerge_list_to_stack stack' (smerge l' l)
  end.

Fixpoint smerge_stack (stack : list (option db)) : db :=
  match stack with
  | [] => []
  | None :: stack' => smerge_stack stack'
  | Some l :: stack' => smerge l (smerge_stack stack')
  end.

Fixpoint siter_merge (stack : list (option db)) (l : db) : db :=
  match l with
  | [] => smerge_stack stack
  | a :: l' => siter_merge (smerge_list_to_stack stack [a]) l'
  end.

Definition fact_sort (l : db) : db := siter_merge [] l.

Lemma fs_merge_nil_l : forall l2, FactSort.merge [] l2 = l2.
Proof. intros [|b l2]; reflexivity. Qed.

Lemma smerge_go_spec : forall l1 acc l2, smerge_go acc l1 l2 = rev_append acc (FactSort.merge l1 l2).
Proof.
  induction l1 as [|a l1 IH1]; intros acc l2.
  - cbn [smerge_go]. rewrite fs_merge_nil_l. reflexivity.
  - revert acc. induction l2 as [|b l2 IH2]; intros acc; [reflexivity |].
    assert (Hl : smerge_go acc (a :: l1) (b :: l2) =
                 if FactOrder.leb a b then smerge_go (a :: acc) l1 (b :: l2) else smerge_go (b :: acc) (a :: l1) l2).
    { cbn [smerge_go sm_step]. destruct (FactOrder.leb a b); reflexivity. }
    rewrite Hl.
    change (FactSort.merge (a :: l1) (b :: l2)) with
      (if FactOrder.leb a b then a :: FactSort.merge l1 (b :: l2) else b :: FactSort.merge (a :: l1) l2).
    destruct (FactOrder.leb a b).
    + exact (IH1 (a :: acc) (b :: l2)).
    + exact (IH2 (b :: acc)).
Qed.

Lemma smerge_eq : forall l1 l2, smerge l1 l2 = FactSort.merge l1 l2.
Proof. intros l1 l2. unfold smerge. rewrite smerge_go_spec. reflexivity. Qed.

Lemma fact_sort_eq : forall l, fact_sort l = FactSort.sort l.
Proof.
  assert (Hl : forall stack l, smerge_list_to_stack stack l = FactSort.merge_list_to_stack stack l).
  { induction stack as [|[l'|] stack IH]; intros l; cbn [smerge_list_to_stack FactSort.merge_list_to_stack];
      rewrite ?IH, ?smerge_eq; reflexivity. }
  assert (Hs : forall stack, smerge_stack stack = FactSort.merge_stack stack).
  { induction stack as [|[l'|] stack IH]; cbn [smerge_stack FactSort.merge_stack]; rewrite ?IH, ?smerge_eq; reflexivity. }
  assert (Hi : forall l stack, siter_merge stack l = FactSort.iter_merge stack l).
  { induction l as [|a l IH]; intros stack; cbn [siter_merge FactSort.iter_merge]; [apply Hs |]. rewrite Hl. apply IH. }
  intros l. apply Hi.
Qed.

(** [dedup] (adjacent duplicates dropped), in a loop. *)
Fixpoint dedup_go (acc l : db) : db :=
  match l with
  | x :: ((y :: _) as t) => match fact_cmp x y with Eq => dedup_go acc t | _ => dedup_go (x :: acc) t end
  | _ => rev_append acc l
  end.

Lemma dedup_go_spec : forall l acc, dedup_go acc l = rev_append acc (dedup fact fact_cmp l).
Proof.
  induction l as [|x l IH]; intros acc; [reflexivity |].
  destruct l as [|y l]; [reflexivity |].
  change (dedup_go acc (x :: y :: l)) with
    (match fact_cmp x y with Eq => dedup_go acc (y :: l) | _ => dedup_go (x :: acc) (y :: l) end).
  change (dedup fact fact_cmp (x :: y :: l)) with
    (match fact_cmp x y with Eq => dedup fact fact_cmp (y :: l) | _ => x :: dedup fact fact_cmp (y :: l) end).
  destruct (fact_cmp x y); rewrite IH; reflexivity.
Qed.

(** Strictly sorted form of a list: free when it already is; otherwise merge
    sort, then drop adjacent duplicates. *)
Definition norm (fs : db) : db :=
  if sorted_b fs then fs else dedup_go [] (fact_sort fs).

Lemma norm_eq : forall fs, norm fs = if sorted_b fs then fs else dedup fact fact_cmp (FactSort.sort fs).
Proof. intros fs. unfold norm. rewrite dedup_go_spec, fact_sort_eq. reflexivity. Qed.

(** Merges [a] into [b], dropping facts of [a] already present; also says
    whether anything was added. Linear when both are sorted. By plain
    recursion: what [merge] computes ([merge_eq]). *)
Fixpoint merge_ref (a : db) : db -> db * bool :=
  match a with
  | [] => fun b => (b, false)
  | x :: a' =>
      fix merge_b (b : db) : db * bool :=
        match b with
        | [] => (a, true)
        | y :: b' =>
            match fact_cmp x y with
            | Lt => let (m, _) := merge_ref a' b in (x :: m, true)
            | Eq => let (m, ch) := merge_ref a' b' in (x :: m, ch)
            | Gt => let (m, ch) := merge_b b' in (y :: m, ch)
            end
        end
  end.

(** Passes the facts of [b] that go before [x] (onto [acc], in reverse);
    then [x] is new ([MgAdd]: the rest of [b] starts after it), is the next
    fact of [b] ([MgSame]: the rest after it), or [b] has none left
    ([MgDone]). *)
Inductive mg_res : Type :=
| MgDone (acc : db)
| MgAdd (acc : db) (b : db)
| MgSame (acc : db) (b : db).

Fixpoint mg_step (x : fact) (acc b : db) : mg_res :=
  match b with
  | [] => MgDone acc
  | y :: b' =>
      match fact_cmp x y with
      | Lt => MgAdd acc b
      | Eq => MgSame acc b'
      | Gt => mg_step x (y :: acc) b'
      end
  end.

(** [merge] in loops: the merged facts so far onto [acc] in reverse, and
    whether one of [a] was new in [ch]; what is left of either list once
    the other has none left is laid after them as it is. *)
Fixpoint merge_go (acc : db) (ch : bool) (a b : db) : db * bool :=
  match a with
  | [] => (rev_append acc b, ch)
  | x :: a' =>
      match mg_step x acc b with
      | MgDone acc' => (rev_append acc' a, true)
      | MgAdd acc' b' => merge_go (x :: acc') true a' b'
      | MgSame acc' b' => merge_go (x :: acc') ch a' b'
      end
  end.

Definition merge (a b : db) : db * bool := merge_go [] false a b.

Lemma merge_go_spec : forall a acc ch b,
  merge_go acc ch a b = (rev_append acc (fst (merge_ref a b)), orb ch (snd (merge_ref a b))).
Proof.
  induction a as [|x a IHa]; intros acc ch b.
  - cbn [merge_go merge_ref fst snd]. rewrite Bool.orb_false_r. reflexivity.
  - revert acc. induction b as [|y b IHb]; intros acc.
    + cbn [merge_go mg_step merge_ref fst snd]. rewrite Bool.orb_true_r. reflexivity.
    + assert (Hl : merge_go acc ch (x :: a) (y :: b) =
                   match fact_cmp x y with
                   | Lt => merge_go (x :: acc) true a (y :: b)
                   | Eq => merge_go (x :: acc) ch a b
                   | Gt => merge_go (y :: acc) ch (x :: a) b
                   end).
      { cbn [merge_go mg_step]. destruct (fact_cmp x y); reflexivity. }
      rewrite Hl.
      change (merge_ref (x :: a) (y :: b)) with
        (match fact_cmp x y with
         | Lt => let (m, _) := merge_ref a (y :: b) in (x :: m, true)
         | Eq => let (m, c) := merge_ref a b in (x :: m, c)
         | Gt => let (m, c) := merge_ref (x :: a) b in (y :: m, c)
         end).
      destruct (fact_cmp x y).
      * rewrite IHa. destruct (merge_ref a b) as [m c]. reflexivity.
      * rewrite IHa. destruct (merge_ref a (y :: b)) as [m c]. cbn [fst snd]. rewrite Bool.orb_true_r. reflexivity.
      * rewrite IHb. destruct (merge_ref (x :: a) b) as [m c]. reflexivity.
Qed.

Lemma merge_eq : forall a b, merge a b = merge_ref a b.
Proof. intros a b. unfold merge. rewrite merge_go_spec. destruct (merge_ref a b). reflexivity. Qed.

Arguments merge : simpl never.

Definition add_facts (fs : db) (d : db) : db := fst (merge (norm fs) d).

(** The facts of [a] missing from [b]; linear when both are sorted. By
    plain recursion: what [fresh] computes ([fresh_eq]). *)
Fixpoint fresh_ref (a : db) : db -> db :=
  match a with
  | [] => fun _ => []
  | x :: a' =>
      fix fresh_b (b : db) : db :=
        match b with
        | [] => a
        | y :: b' =>
            match fact_cmp x y with
            | Lt => x :: fresh_ref a' b
            | Eq => fresh_ref a' b'
            | Gt => fresh_b b'
            end
        end
  end.

(** Passes the facts of [b] that go before [x]; then [x] is missing from
    [b] ([FrKeep]: the rest of [b] starts after it), is the next fact of [b]
    ([FrDrop]: the rest after it), or [b] has none left ([FrDone]). *)
Inductive fr_res : Type :=
| FrDone
| FrKeep (b : db)
| FrDrop (b : db).

Fixpoint fr_step (x : fact) (b : db) : fr_res :=
  match b with
  | [] => FrDone
  | y :: b' =>
      match fact_cmp x y with
      | Lt => FrKeep b
      | Eq => FrDrop b'
      | Gt => fr_step x b'
      end
  end.

(** [fresh] in loops: the facts kept so far onto [acc] in reverse; once [b]
    has none left, the rest of [a] is laid after them as it is. *)
Fixpoint fresh_go (acc a b : db) : db :=
  match a with
  | [] => rev_append acc []
  | x :: a' =>
      match fr_step x b with
      | FrDone => rev_append acc a
      | FrKeep b' => fresh_go (x :: acc) a' b'
      | FrDrop b' => fresh_go acc a' b'
      end
  end.

Definition fresh (a b : db) : db := fresh_go [] a b.

Lemma fresh_go_spec : forall a acc b, fresh_go acc a b = rev_append acc (fresh_ref a b).
Proof.
  induction a as [|x a IHa]; intros acc b; [reflexivity |].
  revert acc. induction b as [|y b IHb]; intros acc; [reflexivity |].
  assert (Hl : fresh_go acc (x :: a) (y :: b) =
               match fact_cmp x y with
               | Lt => fresh_go (x :: acc) a (y :: b) | Eq => fresh_go acc a b | Gt => fresh_go acc (x :: a) b
               end).
  { cbn [fresh_go fr_step]. destruct (fact_cmp x y); reflexivity. }
  rewrite Hl.
  change (fresh_ref (x :: a) (y :: b)) with
    (match fact_cmp x y with
     | Lt => x :: fresh_ref a (y :: b) | Eq => fresh_ref a b | Gt => fresh_ref (x :: a) b end).
  destruct (fact_cmp x y).
  - rewrite IHa. reflexivity.
  - rewrite IHa. reflexivity.
  - apply IHb.
Qed.

Lemma fresh_eq : forall a b, fresh a b = fresh_ref a b.
Proof. intros a b. unfold fresh. apply fresh_go_spec. Qed.

Arguments fresh : simpl never.

(** Applies each rule of [rs] to [src] and adds the results to [acc], one rule
    at a time (so each rule's already-sorted output merges linearly); also
    says whether anything new was added. *)
(** ** Copy rules

    [R(x1, ..., xn) :- R(x1, ..., xn)] with distinct variables (typically
    [next R(...) :- R(...)], carrying a relation over) outputs exactly the
    [R] facts of arity [n], so it is computed as a filter. *)

Fixpoint pvars (ps : list pat) : option (list string) :=
  match ps with
  | [] => Some []
  | PVar x :: ps' => match pvars ps' with Some xs => Some (x :: xs) | None => None end
  | _ => None
  end.

Fixpoint evars (es : list expr) : option (list string) :=
  match es with
  | [] => Some []
  | EVar x :: es' => match evars es' with Some xs => Some (x :: xs) | None => None end
  | _ => None
  end.

Fixpoint distinct (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: xs' => negb (existsb (String.eqb x) xs') && distinct xs'
  end.

Definition copy_of (r : rule) : option (rel * nat) :=
  match ragg r, body r with
  | None, [LPos x ps] =>
      match pvars ps, evars (head_args r) with
      | Some xs, Some ys =>
          if String.eqb (head r) x && distinct xs
             && (if list_eq_dec string_dec xs ys then true else false)
          then Some (x, length xs) else None
      | _, _ => None
      end
  | _, _ => None
  end.

Definition copy_out (src : db) (x : rel) (n : nat) : db :=
  filter_rel (fun y => String.eqb y x) (fun f => Nat.eqb (length (snd f)) n) src.

(** A rule's output: copy rules by filtering, the rest by evaluation. *)
Definition rule_out (src : db) (r : rule) : db :=
  match copy_of r with
  | Some (x, n) => copy_out src x n
  | None => apply_rule src r
  end.

Definition apply_all (src : db) (rs : list rule) (acc : db) : db * bool :=
  fold_left (fun (st : db * bool) r =>
    let (l, ch) := st in
    let (l', ch') := merge (norm (rule_out src r)) l in (l', orb ch ch')) rs (acc, false).

(** Does some rule read a relation that the stratum itself defines? If not,
    one round of rule application already reaches the fixpoint. *)
Definition reads_own (rs : list rule) : bool :=
  let hs := heads rs in
  existsb (fun r =>
    existsb (fun l =>
      match l with
      | LPos x _ | LNeg x _ => mem x hs
      | _ => false
      end) (body r)) rs.

(** Iteration of one stratum to its fixpoint. [None] means the fuel ran out;
    [Termination.v] shows enough fuel always exists for checked programs. *)
Fixpoint saturate_ref (fuel : nat) (rs : list rule) (d : db) : option db :=
  match fuel with
  | O => None
  | S n =>
      let (d', ch) := apply_all d rs d in
      if negb (reads_own rs) then Some d'
      else if ch then saturate_ref n rs d' else Some d
  end.

(** ** Saturation with a per-stratum index

    Relations a stratum does not define never change while it saturates. So
    their join index is built once, and rules that read only such relations
    are applied in the first round only. [Safety.saturate_eq] shows this
    computes exactly [saturate_ref]. *)

Definition frozen_rel (rs : list rule) (x : rel) : bool := negb (mem x (heads rs)).

Definition body_frozen (rs : list rule) (r : rule) : bool :=
  forallb (fun l => match l with LPos x _ | LNeg x _ => frozen_rel rs x | _ => true end) (body r).

Definition stratum_ix_rels (rs : list rule) : list rel :=
  filter (frozen_rel rs) (flat_map (fun r => ix_rels [] (body r)) rs).

(** The frozen relations a stratum reads: their slices are indexed. *)
Definition stratum_rd_rels (rs : list rule) : list rel :=
  filter (frozen_rel rs) (flat_map (fun r => body_rels (body r)) rs).

(** A rule's output, from a given list of body solutions. *)
Definition plain_of (sl : list env) (r : rule) : db :=
  flat_map (fun E =>
    match eval_exprs E (head_args r) with Some vs => [(head r, vs)] | None => [] end) sl.

Definition pairs_of (sl : list env) (r : rule) (e : expr) : list (list value * value) :=
  flat_map (fun E =>
    match eval_exprs E (head_args r), eval E e with
    | Some k, Some v => [(k, v)]
    | _, _ => []
    end) sl.

Definition rule_of (sl : list env) (r : rule) : db :=
  match ragg r with
  | None => plain_of sl r
  | Some e => apply_agg_ps (head r) (pairs_of sl r e)
  end.

Definition sols_c (rels : list rel) (ix : index) (d : db) (r : rule) : list env :=
  match filter (fun x => mem x rels) (ix_rels [] (body r)),
        filter (fun x => mem x (ix_srels ix)) (body_rels (body r)) with
  | [], [] => eval_body d (body r) []
  | rels', srels' => eval_body_ix rels' srels' ix d (body r) []
  end.

(** A copy rule's output from the relation's slice when the index has it. *)
Definition copy_out_ix (ix : index) (src : db) (x : rel) (n : nat) : db :=
  if mem x (ix_srels ix) then filter (fun f => Nat.eqb (length (snd f)) n) (rel_find x ix)
  else copy_out src x n.

Definition fast_out (rels : list rel) (ix : index) (src : db) (r : rule) : db :=
  match copy_of r with
  | Some (x, n) => copy_out_ix ix src x n
  | None => rule_of (sols_c rels ix src r) r
  end.

(** ** Semi-naive rounds

    After the first round, a rule with exactly one positive literal on the
    stratum's own relations (and none negated) only needs the facts produced
    by the previous round for that literal: any solution using an older fact
    was already found. Such "linear" rules are evaluated over [delta ++ frz],
    where [frz] holds the stratum's frozen facts. Rules reading only frozen
    relations are skipped after round one. [Safety.saturate_eq] shows this
    computes exactly [saturate_ref]. *)

Fixpoint count_own (own : rel -> bool) (ls : list literal) : nat :=
  match ls with
  | [] => 0
  | LPos x _ :: ls' => (if own x then 1 else 0) + count_own own ls'
  | _ :: ls' => count_own own ls'
  end.

Definition own_neg (own : rel -> bool) (ls : list literal) : bool :=
  existsb (fun l => match l with LNeg x _ => own x | _ => false end) ls.

Definition linear (rs : list rule) (r : rule) : bool :=
  let own := fun x => mem x (heads rs) in
  match ragg r with
  | None => Nat.eqb (count_own own (body r)) 1 && negb (own_neg own (body r))
  | Some _ => false
  end.

(** What a rule contributes in a round; [None] means "skip". *)
Definition contrib (rels : list rel) (ix : index) (rs : list rule) (frz : db)
    (delta : option db) (src : db) (r : rule) : option db :=
  match delta with
  | None => Some (fast_out rels ix src r)
  | Some dl =>
      if body_frozen rs r then None
      else Some (fast_out rels ix (if linear rs r then dl ++ frz else src) r)
  end.

Definition sn_step (c : rule -> option db) (st : db * bool * db) (r : rule) : db * bool * db :=
  match c r with
  | None => st
  | Some x =>
      let '(l, ch, nd) := st in
      let out := norm x in
      (* only facts new to the database feed the next round *)
      let (l', ch') := merge out l in (l', orb ch ch', fresh out l ++ nd)
  end.

(** One round: the new database, whether it grew, and what was produced. *)
Definition apply_all_sn (rels : list rel) (ix : index) (rs : list rule) (frz : db)
    (delta : option db) (src : db) : db * bool * db :=
  fold_left (sn_step (contrib rels ix rs frz delta src)) rs (src, false, []).

Fixpoint sat_loop (fuel : nat) (rels : list rel) (ix : index) (rs : list rule)
    (frz : db) (delta : option db) (d : db) : option db :=
  match fuel with
  | O => None
  | S n =>
      let '(d', ch, nd) := apply_all_sn rels ix rs frz delta d in
      if negb (reads_own rs) then Some d'
      else if ch then sat_loop n rels ix rs frz (Some nd) d' else Some d
  end.

(** The rounds of a recursive stratum with its database kept in two parts:
    [own], the facts of the stratum's own relations (all that rounds add to),
    and [frz], the rest, which never changes. New facts are merged into [own]
    only, instead of into the whole database; the parts are merged once at the
    end. [Safety.sat_split_eq] shows this computes what [sat_loop] does. *)
Fixpoint sat_split (fuel : nat) (rels : list rel) (ix : index) (rs : list rule)
    (frz : db) (delta : option db) (own : db) : option db :=
  match fuel with
  | O => None
  | S n =>
      let '(own', ch, nd) := fold_left (sn_step (contrib rels ix rs frz delta (own ++ frz))) rs (own, false, []) in
      if ch then sat_split n rels ix rs frz (Some nd) own' else Some (fst (merge own frz))
  end.

Definition saturate (fuel : nat) (rs : list rule) (d : db) : option db :=
  let rels := stratum_ix_rels rs in
  let ix := build_index rels (stratum_rd_rels rs) d in
  if reads_own rs then
    (* Only recursive strata run more than one round and need the frozen facts. *)
    if sorted_b d then
      sat_split fuel rels ix rs (filter_rel (frozen_rel rs) (fun _ => true) d) None
                (filter_rel (fun x => negb (frozen_rel rs x)) (fun _ => true) d)
    else saturate_ref fuel rs d
  else sat_loop fuel rels ix rs [] None d.

Fixpoint run_strata (fuel : nat) (ss : list (list rule)) (d : db) : option db :=
  match ss with
  | [] => Some d
  | s :: ss' =>
      match saturate fuel s d with
      | Some d' => run_strata fuel ss' d'
      | None => None
      end
  end.

(** ** Strata over a relation map

    Most strata read no relation they define: one round of their rules
    reaches the fixpoint, and every relation they read is final. Such strata
    are evaluated against a relation map of the whole database, kept up to
    date by adding each stratum's new facts, instead of an index rebuilt from
    the whole database for every stratum. Their new facts are kept aside and
    merged into the database once, after the last stratum (or before a
    recursive stratum, which runs through [saturate]).
    [Safety.run_strata_p_spec] shows this computes exactly [run_strata]. *)

(** Adds a sorted run of facts under a key, merged with the facts already there. *)
Definition rm_merge (m : rmap) (kr : value * list fact) : rmap :=
  RMap.add (fst kr) (Rows (fst (merge (snd kr) (rm_get m (fst kr)))), None) m.

Definition rm_add (fs : db) (m : rmap) : rmap := fold_left rm_merge (key_runs rel_key (norm fs)) m.

(** A rule's output from a relation map that has every relation the rule
    reads (and the first-key indexes it uses): copy rules take their
    relation's facts, other rules are evaluated through the map only.
    [Safety.flat_out_iff] shows this is [rule_out]. *)
Definition flat_out (m : rmap) (r : rule) : db :=
  match copy_of r with
  | Some (x, n) => filter (fun f => Nat.eqb (length (snd f)) n) (rm_get m (VStr x))
  | None => rule_of (eval_body_ix (ix_rels [] (body r)) (body_rels (body r)) (mk_index m []) [] (body r) []) r
  end.

Definition rules_ix_rels (rs : list rule) : list rel := flat_map (fun r => ix_rels [] (body r)) rs.

(** [d0] plus [pend] is the database; [m] maps it. *)
Fixpoint run_strata_p (fuel : nat) (ss : list (list rule)) (d0 pend : db) (m : rmap)
    : option (db * rmap) :=
  match ss with
  | [] => Some (fst (merge (norm pend) d0), m)
  | s :: ss' =>
      if reads_own s then
        match saturate fuel s (fst (merge (norm pend) d0)) with
        | Some d' => run_strata_p fuel ss' d' [] (rm_add (filter_rel (fun x => mem x (heads s)) (fun _ => true) d') m)
        | None => None
        end
      else
        match fuel with
        | O => None
        | S _ =>
            let m1 := rm_index (rules_ix_rels s) m in
            let out := flat_map (flat_out m1) s in
            run_strata_p fuel ss' d0 (out ++ pend) (rm_add out m1)
        end
  end.

(** All strata, and a relation map of the result. The pending facts are
    merged in order, so this needs a sorted database (which ticks always
    have); otherwise it falls back to [run_strata]. *)
Definition strata_m (fuel : nat) (ss : list (list rule)) (d0 : db) : option (db * rmap) :=
  if sorted_b d0 then run_strata_p fuel ss d0 [] (build_rmap d0)
  else match run_strata fuel ss d0 with Some d => Some (d, build_rmap d) | None => None end.

(** Rules by head relation, last relation first: merging their outputs into
    a sorted database one rule at a time then mostly adds in front. *)
Module RuleOrder <: Orders.TotalLeBool'.
  Definition t := rule.
  Definition leb (a b : rule) : bool := match str_cmp (head b) (head a) with Gt => false | _ => true end.
  Theorem leb_total : forall a b, leb a b = true \/ leb b a = true.
  Proof.
    intros a b. unfold leb. rewrite (str_cmp_antisym (head a) (head b)).
    destruct (str_cmp (head a) (head b)); auto.
  Qed.
End RuleOrder.

Module RuleSort := Sort RuleOrder.

(** The next state: every [next] rule applied to the final database,
    through [m], a relation map of it. [Safety.next_state_m_eq] shows this
    is [apply_all]. *)
Definition next_state_m (rs : list rule) (m : rmap) : db :=
  let m1 := rm_index (rules_ix_rels rs) m in
  fst (fold_left (fun (st : db * bool) r =>
    let (l, ch) := st in
    let (l', ch') := merge (norm (flat_out m1 r)) l in (l', orb ch ch')) (RuleSort.sort rs) ([], false)).

Definition has_role (D : list reldecl) (ro : role) (f : fact) : bool :=
  match find_decl D (fst f) with
  | Some dcl => role_eqb (rrole dcl) ro
  | None => false
  end.

(** The output facts of a database. *)
Definition outputs (D : list reldecl) (d : db) : db :=
  filter_rel (fun x => has_role D Output (x, [])) (fun _ => true) d.

(** One reaction of the program: from the carried-over [state] and this tick's
    [inputs], compute the next state and the outputs handed to the platform.
    States produced by [tick] are strictly sorted
    ([Termination.tick_state_sorted]), which keeps adding the inputs linear. *)
Definition tick (fuel : nat) (p : prog) (state inputs : db) : option (db * db) :=
  match strata_m fuel (strata p) (add_facts inputs state) with
  | Some (d, m) =>
      let outs := outputs (decls p) d in
      let state' := next_state_m (next_rules p) m in
      Some (state', outs)
  | None => None
  end.
