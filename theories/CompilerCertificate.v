(** A closed certificate checker. Only successful, structurally checked rows
    enter its tables. Missing entries are failure; there is no compilation
    fallback. Native transport graph identities are not used here. *)
From Stdlib Require Import List Bool Lia ZArith NArith String.
From OC Require Import Types Expr Rules Plan Gir GirGen WasmSub GirWasm GirWasmReclaim GirWasmExport
  CompilerEquations CompilerEquationsProof CompilerRootProof CompilerCertificateEq.
Import ListNotations.

Record expr_query := ExprQuery {
  cq_slots : nat; cq_positions : list nat; cq_term : ctree
}.
Record wasm_query := WasmQuery {
  cq_globals : list (gty * nat); cq_locals : list (gty * nat);
  cq_expression : ge; cq_before : GirWasm.cst
}.
Definition wasm_answer := (gty * list instr * GirWasm.cst)%type.
Definition expr_query_dec : forall a b : expr_query, {a=b}+{a<>b}.
Proof. decide equality; auto using Nat.eq_dec, list_eq_dec, ctree_dec. Defined.
Definition rule_query_dec : forall a b : cctx * rule, {a=b}+{a<>b}.
Proof. decide equality; auto using cctx_dec, rule_dec. Defined.
Definition wasm_query_dec : forall a b : wasm_query, {a=b}+{a<>b}.
Proof. decide equality; auto using ge_dec, cst_dec;
  apply list_eq_dec; decide equality; auto using gty_dec, Nat.eq_dec.
Defined.
Definition wasm_answer_dec : forall a b : wasm_answer, {a=b}+{a<>b}.
Proof. decide equality; auto using cst_dec, gty_dec, instr_dec, list_eq_dec.
  decide equality; auto using gty_dec, instr_dec, list_eq_dec.
Defined.

Inductive compiler_row :=
| ExprRow (q : expr_query) (answer : option ge)
| RuleRow (q : cctx * rule) (answer : option ge)
| WasmRow (q : wasm_query) (answer : option wasm_answer).
Record compiler_table := CompilerTable {
  ct_expr : list (expr_query * ge);
  ct_rule : list ((cctx * rule) * ge);
  ct_wasm : list (wasm_query * wasm_answer)
}.
Definition empty_compiler_table := CompilerTable [] [] [].

Fixpoint certified_lookup {K V} (eq_dec : forall a b : K, {a=b}+{a<>b})
    (q : K) (xs : list (K * V)) : option V :=
  match xs with
  | [] => None
  | (k,v)::rest => if eq_dec q k then Some v else certified_lookup eq_dec q rest
  end.
Lemma certified_lookup_sound {K V} eq_dec (P : K -> V -> Prop) xs :
  Forall (fun kv => P (fst kv) (snd kv)) xs -> forall q v,
  @certified_lookup K V eq_dec q xs = Some v -> P q v.
Proof.
  intros H; induction H as [|[k a] rest Ha Hr IH]; intros q v E;
    cbn [certified_lookup] in E; [discriminate|].
  destruct (eq_dec q k) as [->|]; [injection E as <-; exact Ha|eauto].
Qed.

Definition positions (ns : nat) (pos : nat -> nat) := map pos (List.seq 0 ns).
Definition position ps i := nth i ps 0.
Definition expression_lookup t ns pos e :=
  certified_lookup expr_query_dec (ExprQuery ns (positions ns pos) e) (ct_expr t).
Definition rule_lookup t C r := certified_lookup rule_query_dec (C,r) (ct_rule t).
Definition wasm_lookup t G R e c :=
  certified_lookup wasm_query_dec (WasmQuery G R e c) (ct_wasm t).

Definition scope_equal ns (p q : nat -> nat) := forall i, i < ns -> p i = q i.
Lemma scope_equal_lift ns p q : scope_equal ns p q -> scope_equal (S ns) (lift p) (lift q).
Proof. intros H [|i] Hi; cbn [lift]; [reflexivity|f_equal; apply H; lia]. Qed.

Lemma cg_expr_scope e : forall ns p q, scope_equal ns p q -> cg_expr ns p e = cg_expr ns q e.
Proof.
  induction e; intros ns p q H; cbn [cg_expr]; try reflexivity.
  all: try (destruct (Nat.ltb i ns) eqn:E; [apply Nat.ltb_lt in E; rewrite (H i E)|]; reflexivity).
  all: repeat match goal with
    | IH : forall n a b, scope_equal n a b -> cg_expr n a ?x = cg_expr n b ?x,
      Hs : scope_equal ?ns ?p ?q
      |- context [cg_expr ?ns ?p ?x] => rewrite (IH ns p q Hs)
    | IH : forall n a b, scope_equal n a b -> cg_expr n a ?x = cg_expr n b ?x,
      Hs : scope_equal ?ns ?p ?q
      |- context [cg_expr (S ?ns) (lift ?p) ?x] => rewrite (IH (S ns) (lift p) (lift q) (scope_equal_lift ns p q Hs))
    | IH : forall n a b, scope_equal n a b -> cg_expr n a ?x = cg_expr n b ?x,
      Hs : scope_equal ?ns ?p ?q
      |- context [cg_expr (S (S ?ns)) (lift (lift ?p)) ?x] =>
        rewrite (IH (S (S ns)) (lift (lift p)) (lift (lift q))
          (scope_equal_lift (S ns) (lift p) (lift q) (scope_equal_lift ns p q Hs)))
    end; reflexivity.
Qed.

Lemma position_seq n start pos i : i < n ->
  nth i (map pos (List.seq start n)) 0 = pos (start + i).
Proof.
  revert start i; induction n; intros start [|i] H; [lia|lia| |]; cbn [List.seq map nth].
  - now rewrite Nat.add_0_r.
  - rewrite IHn by lia. f_equal. lia.
Qed.
Lemma positions_scope ns pos : scope_equal ns (position (positions ns pos)) pos.
Proof. intros i H; unfold position, positions. rewrite position_seq by exact H. reflexivity. Qed.

Definition expr_entry_sound q x :=
  cg_expr (cq_slots q) (position (cq_positions q)) (cq_term q) = Some x.
Definition rule_entry_sound q x := cg_rule (fst q) (snd q) = Some x.
Definition wasm_entry_sound L db q x :=
  GirWasm.cexp L db (cq_globals q) (cq_locals q) (cq_expression q) (cq_before q) = Some x.
Definition table_sound L db t :=
  Forall (fun kv => expr_entry_sound (fst kv) (snd kv)) (ct_expr t) /\
  Forall (fun kv => rule_entry_sound (fst kv) (snd kv)) (ct_rule t) /\
  Forall (fun kv => wasm_entry_sound L db (fst kv) (snd kv)) (ct_wasm t).

Lemma expression_lookup_sound L db t : table_sound L db t -> expr_refines (expression_lookup t) cg_expr.
Proof.
  intros [H _] ns pos e v E.
  apply (certified_lookup_sound _ expr_entry_sound _ H) in E.
  unfold expr_entry_sound in E; cbn in E.
  rewrite (cg_expr_scope e ns (position (positions ns pos)) pos (positions_scope ns pos)) in E.
  exact E.
Qed.
Lemma rule_lookup_sound L db t : table_sound L db t -> rule_refines (rule_lookup t) cg_rule.
Proof. intros [_ [H _]] C r v E. exact (certified_lookup_sound _ rule_entry_sound _ H _ _ E). Qed.
Lemma wasm_lookup_sound L db t : table_sound L db t -> wasm_refines (wasm_lookup t) (GirWasm.cexp L db).
Proof. intros [_ [_ H]] G R e c v E. exact (certified_lookup_sound _ (wasm_entry_sound L db) _ H _ _ E). Qed.

Definition check_compiler_row L db t row : option compiler_table :=
  match row with
  | ExprRow q (Some x) =>
      if Nat.eqb (List.length (cq_positions q)) (cq_slots q) then
      match cert_cg_expr (expression_lookup t) (cq_slots q) (position (cq_positions q)) (cq_term q) with
      | Some actual => if ge_dec actual x then Some (CompilerTable ((q,x)::ct_expr t) (ct_rule t) (ct_wasm t)) else None
      | None => None end else None
  | RuleRow q (Some x) =>
      match cert_cg_rule (expression_lookup t) (fst q) (snd q) with
      | Some actual => if ge_dec actual x then Some (CompilerTable (ct_expr t) ((q,x)::ct_rule t) (ct_wasm t)) else None
      | None => None end
  | WasmRow q (Some x) =>
      match cert_cexp L db (wasm_lookup t) (cq_globals q) (cq_locals q) (cq_expression q) (cq_before q) with
      | Some actual => if wasm_answer_dec actual x then Some (CompilerTable (ct_expr t) (ct_rule t) ((q,x)::ct_wasm t)) else None
      | None => None end
  | _ => None
  end.

Theorem check_compiler_row_sound L db t row t' : table_sound L db t ->
  check_compiler_row L db t row = Some t' -> table_sound L db t'.
Proof.
  intros H E. destruct row as [q [x|]|q [x|]|q [x|]]; cbn [check_compiler_row] in E; try discriminate.
  - destruct (Nat.eqb _ _) eqn:Len; [|discriminate].
    destruct (cert_cg_expr _ _ _ _) as [actual|] eqn:Step; [|discriminate].
    destruct (ge_dec actual x) as [->|]; [|discriminate]. injection E as <-.
    pose proof (cert_cg_expr_mono _ _ (expression_lookup_sound L db t H) _ _ _ _ Step) as S.
    rewrite cert_cg_expr_reference in S.
    destruct H as [A [B C]]. split; [constructor; assumption|auto].
  - destruct (cert_cg_rule _ _ _) as [actual|] eqn:Step; [|discriminate].
    destruct (ge_dec actual x) as [->|]; [|discriminate]. injection E as <-.
    pose proof (cert_cg_rule_sound _ (expression_lookup_sound L db t H) _ _ _ Step) as S.
    destruct H as [A [B C]]. split; [exact A|split; [constructor; assumption|exact C]].
  - destruct (cert_cexp _ _ _ _ _ _ _) as [actual|] eqn:Step; [|discriminate].
    destruct (wasm_answer_dec actual x) as [->|]; [|discriminate]. injection E as <-.
    pose proof (cert_cexp_mono L db _ _ (wasm_lookup_sound L db t H) _ _ _ _ _ Step) as S.
    rewrite cert_cexp_reference in S.
    destruct H as [A [B C]]. split; [exact A|split; [exact B|constructor; assumption]].
Qed.

Fixpoint check_compiler_rows L db rows t : option compiler_table :=
  match rows with
  | [] => Some t
  | row::rest => match check_compiler_row L db t row with
      | Some t' => check_compiler_rows L db rest t' | None => None end
  end.
Theorem check_compiler_rows_sound L db rows : forall t t', table_sound L db t ->
  check_compiler_rows L db rows t = Some t' -> table_sound L db t'.
Proof.
  induction rows; intros t t' H E; cbn [check_compiler_rows] in E.
  - injection E as <-; exact H.
  - destruct (check_compiler_row L db t a) as [u|] eqn:Step; [|discriminate].
    eapply IHrows; [eapply check_compiler_row_sound; eauto|exact E].
Qed.

Definition relation_schemas p rs := all_some (map (cols (decls p)) rs).
Definition check_compiler_roots L fuel p t g m : bool :=
  match cert_gen (rule_lookup t) fuel p with
  | Some actual => if gcode_dec actual g then
      match relation_schemas p (gc_rels g), relation_schemas p (gc_outs g ++ gc_states g) with
      | Some ins, Some outs =>
          match cert_compile_tick (wasm_lookup t) L 0 (gc_prog g) ins outs with
          | Some actual => if wmodule_dec actual m then true else false
          | None => false end
      | _, _ => false end
    else false
  | None => false end.

Theorem check_compiler_roots_sound L fuel p t g m : table_sound L (heap_base 0) t ->
  check_compiler_roots L fuel p t g m = true ->
  gen fuel p = Some g /\ exists ins outs,
    relation_schemas p (gc_rels g) = Some ins /\
    relation_schemas p (gc_outs g ++ gc_states g) = Some outs /\
    compile_tick L 0 (gc_prog g) ins outs = Some m.
Proof.
  intros H E. unfold check_compiler_roots in E.
  destruct (cert_gen _ _ _) as [actual|] eqn:G; [|discriminate].
  destruct (gcode_dec actual g) as [->|]; [|discriminate].
  destruct (relation_schemas p (gc_rels g)) as [ins|] eqn:I; [|discriminate].
  destruct (relation_schemas p (gc_outs g ++ gc_states g)) as [outs|] eqn:O; [|discriminate].
  destruct (cert_compile_tick _ _ _ _ _ _) as [actual|] eqn:M; [|discriminate].
  destruct (wmodule_dec actual m) as [->|]; [|discriminate].
  split; [eapply cert_gen_sound; [eapply rule_lookup_sound; exact H|exact G]|].
  exists ins, outs. repeat split; try assumption.
  eapply cert_compile_tick_sound; [eapply wasm_lookup_sound; exact H|exact M].
Qed.

Definition check_compiler L fuel p rows g m : bool :=
  match check_compiler_rows L (heap_base 0) rows empty_compiler_table with
  | Some t => check_compiler_roots L fuel p t g m | None => false end.

Theorem check_compiler_sound L fuel p rows g m : check_compiler L fuel p rows g m = true ->
  gen fuel p = Some g /\ exists ins outs,
    relation_schemas p (gc_rels g) = Some ins /\
    relation_schemas p (gc_outs g ++ gc_states g) = Some outs /\
    compile_tick L 0 (gc_prog g) ins outs = Some m.
Proof.
  unfold check_compiler. destruct (check_compiler_rows _ _ _ _) as [t|] eqn:T; [|discriminate].
  apply check_compiler_roots_sound. eapply check_compiler_rows_sound; [|exact T].
  repeat split; constructor.
Qed.

Lemma all_some_map_length {A B} (f : A -> option B) xs ys :
  all_some (map f xs) = Some ys -> List.length ys = List.length xs.
Proof.
  revert ys; induction xs; intros ys H; cbn [map all_some] in H.
  - injection H as <-; reflexivity.
  - destruct (f a); [|discriminate]. destruct (all_some (map f xs)) as [ys'|] eqn:E; [|discriminate].
    injection H as <-; cbn; f_equal; auto.
Qed.

Definition check_carried_compiler_roots L fuel p t k m : bool :=
  match cert_genh_checked (rule_lookup t) fuel p with
  | Some actual => if gcodec_dec actual k then
      match relation_schemas p (gk_rels k), relation_schemas p (gk_states k), relation_schemas p (gk_outs k) with
      | Some ins, Some sts, Some outs =>
          if forallb (forallb GirWasm.flat_col) sts then
            match cert_compile_carried (wasm_lookup t) L (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts) with
            | Some base_m =>
                let with_r := match add_reclaim base_m sts with Some m' => m' | None => base_m end in
                let final_m := add_export with_r ("ctop"%string, EGlobal 1) in
                if wmodule_dec final_m m then true else false
            | None => false end
          else false
      | _, _, _ => false end
    else false
  | None => false end.

Theorem check_carried_compiler_roots_sound L fuel p t k m :
  table_sound L (heap_base (List.length (gk_states k))) t ->
  check_carried_compiler_roots L fuel p t k m = true ->
  genh_checked fuel p = Some k /\ exists ins sts outs base_m,
    relation_schemas p (gk_rels k) = Some ins /\
    relation_schemas p (gk_states k) = Some sts /\
    relation_schemas p (gk_outs k) = Some outs /\
    forallb (forallb GirWasm.flat_col) sts = true /\
    compile_carried L (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts) = Some base_m /\
    add_export (match add_reclaim base_m sts with Some m' => m' | None => base_m end) ("ctop"%string, EGlobal 1) = m.
Proof.
  intros H E. unfold check_carried_compiler_roots in E.
  destruct (cert_genh_checked _ _ _) as [actual|] eqn:G; [|discriminate].
  destruct (gcodec_dec actual k) as [->|]; [|discriminate].
  destruct (relation_schemas p (gk_rels k)) as [ins|] eqn:I; [|discriminate].
  destruct (relation_schemas p (gk_states k)) as [sts|] eqn:S; [|discriminate].
  destruct (relation_schemas p (gk_outs k)) as [outs|] eqn:O; [|discriminate].
  destruct (forallb (forallb GirWasm.flat_col) sts) eqn:Flat; [|discriminate].
  destruct (cert_compile_carried _ _ _ _ _ _ _ _) as [base_m|] eqn:M; [|discriminate].
  set (with_r := match add_reclaim base_m sts with Some m' => m' | None => base_m end) in *.
  set (final_m := add_export with_r ("ctop"%string, EGlobal 1)) in *.
  destruct (wmodule_dec final_m m) as [<-|]; [|discriminate].
  split; [eapply cert_genh_checked_sound; [eapply rule_lookup_sound; exact H | exact G]|].
  exists ins, sts, outs, base_m. repeat split; try assumption; try reflexivity.
  assert (Len : List.length sts = List.length (gk_states k)) by (eapply all_some_map_length; exact S).
  eapply cert_compile_carried_sound; [rewrite Len; eapply wasm_lookup_sound; exact H | exact M].
Qed.

Definition check_carried_compiler L fuel p rows k m : bool :=
  match check_compiler_rows L (heap_base (List.length (gk_states k))) rows empty_compiler_table with
  | Some t => check_carried_compiler_roots L fuel p t k m | None => false end.

Theorem check_carried_compiler_sound L fuel p rows k m :
  check_carried_compiler L fuel p rows k m = true ->
  genh_checked fuel p = Some k /\ exists ins sts outs base_m,
    relation_schemas p (gk_rels k) = Some ins /\
    relation_schemas p (gk_states k) = Some sts /\
    relation_schemas p (gk_outs k) = Some outs /\
    forallb (forallb GirWasm.flat_col) sts = true /\
    compile_carried L (gk_step k) (gk_load k) (gk_dump k) ins sts (outs ++ sts ++ sts) = Some base_m /\
    add_export (match add_reclaim base_m sts with Some m' => m' | None => base_m end) ("ctop"%string, EGlobal 1) = m.
Proof.
  unfold check_carried_compiler. destruct (check_compiler_rows _ _ _ _) as [t|] eqn:T; [|discriminate].
  apply check_carried_compiler_roots_sound. eapply check_compiler_rows_sound; [|exact T].
  repeat split; constructor.
Qed.
