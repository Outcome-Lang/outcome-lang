(** Streaming equality with the canonical encoder, without allocating a second
    whole binary. Length-indexed concatenation trees hold scalar byte chunks;
    the length invariant is proved and erased during extraction. *)
From Stdlib Require Import List Bool Lia ZArith NArith.
From Stdlib Require Import Strings.Byte.
From OC Require Import WasmSub WasmSubEncode.
Import ListNotations.

Inductive wire := WBytes (bs : list byte) | WCat (a b : wire).
Fixpoint wire_bytes w := match w with WBytes bs => bs | WCat a b => wire_bytes a ++ wire_bytes b end.
Record packet := Packet {
  packet_wire : wire;
  packet_length : nat;
  packet_length_ok : packet_length = List.length (wire_bytes packet_wire)
}.
Definition packet_bytes p := wire_bytes (packet_wire p).
Definition bytes_packet bs := Packet (WBytes bs) (List.length bs) eq_refl.
Definition cat_packet (a b : packet) : packet.
Proof.
  refine (Packet (WCat (packet_wire a) (packet_wire b)) (packet_length a + packet_length b) _).
  cbn. rewrite length_app, (packet_length_ok a), (packet_length_ok b). reflexivity.
Defined.
Lemma packet_cat_bytes a b : packet_bytes (cat_packet a b) = packet_bytes a ++ packet_bytes b.
Proof. reflexivity. Qed.
Definition sized_packet p := cat_packet (bytes_packet (ulebn (packet_length p))) p.
Definition section_packet id p := cat_packet (bytes_packet [b id]) (sized_packet p).
Lemma sized_packet_bytes p : packet_bytes (sized_packet p) = ulebn (List.length (packet_bytes p)) ++ packet_bytes p.
Proof. unfold sized_packet. rewrite packet_cat_bytes, packet_length_ok. reflexivity. Qed.
Lemma section_packet_bytes id p : packet_bytes (section_packet id p) = section id (packet_bytes p).
Proof. unfold section_packet, section. rewrite packet_cat_bytes, sized_packet_bytes. reflexivity. Qed.

Fixpoint consume_bytes expected input : option (list byte) :=
  match expected, input with
  | [], _ => Some input
  | a::rest, b::more => if byte_eq_dec a b then consume_bytes rest more else None
  | _, _ => None end.
Lemma consume_bytes_sound expected : forall input rest,
  consume_bytes expected input = Some rest -> input = expected ++ rest.
Proof.
  induction expected; intros input rest E; cbn [consume_bytes] in E.
  - injection E as <-; reflexivity.
  - destruct input; [discriminate|]. destruct (byte_eq_dec a b) as [->|]; [|discriminate].
    cbn. f_equal. eauto.
Qed.
Fixpoint consume_wire w input : option (list byte) :=
  match w with
  | WBytes bs => consume_bytes bs input
  | WCat a b => obind (consume_wire a input) (consume_wire b)
  end.
Lemma consume_wire_sound w : forall input rest,
  consume_wire w input = Some rest -> input = wire_bytes w ++ rest.
Proof.
  induction w; intros input rest E; cbn [consume_wire] in E.
  - apply consume_bytes_sound; exact E.
  - destruct (consume_wire w1 input) as [mid|] eqn:A; [|discriminate].
    apply IHw1 in A. apply IHw2 in E. rewrite A, E. cbn. now rewrite app_assoc.
Qed.
Definition match_packet p input := match consume_wire (packet_wire p) input with
  | Some [] => true | _ => false end.
Theorem match_packet_sound p input : match_packet p input = true -> input = packet_bytes p.
Proof.
  unfold match_packet. destruct (consume_wire _ _) as [[|h t]|] eqn:E; try discriminate.
  intros _. apply consume_wire_sound in E. now rewrite app_nil_r in E.
Qed.

Definition packet_result (p : option packet) (bs : option (list byte)) :=
  forall a, p = Some a -> bs = Some (packet_bytes a).
Definition lift_packet bs := option_map bytes_packet bs.
Lemma lift_packet_sound bs : packet_result (lift_packet bs) bs.
Proof. intros p E. destruct bs; [injection E as <-; reflexivity|discriminate]. Qed.
Lemma packet_bind_sound p bs f g : packet_result p bs ->
  (forall a, packet_result (f a) (g (packet_bytes a))) ->
  packet_result (obind p f) (obind bs g).
Proof.
  intros H F a E. destruct p as [x|] eqn:P; [|discriminate].
  rewrite (H x eq_refl). exact (F x a E).
Qed.

Section Lists.
Context {A : Type}.
Variable f : A -> option packet.
Fixpoint list_packet xs := match xs with
  | [] => Some (bytes_packet [])
  | x::rest => obind (f x) (fun p => obind (list_packet rest) (fun q => Some (cat_packet p q)))
  end.
Variable g : A -> option (list byte).
Fixpoint list_bytes xs := match xs with
  | [] => Some []
  | x::rest => obind (g x) (fun p => obind (list_bytes rest) (fun q => Some (p ++ q)))
  end.
Lemma list_packet_sound xs : Forall (fun x => packet_result (f x) (g x)) xs ->
  packet_result (list_packet xs) (list_bytes xs).
Proof.
  intros H; induction H; cbn [list_packet list_bytes].
  - intros p E; injection E as <-; reflexivity.
  - apply packet_bind_sound; [exact H|]. intro p.
    apply packet_bind_sound; [exact IHForall|]. intros q result E; injection E as <-; reflexivity.
Qed.
Lemma list_bytes_all xs : list_bytes xs = all_some (map g xs).
Proof.
  induction xs; cbn [list_bytes map all_some]; [reflexivity|].
  rewrite IHxs. destruct (g a); reflexivity.
Qed.
End Lists.

Fixpoint instruction_packet i : option packet :=
  match i with
  | IBlock bt is => obind (list_packet instruction_packet is) (fun p => Some
      (cat_packet (bytes_packet [b 2; blocktype_b bt]) (cat_packet p (bytes_packet [end_b]))))
  | ILoop bt is => obind (list_packet instruction_packet is) (fun p => Some
      (cat_packet (bytes_packet [b 3; blocktype_b bt]) (cat_packet p (bytes_packet [end_b]))))
  | IIf bt a c =>
      obind (list_packet instruction_packet a) (fun p =>
      obind (list_packet instruction_packet c) (fun q => Some
        (cat_packet (bytes_packet [b 4; blocktype_b bt])
          (cat_packet p (cat_packet
            (match c with [] => bytes_packet [] | _ => cat_packet (bytes_packet [b 5]) q end)
            (bytes_packet [end_b]))))))
  | _ => lift_packet (instr_b i)
  end.

Definition instruction_children i := match i with
  | IBlock _ xs | ILoop _ xs => xs
  | IIf _ xs ys => xs ++ ys
  | _ => [] end.
Lemma instruction_nested_ind (P : instr -> Prop) :
  (forall i, Forall P (instruction_children i) -> P i) -> forall i, P i.
Proof.
  intros H. fix IH 1. intro i. apply H. destruct i; cbn [instruction_children]; try constructor.
  - induction body; constructor; auto.
  - induction body; constructor; auto.
  - apply Forall_app; split; [induction a|induction b]; constructor; auto.
Qed.

Theorem instruction_packet_sound i : packet_result (instruction_packet i) (instr_b i).
Proof.
  induction i using instruction_nested_ind. destruct i; try apply lift_packet_sound.
  - cbn [instruction_packet instr_b].
    apply packet_bind_sound; [apply list_packet_sound; exact H|].
    intros p result E; injection E as <-; reflexivity.
  - cbn [instruction_packet instr_b].
    apply packet_bind_sound; [apply list_packet_sound; exact H|].
    intros p result E; injection E as <-; reflexivity.
  - cbn [instruction_children] in H. apply Forall_app in H as [A C].
    cbn [instruction_packet instr_b].
    apply packet_bind_sound; [apply list_packet_sound; exact A|]. intro p.
    apply packet_bind_sound; [apply list_packet_sound; exact C|].
    intros q result E; injection E as <-. destruct b; reflexivity.
Qed.

Definition code_packet fn := obind (list_packet instruction_packet (fn_body fn)) (fun p =>
  Some (sized_packet (cat_packet (bytes_packet (vec local_decl (runs (fn_locals fn))))
    (cat_packet p (bytes_packet [end_b]))))).
Lemma code_packet_sound fn : packet_result (code_packet fn) (code_b fn).
Proof.
  unfold code_packet, code_b, expr_b.
  rewrite <- list_bytes_all.
  unfold obind at 2. (* expose the expression-byte continuation *)
  destruct (list_packet instruction_packet (fn_body fn)) as [p|] eqn:E;
    [|intros result F; discriminate].
  assert (All : Forall (fun i => packet_result (instruction_packet i) (instr_b i)) (fn_body fn)).
  { apply Forall_forall. intros; apply instruction_packet_sound. }
  pose proof (list_packet_sound instruction_packet instr_b (fn_body fn) All) as H.
  rewrite (H p E). intros result F; injection F as <-.
  rewrite sized_packet_bytes. reflexivity.
Qed.

Definition module_packet m :=
  obind (limits_b (wm_mem_min m) (wm_mem_max m)) (fun lim =>
  obind (list_packet code_packet (wm_funcs m)) (fun codes =>
  obind (list_packet (fun d => lift_packet (data_b d)) (wm_data m)) (fun datas =>
  Some (cat_packet (bytes_packet header)
    (cat_packet (section_packet 1 (bytes_packet (vec functype_b (wm_types m))))
    (cat_packet (section_packet 3 (bytes_packet (vec ulebn (List.seq 0 (List.length (wm_funcs m))))))
    (cat_packet (section_packet 5 (bytes_packet (ulebn 1 ++ lim)))
    (cat_packet (section_packet 6 (bytes_packet (vec global_b (wm_globals m))))
    (cat_packet (section_packet 7 (bytes_packet (vec export_b (wm_exports m))))
    (cat_packet (section_packet 10 (cat_packet (bytes_packet (ulebn (List.length (wm_funcs m)))) codes))
      (section_packet 11 (cat_packet (bytes_packet (ulebn (List.length (wm_data m)))) datas)))))))))))).

Theorem module_packet_sound m : packet_result (module_packet m) (encode m).
Proof.
  unfold module_packet, encode.
  destruct (limits_b _ _) as [lim|]; [|intros result E; discriminate]. cbn [obind].
  rewrite <- !list_bytes_all.
  apply packet_bind_sound.
  - apply list_packet_sound. apply Forall_forall. intros; apply code_packet_sound.
  - intro codes. apply packet_bind_sound.
    + apply list_packet_sound. apply Forall_forall. intros; apply lift_packet_sound.
    + intros datas result E; injection E as <-.
      repeat rewrite packet_cat_bytes. repeat rewrite section_packet_bytes.
      repeat rewrite packet_cat_bytes. reflexivity.
Qed.

Definition wasm_bytes_match m input : bool :=
  match module_packet m with Some p => match_packet p input | None => false end.
Theorem wasm_bytes_match_sound m input : wasm_bytes_match m input = true -> encode m = Some input.
Proof.
  unfold wasm_bytes_match. destruct (module_packet m) as [p|] eqn:E; [|discriminate].
  intro H. apply match_packet_sound in H. subst input. exact (module_packet_sound m p E).
Qed.
