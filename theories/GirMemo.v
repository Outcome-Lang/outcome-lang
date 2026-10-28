(** Pure control logic used by the native immutable memo cache. Heap storage
    and representation equality are the runtime adapter's obligations. *)
From Stdlib Require Import Bool.

Record memo_entry (K V : Type) := entry { inputs : K; result : V }.
Arguments entry {K V} _ _.
Arguments inputs {K V} _.
Arguments result {K V} _.

Definition memo_update {K V W} (same_key : K -> K -> bool)
    (same_result : V -> V -> bool) (query : K)
    (previous : option (memo_entry K V)) (box : W -> V) (compute : unit -> W)
    : option (memo_entry K V) :=
  match previous with
  | Some old =>
      if same_key query (inputs old) then previous else
      let value := box (compute tt) in
      Some (entry query (if same_result value (result old) then result old else value))
  | None => Some (entry query (box (compute tt)))
  end.

Definition memo_valid {K V} (f : K -> V) (old : option (memo_entry K V)) : Prop :=
  match old with None => True | Some e => result e = f (inputs e) end.

Theorem memo_update_sound : forall K V W (f : K -> V) same_key same_result query previous (box : W -> V) compute,
  (forall a b, same_key a b = true -> a = b) ->
  (forall a b, same_result a b = true -> a = b) ->
  memo_valid f previous -> box (compute tt) = f query ->
  exists next, memo_update same_key same_result query previous box compute = Some next /\
    result next = f query /\ memo_valid f (Some next).
Proof.
  intros K V W f same_key same_result query [old|] box compute HK HV Hvalid Hcompute;
    cbn [memo_update memo_valid] in *.
  - destruct (same_key query (inputs old)) eqn:Ekey.
    + apply HK in Ekey. subst query. exists old. auto.
    + destruct (same_result (box (compute tt)) (result old)) eqn:Eresult.
      * apply HV in Eresult. exists (entry query (result old)). cbn. rewrite <- Eresult, Hcompute. auto.
      * exists (entry query (box (compute tt))). cbn. rewrite Hcompute. auto.
  - exists (entry query (box (compute tt))). cbn. rewrite Hcompute. auto.
Qed.

(** A matching key reuses the previous cell and does not depend on the
    computation supplied for the miss path. Extraction retains that branch. *)
Theorem memo_update_hit : forall K V W same_key same_result query (old : memo_entry K V) (box : W -> V) compute,
  same_key query (inputs old) = true ->
  memo_update same_key same_result query (Some old) box compute = Some old.
Proof. intros. unfold memo_update. rewrite H. reflexivity. Qed.

Print Assumptions memo_update_sound.
Print Assumptions memo_update_hit.
