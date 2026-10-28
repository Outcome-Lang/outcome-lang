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

(** Query an existing environment without first allocating its dependency
    snapshot. The snapshot is only captured after a cache miss. *)
Definition memo_projected {C Q K V W}
    (same_key : C -> Q -> K -> bool) (same_result : V -> V -> bool)
    (context : C) (query : Q) (previous : option (memo_entry K V))
    (capture : C -> Q -> K) (box : W -> V) (compute : unit -> W)
    : option (memo_entry K V) :=
  match previous with
  | Some old =>
      if same_key context query (inputs old) then previous else
      let key := capture context query in
      let value := box (compute tt) in
      Some (entry key (if same_result value (result old) then result old else value))
  | None =>
      let key := capture context query in
      Some (entry key (box (compute tt)))
  end.

Theorem memo_projected_sound : forall C Q K V W (f : K -> V)
    same_key same_result (context : C) (query : Q) previous capture (box : W -> V) compute,
  (forall q k, same_key context q k = true -> capture context q = k) ->
  (forall a b, same_result a b = true -> a = b) ->
  memo_valid f previous -> box (compute tt) = f (capture context query) ->
  exists next, memo_projected same_key same_result context query previous capture box compute = Some next /\
    result next = f (capture context query) /\ memo_valid f (Some next).
Proof.
  intros C Q K V W f same_key same_result context query [old|] capture box compute HK HV Hvalid Hcompute;
    cbn [memo_projected memo_valid] in *.
  - destruct (same_key context query (inputs old)) eqn:Ekey.
    + apply HK in Ekey. exists old. rewrite Ekey. auto.
    + destruct (same_result (box (compute tt)) (result old)) eqn:Eresult.
      * apply HV in Eresult. exists (entry (capture context query) (result old)).
        cbn. rewrite <- Eresult, Hcompute. auto.
      * exists (entry (capture context query) (box (compute tt))). cbn. rewrite Hcompute. auto.
  - exists (entry (capture context query) (box (compute tt))). cbn. rewrite Hcompute. auto.
Qed.

Theorem memo_projected_hit : forall C Q K V W same_key same_result
    (context : C) (query : Q) (old : memo_entry K V) capture (box : W -> V) compute,
  same_key context query (inputs old) = true ->
  memo_projected same_key same_result context query (Some old) capture box compute = Some old.
Proof. intros. unfold memo_projected. rewrite H. reflexivity. Qed.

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

Theorem memo_projected_identity : forall K V W same_key same_result query
    (previous : option (memo_entry K V)) (box : W -> V) compute,
  memo_projected (fun (_ : unit) q k => same_key q k) same_result tt query previous
    (fun _ q => q) box compute =
  memo_update same_key same_result query previous box compute.
Proof. intros. destruct previous; reflexivity. Qed.

Print Assumptions memo_update_sound.
Print Assumptions memo_update_hit.
Print Assumptions memo_projected_sound.
Print Assumptions memo_projected_hit.
Print Assumptions memo_projected_identity.

(** Two retained variants. A hit on the older key promotes that entry;
    a miss keeps the most recent entry and evicts only the older one. *)
Record memo_bank (K V : Type) := bank {
  recent : option (memo_entry K V);
  previous : option (memo_entry K V)
}.
Arguments bank {K V} _ _.
Arguments recent {K V} _.
Arguments previous {K V} _.

Definition bank_valid {K V} (f : K -> V) (b : memo_bank K V) : Prop :=
  memo_valid f (recent b) /\ memo_valid f (previous b).

Definition memo_matches {C Q K V} (same_key : C -> Q -> K -> bool)
    (context : C) (query : Q) (e : option (memo_entry K V)) : bool :=
  match e with Some e => same_key context query (inputs e) | None => false end.

Definition memo_bank_update {C Q K V W}
    (same_key : C -> Q -> K -> bool) (same_result : V -> V -> bool)
    (context : C) (query : Q) (old : memo_bank K V)
    (capture : C -> Q -> K) (box : W -> V) (compute : unit -> W) : memo_bank K V :=
  if memo_matches same_key context query (recent old) then old else
  if memo_matches same_key context query (previous old)
  then bank (previous old) (recent old)
  else bank (memo_projected (fun _ _ _ => false) same_result context query (recent old) capture box compute)
            (recent old).

Theorem memo_bank_sound : forall C Q K V W (f : K -> V)
    same_key same_result (context : C) (query : Q) old capture (box : W -> V) compute,
  (forall q k, same_key context q k = true -> capture context q = k) ->
  (forall a b, same_result a b = true -> a = b) ->
  bank_valid f old -> box (compute tt) = f (capture context query) ->
  exists entry,
    recent (memo_bank_update same_key same_result context query old capture box compute) = Some entry /\
    result entry = f (capture context query) /\
    bank_valid f (memo_bank_update same_key same_result context query old capture box compute).
Proof.
  intros C Q K V W f same_key same_result context query old capture box compute HK HV [HR HP] HC.
  unfold memo_bank_update.
  destruct (memo_matches same_key context query (recent old)) eqn:ER.
  - destruct (recent old) as [e|] eqn:E; cbn [memo_matches] in ER; try discriminate.
    exists e. apply HK in ER. cbn [memo_valid] in HR.
    split; [reflexivity|]. split; [rewrite ER; exact HR|].
    split; [rewrite E; exact HR|exact HP].
  - destruct (memo_matches same_key context query (previous old)) eqn:EP.
    + destruct (previous old) as [e|] eqn:E; cbn [memo_matches] in EP; try discriminate.
      exists e. apply HK in EP. cbn [memo_valid] in HP.
      cbn [recent bank_valid previous]. split; [reflexivity|].
      split; [rewrite EP; exact HP|]. split; assumption.
    + destruct (memo_projected_sound C Q K V W f (fun _ _ _ => false) same_result context query
        (recent old) capture box compute (fun q k H => False_rect _ (Bool.diff_false_true H)) HV HR HC) as [e [E [HE Hvalid]]].
      rewrite E. exists e. split; [reflexivity|].
      split; [exact HE|]. split; [exact Hvalid|exact HR].
Qed.

Theorem memo_bank_recent_hit : forall C Q K V W same_key same_result
    (context : C) (query : Q) (old : memo_bank K V) capture (box : W -> V) compute,
  memo_matches same_key context query (recent old) = true ->
  memo_bank_update same_key same_result context query old capture box compute = old.
Proof. intros. unfold memo_bank_update. rewrite H. reflexivity. Qed.

Theorem memo_bank_previous_hit : forall C Q K V W same_key same_result
    (context : C) (query : Q) (old : memo_bank K V) capture (box : W -> V) compute,
  memo_matches same_key context query (recent old) = false ->
  memo_matches same_key context query (previous old) = true ->
  memo_bank_update same_key same_result context query old capture box compute =
    bank (previous old) (recent old).
Proof. intros. unfold memo_bank_update. rewrite H, H0. reflexivity. Qed.

Print Assumptions memo_bank_sound.
Print Assumptions memo_bank_recent_hit.
Print Assumptions memo_bank_previous_hit.


(** A structurally equal hit can still refer to a different heap snapshot.
    Refresh its key to the current representatives, so future hits need not
    repeatedly walk those equal structures. The representative predicate
    controls allocation only and needs no semantic equality assumption. *)
Definition memo_bank_refresh {C Q K V W}
    (same_key : C -> Q -> K -> bool) (same_result : V -> V -> bool)
    (same_representative : C -> Q -> K -> bool)
    (context : C) (query : Q) (old : memo_bank K V)
    (capture : C -> Q -> K) (box : W -> V) (compute : unit -> W) : memo_bank K V :=
  let next := memo_bank_update same_key same_result context query old capture box compute in
  match recent next with
  | None => next
  | Some e => if same_representative context query (inputs e) then next
      else bank (Some (entry (capture context query) (result e))) (previous next)
  end.

Theorem memo_bank_refresh_sound : forall C Q K V W (f : K -> V)
    same_key same_result same_representative (context : C) (query : Q) old capture (box : W -> V) compute,
  (forall q k, same_key context q k = true -> capture context q = k) ->
  (forall a b, same_result a b = true -> a = b) ->
  bank_valid f old -> box (compute tt) = f (capture context query) ->
  exists e,
    recent (memo_bank_refresh same_key same_result same_representative context query old capture box compute) = Some e /\
    result e = f (capture context query) /\
    bank_valid f (memo_bank_refresh same_key same_result same_representative context query old capture box compute).
Proof.
  intros C Q K V W f same_key same_result same_representative context query old capture box compute HK HV HB HC.
  destruct (memo_bank_sound C Q K V W f same_key same_result context query old capture box compute
    HK HV HB HC) as [e [E [HE [HR HP]]]].
  unfold memo_bank_refresh. rewrite E.
  destruct (same_representative context query (inputs e)).
  - exists e. split; [exact E|]. split; [exact HE|]. split; assumption.
  - exists (entry (capture context query) (result e)).
    split; [reflexivity|]. split; [exact HE|]. split; [exact HE|exact HP].
Qed.

Print Assumptions memo_bank_refresh_sound.
