(** * CostCheck: what a sandboxed server computes and checks

    At startup a server computes the analysis's symbols from its limits
    ([solveN], over binary naturals: the bounds are large) and checks that
    they meet every constraint ([checkN]); it then knows the bound [W] on
    what a tick costs ([sandbox_W]). On each tick it checks the inputs
    ([inputs_okb]) and that the tick takes the fast path ([fast_path]),
    and after the tick, what it commits ([commit_okb]). [sandbox_tick]: if
    the checks pass, the tick costs at most [W], and the carried state again
    satisfies the invariant ([IB]) the next tick needs. *)

From Stdlib Require Import String List Arith Lia Bool NArith ZArith.
From OC Require Import Types Rules Safety Semantics Outcomes Props Incr Plan IncrState Carried Bound TickLimit
  CostBase CostPlan CostIncr CostAnalysis.
Import ListNotations.
Set Default Timeout 120.

Local Open Scope N_scope.

Definition logkN (x : N) : N := N.log2 x + 2.

Lemma logkN_eq : forall k, logkN (N.of_nat k) = N.of_nat (logk k).
Proof. intros k. unfold logkN, logk. rewrite log2_of_nat. lia. Qed.

(** ** The symbols *)

Definition updN (sg : nat -> N) (c : bcon) : nat -> N :=
  match c with
  | CGe i b => let v := N.max (sg i) (bevalN sg b) in fun j => if Nat.eqb j i then v else sg j
  | CLog i b => let v := N.max (sg i) (logkN (bevalN sg b)) in fun j => if Nat.eqb j i then v else sg j
  end.

Fixpoint solveN (cs : list bcon) (sg : nat -> N) : nat -> N :=
  match cs with [] => sg | c :: cs' => solveN cs' (updN sg c) end.

(** Is [x] between 0 and [y]? A natural number is never negative, so this is
    [N.leb x y] ([within0_le]); the extracted code really compares with 0, so
    a bound that a machine integer made negative is refused there. *)
Definition within0 (x y : N) : bool := N.leb 0 x && N.leb x y.

Lemma within0_le : forall x y, within0 x y = true <-> x <= y.
Proof.
  intros x y. unfold within0. rewrite andb_true_iff, !N.leb_le. split; [tauto |]. intros H. split; [apply N.le_0_l | exact H].
Qed.

Definition checkN (cs : list bcon) (sg : nat -> N) : bool :=
  forallb (fun c => match c with
                    | CGe i b => within0 (bevalN sg b) (sg i)
                    | CLog i b => let v := bevalN sg b in within0 v v && N.leb (logkN v) (sg i)
                    end) cs.

Definition toNat (sg : nat -> N) : nat -> nat := fun i => N.to_nat (sg i).

Lemma bevalN_toNat : forall sg b, bevalN sg b = N.of_nat (beval (toNat sg) b).
Proof. intros sg b. apply bevalN_eq. intros i. unfold toNat. rewrite N2Nat.id. reflexivity. Qed.

Lemma checkN_ok : forall cs sg, checkN cs sg = true -> forall c, In c cs -> cok (toNat sg) c.
Proof.
  intros cs sg H c Hc. unfold checkN in H. rewrite forallb_forall in H. specialize (H c Hc).
  destruct c as [i b | i b]; cbn [cok]; unfold toNat at 2.
  - apply within0_le in H. rewrite bevalN_toNat in H. lia.
  - cbv zeta in H. apply andb_true_iff in H as [_ H]. apply N.leb_le in H. rewrite bevalN_toNat, logkN_eq in H. lia.
Qed.

(** The relations an event gives at most one fact of ([Platform.expand_event]);
    a tick's inputs are checked to have no more ([inputs_okb]), so this list
    only makes the bound tighter. *)
Definition one_per_event : list rel := ["tick"; "time"; "request"; "boot"; "clock"; "ws_open"; "ws_msg"; "ws_close"; "random"]%string.

(** Keys of the platform's input relations: an event gives at most one fact
    of [segment], [form], [ws_arg], [header] and [cookie] per position or
    name ([Static.pos_keys], [Static.platform_keys_hold]); a tick's inputs
    are checked to keep them ([inputs_okb]), so this list too only makes the
    bound tighter. *)
Definition input_keys : list (rel * list nat) :=
  map (fun r => (r, [])) one_per_event ++
  [("segment", [0; 1]%nat); ("form", [0; 1]%nat); ("ws_arg", [0; 1]%nat); ("header", [0; 1]%nat); ("cookie", [0; 1]%nat)]%string.

(** The limits: the largest value, the facts of a tick's inputs, the
    state's facts, the inputs' facts of each relation (one for those of
    [one], all of them for the others), and the integer limit [Zl]. *)
Definition limitsN (cp : cplan) (S Nin Nst Zl : N) (one : list rel) : nat -> N :=
  fun j => if Nat.eqb j (izsym (an_R cp)) then Zl else
           match j with
           | 0%nat => S | 1%nat => Nin | 2%nat => Nst
           | _ => if Nat.eqb ((j - 3) mod 3) 2 then
                    match nth_error (an_R cp) ((j - 3) / 3) with
                    | Some r => match find_decl (an_D cp) r with
                                | Some d => match rrole d with
                                            | Input => if mem r one then 1 else Nin
                                            | _ => 0
                                            end
                                | None => 0
                                end
                    | None => 0
                    end
                  else 0
           end.

Definition sandbox_symbols (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (S Nin Nst Zl : N) : nat -> N :=
  solveN (an_cons cp keys lims caps) (limitsN cp S Nin Nst Zl one_per_event).
Definition sandbox_W (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (sg : nat -> N) : N := bevalN sg (an_W cp keys lims).
(** The last check is of the extracted code ([within0]): the bound itself is
    no negative number. *)
Definition sandbox_ok (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> N) : bool :=
  an_ok cp keys lims && checkN (an_cons cp keys lims caps) sg && (let W := sandbox_W cp keys lims sg in within0 W W).

(** ** The checks on each tick *)

Definition vals_okb (sg : nat -> N) (vs : list value) : bool := forallb (fun v => N.leb (N.of_nat (vsize v)) (sg 0%nat)) vs.

(** The keys of [keys] on the facts of [d], all of them checked: for a
    tick's inputs, and once for a state a server starts from. *)
Definition keys_okb (keys : list (rel * list nat)) (d : db) : bool := forallb (fun k => key_check d (fst k) (snd k)) keys.

(** Every integer column's value within the integer limit. *)
Definition ints_okb (cp : cplan) (lims : list (rel * nat * nat)) (sg : nat -> N) (d : db) : bool :=
  forallb (fun f => ints_vals cp lims (Z.of_N (sg (izsym (an_R cp)))) (fst f) 0 (snd f)) d.

Definition inputs_okb (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (sg : nat -> N) (inputs : db) : bool :=
  N.leb (N.of_nat (length inputs)) (sg 1%nat) &&
  forallb (fun r => N.leb (N.of_nat (length (filter (fun f => String.eqb (fst f) r) inputs))) (bevalN sg (ilb (an_R cp) r))) (an_R cp) &&
  keys_okb keys inputs && ints_okb cp lims sg inputs &&
  forallb (fun f => mem (fst f) (an_R cp) && Nat.leb (length (snd f)) (an_A cp) && vals_okb sg (snd f)) inputs.

(** What a tick commits: the keys checked on the facts it added only
    ([Carried.key_inc]), its size and its new values. *)
(** The caps: each capped relation's facts in [d]. *)
Definition capsb (caps : list (rel * nat)) (d : db) : bool :=
  forallb (fun c => Nat.leb (length (filter (fun f => String.eqb (fst f) (fst c)) d)) (snd c)) caps.

Lemma capsb_ok : forall caps d, capsb caps d = true -> caps_ok caps d.
Proof.
  intros caps d H x c Hxc. unfold capsb in H. rewrite forallb_forall in H. specialize (H (x, c) Hxc). apply Nat.leb_le, H.
Qed.

Definition commit_okb (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> N) (s' adds : db) : bool :=
  forallb (fun k => key_inc adds s' (fst k) (snd k)) keys &&
  match adds with
  | [] => true
  | _ => N.leb (N.of_nat (length s')) (sg 2%nat) && capsb caps s' && forallb (fun f => vals_okb sg (snd f)) adds && ints_okb cp lims sg adds
  end.

(** A state a server starts from, or sets. *)
Definition state_okb (cp : cplan) (keys : list (rel * list nat)) (lims : list (rel * nat * nat)) (caps : list (rel * nat)) (sg : nat -> N) (s : db) : bool :=
  N.leb (N.of_nat (length s)) (sg 2%nat) && db_okb (an_D cp) s && keys_okb keys s && ints_okb cp lims sg s &&
  forallb (fun f => mem (fst f) (ip_nh (an_pl cp)) && vals_okb sg (snd f)) s && capsb caps s.

Lemma vals_okb_ok : forall sg vs, vals_okb sg vs = true -> forall v, In v vs -> (vsize v <= toNat sg 0)%nat.
Proof.
  intros sg vs H v Hv. unfold vals_okb in H. rewrite forallb_forall in H. specialize (H v Hv). apply N.leb_le in H.
  unfold toNat. lia.
Qed.

Lemma len_okb : forall sg i (n : nat), N.leb (N.of_nat n) (sg i) = true -> (n <= toNat sg i)%nat.
Proof. intros sg i n H. apply N.leb_le in H. unfold toNat. lia. Qed.

Lemma keys_okb_ok : forall keys d, keys_okb keys d = true -> skeys (an_ukz keys) d.
Proof.
  intros keys d H. apply skeys_check. intros r K HK. unfold keys_okb in H. rewrite forallb_forall in H.
  apply (H (r, K)), an_ukz_in, HK.
Qed.

Lemma ints_okb_ok : forall cp lims sg d, ints_okb cp lims sg d = true -> ints_ok cp lims (toNat sg) d.
Proof.
  intros cp lims sg d H f Hf. unfold ints_okb in H. rewrite forallb_forall in H. unfold toNat. rewrite N_nat_Z. exact (H f Hf).
Qed.

Lemma inputs_okb_ok : forall cp keys lims sg inputs, inputs_okb cp keys lims sg inputs = true -> inputs_ok cp keys lims (toNat sg) inputs.
Proof.
  intros cp keys lims sg inputs H. unfold inputs_okb in H. apply andb_true_iff in H as [H Hf]. apply andb_true_iff in H as [H Hi].
  apply andb_true_iff in H as [H Hk].
  apply andb_true_iff in H as [Hl Hr].
  split; [apply len_okb, Hl |].
  split.
  { intros r HR. rewrite forallb_forall in Hr. specialize (Hr r HR). apply N.leb_le in Hr. rewrite bevalN_toNat in Hr. lia. }
  split; [apply keys_okb_ok, Hk |].
  split; [apply ints_okb_ok, Hi |].
  rename Hf into H.
  intros f Hf. rewrite forallb_forall in H. specialize (H f Hf). apply andb_true_iff in H as [H Hv]. apply andb_true_iff in H as [Hm Ha].
  split; [apply mem_iff, Hm |]. split; [apply Nat.leb_le, Ha |]. apply vals_okb_ok, Hv.
Qed.

Lemma commit_okb_ok : forall cp keys lims caps sg s' adds, commit_okb cp keys lims caps sg s' adds = true -> commit_ok cp keys lims caps (toNat sg) s' adds.
Proof.
  intros cp keys lims caps sg s' adds H. unfold commit_okb in H. apply andb_true_iff in H as [Hk H]. split.
  { intros r K HK. rewrite forallb_forall in Hk. apply (Hk (r, K)), an_ukz_in, HK. }
  destruct adds as [|a adds]; [left; reflexivity | right].
  apply andb_true_iff in H as [H Hi]. apply andb_true_iff in H as [H Hv]. apply andb_true_iff in H as [Hl Hc].
  split; [apply len_okb, Hl |]. split; [apply capsb_ok, Hc |]. rename Hv into H.
  split; [| apply ints_okb_ok, Hi].
  intros f Hf. rewrite forallb_forall in H. apply vals_okb_ok, H, Hf.
Qed.

(** ** Every tick within the bound *)

Lemma sandbox_W_eq : forall cp keys lims sg, N.to_nat (sandbox_W cp keys lims sg) = beval (toNat sg) (an_W cp keys lims).
Proof. intros cp keys lims sg. unfold sandbox_W. rewrite bevalN_toNat, Nat2N.id. reflexivity. Qed.

Theorem sandbox_tick : forall cp keys lims caps sg i inputs,
  ist_ids i = false ->
  sandbox_ok cp keys lims caps sg = true -> IB cp keys lims caps (toNat sg) i -> inputs_okb cp keys lims sg inputs = true ->
  (fast_path_c i inputs <= N.to_nat (sandbox_W cp keys lims sg))%nat /\
  (fast_path i inputs = true ->
   (ist_tick_c i inputs <= N.to_nat (sandbox_W cp keys lims sg))%nat /\
   exists i' adds dels outs, ist_tick i inputs = Some (i', adds, dels, outs) /\
     (commit_okb cp keys lims caps sg (ist_db i') adds = true -> IB cp keys lims caps (toNat sg) i')).
Proof.
  intros cp keys lims caps sg i inputs Hids Hok HIB Hin. unfold sandbox_ok in Hok. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [Hok Hc].
  pose proof (checkN_ok _ _ Hc) as Hcs. pose proof (inputs_okb_ok _ _ _ _ _ Hin) as Hin'. rewrite sandbox_W_eq.
  split; [apply (an_fast cp keys lims caps (toNat sg) Hok Hcs i inputs HIB Hin') |].
  intros Hfp. destruct (an_tick cp keys lims caps (toNat sg) Hok Hcs i inputs Hids HIB Hfp Hin') as [C [i' [adds [dels [outs [E H]]]]]].
  split; [exact C |]. exists i', adds, dels, outs. split; [exact E |]. intros Hk. apply H, commit_okb_ok, Hk.
Qed.

(** A state the server starts from or sets satisfies the invariant; a
    sandbox's runs on names ([ist_ids] off), which its ticks and
    [ist_with] keep. *)
Theorem sandbox_new : forall p keys lims caps sg fuel s,
  state_okb (cplan_of p) keys lims caps sg s = true -> IB (cplan_of p) keys lims caps (toNat sg) (ist_new_with false (Datatypes.S fuel) p s) /\
  ist_ids (ist_new_with false (Datatypes.S fuel) p s) = false.
Proof.
  intros p keys lims caps sg fuel s H. unfold state_okb in H. apply andb_true_iff in H as [H Hcap]. apply andb_true_iff in H as [H Hf]. apply andb_true_iff in H as [H Hi].
  apply andb_true_iff in H as [H Hk].
  apply andb_true_iff in H as [Hl Hd].
  rewrite forallb_forall in Hf.
  split; [| reflexivity].
  split; [apply ist_new_with_spec |]. split; [reflexivity |]. split; [exists fuel; reflexivity |].
  split; [apply len_okb, Hl |]. split; [apply db_okb_ok, Hd |].
  split; [intros f Hfs; specialize (Hf f Hfs); apply andb_true_iff in Hf as [Hm Hv]; split; [apply mem_iff, Hm | apply vals_okb_ok, Hv] |].
  split; [apply keys_okb_ok, Hk |].
  split; [apply ints_okb_ok, Hi |].
  split; [intros; discriminate |]. split; [intros; discriminate | apply capsb_ok, Hcap].
Qed.

Theorem sandbox_with : forall cp keys lims caps sg i s,
  IB cp keys lims caps (toNat sg) i -> state_okb cp keys lims caps sg s = true -> IB cp keys lims caps (toNat sg) (ist_with i s).
Proof.
  intros cp keys lims caps sg i s [Hiok [Hcp [Hfu _]]] H. unfold state_okb in H. apply andb_true_iff in H as [H Hcap]. apply andb_true_iff in H as [H Hf].
  apply andb_true_iff in H as [H Hi]. apply andb_true_iff in H as [H Hk]. apply andb_true_iff in H as [Hl Hd].
  rewrite forallb_forall in Hf.
  split; [apply ist_with_spec, Hiok |]. split; [exact Hcp |]. split; [exact Hfu |].
  split; [apply len_okb, Hl |]. split; [apply db_okb_ok, Hd |].
  split; [intros f Hfs; specialize (Hf f Hfs); apply andb_true_iff in Hf as [Hm Hv]; split; [apply mem_iff, Hm | apply vals_okb_ok, Hv] |].
  split; [apply keys_okb_ok, Hk |].
  split; [apply ints_okb_ok, Hi |].
  split; [intros; discriminate |]. split; [intros; discriminate | apply capsb_ok, Hcap].
Qed.
