(** * Carried state: the host's input image is [fsY] for any region below it

    [GirWasmTick.enc_rels_rflat] reads the image [WasmCodec.encode_rels]
    writes at [b] as the compiler's input arrays. Every byte those arrays
    read (rows, string bytes) lies in the image, at or above [b]; so for a
    region [[a, bb)] with [bb <= b], each input is [fsY a bb]
    ([enc_rels_fsY]): what [load] and [step] need of their inputs for the
    header region and (the step) the gap. *)

From Stdlib Require Import Ascii String ZArith NArith List Bool Lia.
From Stdlib Require Import Strings.Byte.
From OC Require Import Types Order Expr Plan Gir WasmSub GirWasm GirWasmProof GirWasmSim WasmCodec GirWasmTick GirWasmFoot.
Import ListNotations.

Local Open Scope N_scope.

Lemma enc_field_O : forall m a bb t v sp fb sb x g,
  enc_field t v sp = Some (fb, sb) -> wc_agrees (getm m) x fb -> (bb <= N.of_nat x) -> (bb <= N.of_nat sp) ->
  enc_ty t v = Some g -> rtyO a bb (mem_bytes m) t (N.of_nat x) g.
Proof.
  intros m a bb t v sp fb sb x g H Hf Lx Ls Eg.
  destruct t, v; cbn [enc_field] in H; try discriminate; cbn [enc_ty] in Eg.
  - injection Eg as <-. exact I.
  - injection Eg as <-. cbn [rtyO]. apply outs_above. exact Lx.
  - destruct (Gir.in_range z); [| discriminate]. injection Eg as <-. cbn [rtyO]. apply outs_above. exact Lx.
  - injection Eg as <-.
    destruct (Z.ltb_spec (Z.of_nat (sp + length (list_ascii_of_string s))) (2 ^ 32)) as [Eb | Eb]; [| discriminate].
    apply some_pair in H as [<- <-]. cbn [rtyO]. split; [apply outs_above; exact Lx |].
    apply wc_agrees_app in Hf as [Hp _].
    pose proof (agrees_ld m x _ Hp) as Ep. rewrite enc_u32_length, u32_le in Ep by lia.
    apply outs_above. unfold ldN. rewrite Ep. lia.
Qed.

Lemma enc_cols_O : forall m a bb ts vs off sp rb sb x gs,
  enc_cols ts vs off sp = Some (rb, sb) -> wc_agrees (getm m) (x + off) rb -> (bb <= N.of_nat x) -> (bb <= N.of_nat sp) ->
  row_enc ts vs = Some gs -> fldstyO a bb (mem_bytes m) ts (N.of_nat x) (N.of_nat off) gs.
Proof.
  intros m a bb. induction ts as [|t ts IH]; intros vs off sp rb sb x gs H Hr Lx Ls Eg;
    destruct vs as [|v vs]; cbn [enc_cols] in H; try discriminate.
  - cbn in Eg. injection Eg as <-. exact I.
  - destruct (enc_field t v sp) as [[fb sf]|] eqn:Ef; [| discriminate].
    destruct (enc_cols ts vs (wc_up (t_align t) off + t_size t) (sp + length sf)) as [[rb' sb']|] eqn:Ec; [| discriminate].
    apply some_pair in H as [<- <-].
    cbn [row_enc] in Eg. destruct (enc_ty t v) as [g|] eqn:Eg1; [| discriminate].
    destruct (row_enc ts vs) as [gs'|] eqn:Eg2; [| discriminate]. injection Eg as <-.
    pose proof (enc_field_len _ _ _ _ _ Ef) as Lfb. pose proof (enc_field_flat _ _ _ _ Ef) as Fl.
    apply wc_agrees_app in Hr as [_ Hr]. rewrite wc_zeros_length in Hr.
    apply wc_agrees_app in Hr as [Hf Hr].
    pose proof (wc_up_ge (t_align t) off (t_align_pos t)) as Hge.
    cbn [fldstyO]. rewrite up_flat by exact Fl. rewrite msize_flat by exact Fl. rewrite <- !Nat2N.inj_add. split.
    + apply (enc_field_O m a bb t v sp fb sf _ g Ef); [eapply wc_agrees_at; [| exact Hf]; lia | lia | exact Ls | exact Eg1].
    + apply (IH vs _ (sp + length sf)%nat rb' sb' x gs' Ec); [eapply wc_agrees_at; [| exact Hr]; rewrite Lfb; lia | exact Lx | lia | exact Eg2].
Qed.

Lemma elems_and : forall (R R' : N -> gv -> Prop) sz p l, elems R sz p l -> elems R' sz p l ->
  elems (fun q x => R q x /\ R' q x) sz p l.
Proof.
  intros R R' sz p l. revert p. induction l as [|x l IH]; intros p E1 E2; [exact I |].
  destruct E1 as [A1 B1]. destruct E2 as [A2 B2]. split; [split; assumption | exact (IH _ B1 B2)].
Qed.

Lemma elems_impl' : forall (R R' : N -> gv -> Prop) sz p l, (forall q x, R q x -> R' q x) -> elems R sz p l -> elems R' sz p l.
Proof.
  intros R R' sz p l H. revert p. induction l as [|x l IH]; intros p E; [exact I |].
  destruct E as [E1 E2]. split; [exact (H _ _ E1) | exact (IH _ E2)].
Qed.

Lemma enc_rows_O : forall m a bb ts rows sp rbs sbs x, forallb wc_flat ts = true ->
  WasmCodec.enc_rows ts rows sp = Some (rbs, sbs) -> wc_agrees (getm m) x rbs -> (bb <= N.of_nat x) -> (bb <= N.of_nat sp) ->
  elems (fun q v => forall gs, raw_row ts (match v with GL l => l | _ => [] end) gs -> fldstyO a bb (mem_bytes m) ts q 0 gs)
        (msize (YRaw ts)) (N.of_nat x) (map raw_row_of rows).
Proof.
  intros m a bb ts. induction rows as [|r rows IH]; intros sp rbs sbs x Fl H Hr Lx Ls; cbn [WasmCodec.enc_rows] in H; [exact I |].
  destruct (enc_row ts r sp) as [[rb sb]|] eqn:E1; [| discriminate].
  destruct (WasmCodec.enc_rows ts rows (sp + length sb)) as [[rbs' sbs']|] eqn:E2; [| discriminate].
  apply some_pair in H as [<- <-]. cbn [map elems].
  apply wc_agrees_app in Hr as [Hrb Hr].
  pose proof (enc_row_len _ _ _ _ _ E1) as Lrb. rewrite Lrb in Hr.
  split.
  - intros gs [vs [Evs Eg]]. cbn [raw_row_of] in Evs. rewrite raws_map in Evs. injection Evs as <-.
    unfold enc_row in E1. destruct (enc_cols ts r 0 sp) as [[rb0 sb0]|] eqn:Ec; [| discriminate].
    apply some_pair in E1 as [Erb Esb]. subst sb0. rewrite <- Erb in Hrb. apply wc_agrees_app in Hrb as [Hrb _].
    apply (enc_cols_O m a bb ts r 0 sp rb0 sb x gs Ec); [rewrite Nat.add_0_r; exact Hrb | exact Lx | exact Ls | exact Eg].
  - assert (Ea : (N.of_nat x + msize (YRaw ts))%N = N.of_nat (x + row_size ts)) by (rewrite msize_raw by exact Fl; lia).
    rewrite Ea. apply (IH (sp + length sb)%nat rbs' sbs'); [exact Fl | exact E2 | exact Hr | lia | lia].
Qed.

Lemma encode_facts_fsY : forall m lim a bb ts rows base img p n,
  encode_facts ts rows base = Some (img, (p, n)) -> wc_agrees (getm m) base img -> (base + length img <= lim)%nat ->
  bb <= N.of_nat base ->
  fsY a bb (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat p); V32 (Z.of_nat n)] (raw_rel rows).
Proof.
  intros m lim a bb ts rows base img p n H Hm L Lb.
  pose proof (encode_facts_rflat m lim ts rows base img p n H Hm L) as R.
  destruct (encode_facts_bounds _ _ _ _ _ _ H) as (-> & -> & _ & Hb & Hc & Hle).
  unfold encode_facts in H.
  destruct (wc_ok ts (length rows)) eqn:Ew; [| discriminate].
  assert (Fl : forallb wc_flat ts = true) by (unfold wc_ok in Ew; apply andb_true_iff in Ew; tauto).
  destruct (WasmCodec.enc_rows ts rows (base + length rows * row_size ts)) as [[rbs sbs]|] eqn:Er; [| discriminate].
  destruct (_ && _); [| discriminate]. injection H as <-.
  apply wc_agrees_app in Hm as [Hm _]. apply wc_agrees_app in Hm as [Hrb _].
  cbn [rflat] in R. destruct R as [R1 [R2 [R3 [R4 R5]]]].
  cbn [fsY]. split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [exact R4 |].
  rewrite ZN_nat in R5 |- *.
  pose proof (enc_rows_O m a bb ts rows _ rbs sbs base Fl Er Hrb Lb ltac:(lia)) as O.
  pose proof (elems_and _ _ _ _ _ R5 O) as E.
  eapply elems_impl'; [| exact E]. intros q v [Hv Ho].
  destruct v; cbn [rmem] in Hv; try contradiction. cbn [rY].
  destruct Hv as [gs [Hr Hf]]. exists gs. split; [exact Hr |]. split; [exact Hf | exact (Ho gs Hr)].
Qed.

Lemma enc_rels_at_fsY : forall m lim a bb schemas facts x imgs hs,
  enc_rels_at schemas facts x = Some (imgs, hs) -> wc_agrees (getm m) x imgs -> (x + length imgs <= lim)%nat ->
  bb <= N.of_nat x ->
  forall i ts rows pc, nth_error schemas i = Some ts -> nth_error facts i = Some rows -> nth_error hs i = Some pc ->
    fsY a bb (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat (fst pc)); V32 (Z.of_nat (snd pc))] (raw_rel rows).
Proof.
  intros m lim a bb. induction schemas as [|ts ss IH]; intros facts x imgs hs H Hm L Lb;
    destruct facts as [|rows fs]; cbn [enc_rels_at] in H; try discriminate.
  - intros [|i]; discriminate.
  - destruct (encode_facts ts rows x) as [[img [p n]]|] eqn:E1; [| discriminate].
    destruct (enc_rels_at ss fs (x + length img)) as [[imgs' hs']|] eqn:E2; [| discriminate].
    apply some_pair in H as [<- <-]. apply wc_agrees_app in Hm as [Hm1 Hm2]. rewrite length_app in L.
    intros [|i] ts' rows' pc Es Ef Eh; cbn in Es, Ef, Eh.
    + injection Es as <-. injection Ef as <-. injection Eh as <-. cbn [fst snd].
      apply (encode_facts_fsY m lim a bb ts rows x img p n E1 Hm1); [lia | exact Lb].
    + exact (IH fs _ imgs' hs' E2 Hm2 ltac:(lia) ltac:(lia) i ts' rows' pc Es Ef Eh).
Qed.

(** The image at [b]: [enc_rels_rflat]'s header pairs, and each relation
    [fsY] for any region below [b]. *)
Theorem enc_rels_fsY : forall m lim a bb schemas facts b img,
  encode_rels schemas facts b = Some img -> wc_agrees (getm m) b img -> (b + length img <= lim)%nat ->
  bb <= N.of_nat b ->
  exists hs, length hs = length schemas /\ length facts = length schemas /\
    (forall i pc, nth_error hs i = Some pc ->
       ld (mem_bytes m) (N.of_nat (b + 8 * i)) 4 = Z.of_nat (fst pc) /\
       ld (mem_bytes m) (N.of_nat (b + 8 * i + 4)) 4 = Z.of_nat (snd pc) /\
       (Z.of_nat (fst pc) < 2 ^ 32)%Z /\ (Z.of_nat (snd pc) < 2 ^ 32)%Z) /\
    (forall i ts rows pc, nth_error schemas i = Some ts -> nth_error facts i = Some rows -> nth_error hs i = Some pc ->
       rflat (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat (fst pc)); V32 (Z.of_nat (snd pc))] (raw_rel rows) /\
       fsY a bb (mem_bytes m) (N.of_nat lim) (YV (YRaw ts)) [V32 (Z.of_nat (fst pc)); V32 (Z.of_nat (snd pc))] (raw_rel rows)).
Proof.
  intros m lim a bb schemas facts b img H Hm L Lb. unfold encode_rels in H.
  destruct (enc_rels_at schemas facts (b + 8 * length schemas)) as [[imgs hs]|] eqn:E; [| discriminate].
  injection H as <-. apply wc_agrees_app in Hm as [Hh Hi].
  destruct (enc_rels_at_spec _ _ _ _ _ E) as (Hl & _ & _ & Hf).
  rewrite enc_hdr_length, Hl in Hi. rewrite length_app, enc_hdr_length, Hl in L.
  destruct (enc_rels_at_rflat m lim schemas facts _ imgs hs E Hi ltac:(lia)) as [_ [Lf R]].
  exists hs. split; [exact Hl |]. split; [exact Lf |]. split.
  2: { intros i ts rows pc Es Ef Eh. split; [exact (R i ts rows pc Es Ef Eh) |].
       apply (enc_rels_at_fsY m lim a bb schemas facts _ imgs hs E Hi ltac:(lia) ltac:(lia) i ts rows pc Es Ef Eh). }
  intros i pc Ei. pose proof (proj1 (Forall_forall _ _) Hf pc (nth_error_In _ _ Ei)) as (_ & Hp & Hc).
  enough (Hld : ld (mem_bytes m) (N.of_nat (b + 8 * i)) 4 = Z.of_nat (fst pc) /\ ld (mem_bytes m) (N.of_nat (b + 8 * i + 4)) 4 = Z.of_nat (snd pc)) by tauto.
  assert (Hf2 : Forall (fun pc => (Z.of_nat (fst pc) < 2 ^ 32)%Z /\ (Z.of_nat (snd pc) < 2 ^ 32)%Z) hs)
    by (eapply Forall_impl; [| exact Hf]; intros ? (_ & ? & ?); auto).
  clear R E Hi L Hl Hp Hc Hf Lb. rename Hf2 into Hf. revert i b Hh Ei Hf. induction hs as [|pc0 hs IH]; intros i b Hh Ei Hf; [destruct i; discriminate |].
  unfold enc_hdr in Hh. cbn [map concat] in Hh. rewrite <- app_assoc in Hh.
  apply wc_agrees_app in Hh as [H1 Hh]. apply wc_agrees_app in Hh as [H2 Hh].
  rewrite !enc_u32_length in H2, Hh. fold (enc_hdr hs) in Hh. inversion Hf as [| ? ? [B1 B2] Hf']; subst.
  destruct i as [|i]; cbn in Ei.
  - injection Ei as <-. pose proof (agrees_ld m b _ H1) as E1. pose proof (agrees_ld m (b + 4) _ H2) as E2.
    rewrite enc_u32_length in E1, E2. replace (b + 8 * 0)%nat with b by lia. rewrite E1, E2.
    rewrite !u32_le by lia. auto.
  - assert (Hh' : wc_agrees (getm m) (b + 8) (enc_hdr hs)) by (repeat rewrite enc_u32_length in Hh; eapply wc_agrees_at; [| exact Hh]; lia).
    destruct (IH i (b + 8)%nat Hh' Ei Hf') as [E1 E2].
    replace (b + 8 * S i)%nat with (b + 8 + 8 * i)%nat by lia. auto.
Qed.
