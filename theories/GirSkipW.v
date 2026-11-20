(** * Strata skipping in a shape the Wasm backend compiles (#237)

    [GirSkip.genm] skips a stratum whose relations did not change since the
    tick before, and keeps a state relation's table when nothing its next
    rules read changed. The Wasm backend ([GirWasm.compile_carried]) cannot
    compile genm's code as it stands: it carries only tables (genm carries
    [n + 1] booleans), the branches of genm's skip tuples are a carried
    table ([YRef]) on one side and new arrays ([YA]) on the other, and
    genm's load builds untyped empty tables.

    [genw] keeps genm's stratum and next-state code ([skip_stratum],
    [skip_next], [cgk_one], and their theorems, unchanged) and changes the
    frame around it:
    - every carried value is a table: the [k] state tables, the [m] tables
      of the cached stratum heads ([wheads]), and one flags table whose
      single row holds [n + 1] booleans (each relation's flag, then whether
      the head tables are from a tick). The codec lists the extra tables as
      relations named by [wnames] (strings of '~', after every name a
      program declares: [genw] checks it), whose added and removed rows are
      always empty, so the server and the host see [k + m + 1] carried
      tables of the usual kind;
    - genm's code reads each carried table through a definition [view c]
      ([XIf true (XGlob c) (PArr [XNil])]: the carried value; in Wasm an
      array view of the table's header), so both branches of its tuples
      are arrays;
    - a stratum is cached ([skip_stratum]) only when its heads have flat
      columns ([cacheable]); the others run on every tick and flag their
      heads changed ([plain_stratum]);
    - the load builds every table from its input rows (the host passes
      none for the cache tables) and a flags row saying the head tables are
      not from a tick: the first tick after a load runs every stratum.

    [genw_load_spec] and [genw_tick_spec]: the code refines [tick], with
    [crepw] what the carried tables stand for. *)

From Stdlib Require Import ZArith String List Bool Lia Sorting.Sorted.
From OC Require Import Types Order Expr Rules Safety Plan Incr IncrProof Gir GirFacts GirGen GirProof GirCarried GirInPlace GirSkip.
Import ListNotations.

Local Notation "'do' x <- a ; b" := (obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).

(** ** The generator *)

(** [n] tildes: the names of the extra carried tables. ['~'] (126) comes
    after every character of a declared name, and a shorter run of tildes
    before a longer one. *)
Fixpoint tildes (n : nat) : string :=
  match n with
  | O => EmptyString
  | S n' => String (Ascii.Ascii false true true true true true true false) (tildes n')
  end.

Definition wnames (n : nat) : list rel := map (fun j => tildes (S j)) (seq 0 n).

(** Columns a carried table can have without making the module structured. *)
Definition flat_ty (t : ty) : bool := match t with TInt | TBool | TStr | TUnit => true | _ => false end.

(** List columns the host can carry: lists of flat values or of
    right-nested pairs of them (an aggregate's collected tuples). *)
Fixpoint elem_ok (t : ty) : bool := match t with TProd a b => flat_ty a && elem_ok b | _ => flat_ty t end.
Definition cache_ty (t : ty) : bool := match t with TList te => elem_ok te | _ => flat_ty t end.

Definition heads_ok (D : list reldecl) (ok : ty -> bool) (rs : list rule) : bool :=
  forallb (fun h => match cols D h with Some ts => forallb ok ts | None => false end) (dedup_rels (map head rs)).

(** Whether a stratum reads an input relation (it runs whenever requests come). *)
Definition reads_input (D : list reldecl) (rs : list rule) : bool :=
  existsb (fun x => match grole_of D x with Some Input => true | _ => false end) (stratum_rels rs).

(** The collect relation an aggregate expands to ([h#aggN], a name no
    program can declare). *)
Definition agg_rel (h : rel) : bool :=
  existsb (fun c => Ascii.eqb c (Ascii.Ascii true true false false false true false false)) (list_ascii_of_string h).

(** A stratum whose heads' tables are carried: every head has flat columns,
    or it is an aggregate's collect over the state (carriable list columns,
    no input read). A table with a list column costs the host its whole
    arena whenever it is rewritten (measured on Friendzi, whose own
    collects change on most events: 226 reclaims in 1,378 events), while an
    aggregate's collect over a large state is what a read would otherwise
    recompute. Which strata are cached decides speed only. *)
Definition cacheable (D : list reldecl) (rs : list rule) : bool :=
  heads_ok D flat_ty rs ||
  (heads_ok D cache_ty rs && negb (reads_input D rs) && forallb agg_rel (dedup_rels (map head rs))).

(** A stratum that runs on every tick (its heads are not carried): its
    dirty flag as [skip_stratum] computes it, its code, and each head
    flagged with the dirty flag: a stratum whose relations kept their facts
    computes the same heads, so what reads them need not run again. *)
Definition plain_stratum (fuel : nat) (ms : mstate) (rs : list rule) : option mstate :=
  let s := ms_g ms in
  let gd := gs_ng s in
  do s2 <- cg_stratum fuel (add_def s (XIf (XGlob (ms_valid ms)) (any_flag (ms_flags ms) (stratum_rels rs)) gtrue)) rs;
  Some (mk_mstate s2 (map (fun h => (h, gd)) (dedup_rels (map head rs)) ++ ms_flags ms) (ms_cache ms) (ms_valid ms)).

Definition wstratum (fuel : nat) (D : list reldecl) (ms : mstate) (rs : list rule) : option mstate :=
  if cacheable D rs then skip_stratum fuel ms rs else plain_stratum fuel ms rs.

Fixpoint wstrata (fuel : nat) (D : list reldecl) (ms : mstate) (ss : list (list rule)) : option mstate :=
  match ss with
  | [] => Some ms
  | rs :: ss' => do ms' <- wstratum fuel D ms rs; wstrata fuel D ms' ss'
  end.

(** The heads whose tables are carried, in order. *)
Definition wheads (p : prog) : list rel :=
  flat_map (fun rs => if cacheable (decls p) rs then dedup_rels (map head rs) else []) (strata p).

(** A carried table read as an array. *)
Definition view (c : nat) : ge := XIf gtrue (XGlob c) (XPrim PArr [XNil]).

(** A table of one row. *)
Definition one_row (fs : list ge) : ge := XPrim PArr [XCons (XTup fs) XNil].

(** [n] empty row lists. *)
Definition nils (n : nat) : list ge := map (fun _ => XNil) (seq 0 n).

Definition genw (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel && strata_sep (strata p) []) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  let H := wheads p in
  let m := length H in
  let K := states ++ wnames (S m) in
  if negb (rstrict K) then None else
  let nc := k + m + 1 in
  do stys <- all_some (map (lookup tys) states);
  do htys <- all_some (map (lookup tys) H);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let gv0 := n + nc + n in
  let grow := gv0 + (k + m) in
  let gvalid := S grow in
  let gf0 := S gvalid in
  let encs := map (enc_c tys cidx) ridx in
  let views := map (fun j => view (n + j)) (seq 0 (k + m)) in
  let aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)] in
  (* each relation's flag at the start: the carried flag, or input facts now, or no tick before *)
  let bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n) in
  let C0 := mk_cctx (combine R (seq (n + nc) n)) tys in
  let s0 := mk_gstate (encs ++ views ++ aux ++ bflags) (gf0 + n) C0 in
  let ms0 := mk_mstate s0 (combine R (seq gf0 n)) (combine H (seq (gv0 + k) m)) gvalid in
  do ms1 <- wstrata fuel D ms0 (strata p);
  let s1 := ms_g ms1 in
  do s2n <- skip_next (gs_ctx s1) gvalid (ms_flags ms1) (next_rules p) (combine states (combine (seq gv0 k) sins)) s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  do hT <- all_some (map (tabof (gs_ctx s2)) H);
  let sidx := combine states nexts in
  let oflags := map (fun ir => match lookup sidx (fst ir) with
                               | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                       (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                               | None => nonempty_in (snd ir)
                               end) ridx in
  (* the outputs; each carried table's added rows, then its removed rows
     (none for the cache tables); the next carried tables, each a global
     (the flags row is the last definition: the Wasm step's tables are
     then read from globals, as [GirWasmCarriedStep.plan_static] has them) *)
  let step := mk_gprog (gs_defs s2 ++ [one_row (oflags ++ [gtrue])])
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ (map (fun x => XGlob (snd (fst x))) nexts ++ nils (S m))
                       ++ (map (fun x => XGlob (snd x)) nexts ++ nils (S m))
                       ++ (map (fun x => XGlob (fst (fst x))) nexts
                           ++ map XGlob hT ++ [XGlob (gs_ng s2)]))) in
  (* the state tables from their facts; the head tables empty, typed, not
     read from the (empty) inputs the host gives for them; the flags row;
     each a definition, the tables the globals in order *)
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)
                        ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                        ++ [one_row (map (fun _ => gtrue) R ++ [gfalse])])
                       (XTup (map XGlob (seq nc nc))) in
  let dump := mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys) ++ nils (S m))) in
  Some (mk_gcodec step load dump R outs K).

(** The column types of the carried tables, for the host: the state
    relations', the cached heads', and the flags row's. *)
Definition genw_sts (p : prog) : option (list (list ty)) :=
  let D := decls p in
  match all_some (map (cols D) (states_of p ++ wheads p)) with
  | Some l => Some (l ++ [repeat TBool (S (length (rsort (map rname D))))])
  | None => None
  end.

(** ** What the carried tables stand for

    The state tables stand for the state; the flags table has one row of
    [n] flags and the valid bit; when that is set, there is a database
    [d0p] (that tick's) whose strata reach [dfp], whose cached heads the
    head tables stand for, which has the state's facts of every relation
    whose flag is clear, and whose next state is the state. *)
Definition crepw (fuel : nat) (p : prog) (t : ctabs) (s : db) : Prop :=
  let k := length (states_of p) in
  let H := wheads p in
  let m := length H in
  let R := rsort (map rname (decls p)) in
  let n := length R in
  length t = k + m + 1 /\ crep p (firstn k t) s /\
  exists bs vb, nth_error t (k + m) = Some (GA [GT (map GB bs ++ [GB vb])]) /\ length bs = n /\
  (vb = true -> exists d0p dfp, StronglySorted flt d0p /\ run_strata fuel (strata p) d0p = Some dfp /\
     (forall r ts f, cols (decls p) r = Some ts -> In f (slice dfp r) -> length (snd f) = length ts) /\
     (forall i h, nth_error H i = Some h -> exists g, nth_error t (k + i) = Some g /\ trep dfp h g) /\
     (forall q x, nth_error R q = Some x -> nth_error bs q = Some false -> same_on (fun y => y = x) d0p s) /\
     (forall f, In f s <-> In f (fst (apply_all dfp (next_rules p) [])))).

Lemma crepw_sorted : forall fuel p t s, crepw fuel p t s -> StronglySorted flt s.
Proof. intros fuel p t s [_ [[_ [S _]] _]]. exact S. Qed.

(** ** One stratum, either kind *)

(** What [skip_stratum_ok] says of a stratum's code. *)
Definition wspec (fuel : nat) (ms : mstate) (rs : list rule) (ms' : mstate) : Prop :=
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\
    (forall x, tabof (gs_ctx (ms_g ms)) x <> None -> tabof (gs_ctx (ms_g ms')) x <> None) /\
    ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) ->
      (vb = true -> exists ss dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel (rs :: ss) dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         (forall h, In h (heads rs) -> ~ In h (flat_map heads ss))) ->
      forall G', run_defs G ds = Some G' ->
      exists d', saturate fuel rs d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\
        (vb = true -> forall ss dfp dp, cached G (ms_cache ms) dfp -> StronglySorted flt dp ->
           run_strata fuel (rs :: ss) dp = Some dfp -> synced G (ms_flags ms) d dp ->
           (forall h, In h (heads rs) -> ~ In h (flat_map heads ss)) ->
           exists dp', saturate fuel rs dp = Some dp' /\ run_strata fuel ss dp' = Some dfp /\
             StronglySorted flt dp' /\ synced G' (ms_flags ms') d' dp').

Lemma skip_stratum_wspec : forall fuel ms rs ms', 0 < fuel -> skip_stratum fuel ms rs = Some ms' -> wspec fuel ms rs ms'.
Proof. intros fuel ms rs ms' Hf H. exact (skip_stratum_ok fuel ms rs ms' Hf H). Qed.

Lemma lookup_const : forall {A} (hs : list rel) (a : A) x,
  lookup (map (fun h => (h, a)) hs) x = if existsb (String.eqb x) hs then Some a else None.
Proof.
  intros A hs a x. induction hs as [|h hs IH]; [reflexivity |]. cbn [map lookup existsb].
  destruct (String.eqb x h) eqn:E; [reflexivity | exact IH].
Qed.

Lemma existsb_eqb_in : forall x hs, existsb (String.eqb x) hs = true <-> In x hs.
Proof.
  intros x hs. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply String.eqb_eq in E. subst. exact Hy.
  - intros Hx. exists x. split; [exact Hx | apply String.eqb_refl].
Qed.

Theorem plain_stratum_ok : forall fuel ms rs ms', 0 < fuel -> plain_stratum fuel ms rs = Some ms' -> wspec fuel ms rs ms'.
Proof.
  intros fuel [s F Cc gv] rs ms' Hfu Hs. unfold plain_stratum in Hs. cbn [ms_g ms_flags ms_cache ms_valid] in *.
  set (anyf := XIf (XGlob gv) (any_flag F (stratum_rels rs)) gtrue) in *.
  set (s1 := add_def s anyf) in *.
  destruct (cg_stratum fuel s1 rs) as [s2|] eqn:Hs2; [| discriminate]. cbn [obind] in Hs.
  injection Hs as <-. unfold wspec. cbn [ms_g ms_flags ms_cache ms_valid].
  set (hs := dedup_rels (map head rs)) in *.
  destruct (cg_stratum_ok fuel s1 rs s2 Hfu Hs2) as [ds' [Hds' [Hng' [Hty' [Hdom' Hsem']]]]].
  exists (anyf :: ds').
  split; [rewrite Hds'; unfold s1, add_def; cbn [gs_defs]; rewrite <- app_assoc; reflexivity |].
  split; [rewrite Hng'; unfold s1, add_def; cbn [gs_ng length]; lia |].
  split; [rewrite Hty'; reflexivity |].
  split; [intros x Hx; apply Hdom'; exact Hx |].
  split; [reflexivity |]. split; [reflexivity |].
  intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'.
  destruct (any_flag_ok G [] F (stratum_rels rs) Hfl) as [b0 [Eb0 [Fb0 _]]].
  set (bd := if vb then b0 else true).
  assert (Ea : geval G [] anyf = Some (GB bd)).
  { unfold anyf. rewrite geval_if. cbn [geval]. rewrite Hvb. unfold bd. destruct vb; [exact Eb0 | reflexivity]. }
  rewrite run_defs_cons, Ea in HG'.
  set (G1 := G ++ [GB bd]) in *.
  assert (LG1 : length G1 = gs_ng s1) by (unfold G1, s1, add_def; rewrite length_app, HG; cbn; lia).
  assert (HG1 : nth_error G1 (gs_ng s) = Some (GB bd)) by (unfold G1; rewrite nth_error_app2, HG, PeanoNat.Nat.sub_diag by lia; reflexivity).
  destruct (Hsem' G1 d LG1 (tabs_ok_app G _ (gs_ctx s) d Ht) Ha Sd G' HG') as [d' [Hsat [Sd' [LG' [Ht' Ha']]]]].
  destruct (run_defs_prefix ds' G1 G' HG') as [G2 EG'].
  assert (Hpref : forall x g, nth_error G x = Some g -> nth_error G' x = Some g).
  { intros x g Hx. rewrite EG'. unfold G1. rewrite <- app_assoc. apply nth_error_app_l, Hx. }
  assert (Hgd : nth_error G' (gs_ng s) = Some (GB bd)) by (rewrite EG'; apply nth_error_app_l, HG1).
  assert (Hlk : forall x f, lookup (map (fun h => (h, gs_ng s)) hs ++ F) x = Some f ->
            (In x hs /\ f = gs_ng s) \/ (~ In x hs /\ lookup F x = Some f)).
  { intros x f Hf. rewrite lookup_app, lookup_const in Hf.
    destruct (existsb (String.eqb x) hs) eqn:E.
    - left. injection Hf as <-. split; [apply existsb_eqb_in, E | reflexivity].
    - right. split; [intros Hx; apply existsb_eqb_in in Hx; congruence | exact Hf]. }
  assert (Hnh : forall x, ~ In x hs -> ~ In x (heads rs)) by (intros x Hx H; apply Hx, hs_heads, H).
  exists d'. split; [exact Hsat |]. split; [exact Sd' |]. split; [exact LG' |].
  split; [exact Ht' |]. split; [exact Ha' |].
  split.
  { intros x f Hf. destruct (Hlk x f Hf) as [[_ ->] | [_ Hf']]; [eauto |].
    destruct (Hfl x f Hf') as [b Hb]. exists b. exact (Hpref f _ Hb). }
  intros Evb ss dfp dp Hca Sdp Hrs2 Hsy Hsep. cbn [run_strata] in Hrs2.
  destruct (saturate fuel rs dp) as [dp'|] eqn:Hsat'; [| discriminate].
  assert (Sdp' : StronglySorted flt dp') by exact (saturate_sorted' _ _ _ _ Sdp Hsat').
  exists dp'. split; [reflexivity |]. split; [exact Hrs2 |]. split; [exact Sdp' |].
  intros x f Hf Hff. destruct (Hlk x f Hf) as [[Hin ->] | [Hin Hf']].
  - (* a head: the stratum's relations kept their facts, so its heads did *)
    rewrite Hgd in Hff. injection Hff as Hbd. unfold bd in Hbd. rewrite Evb in Hbd.
    assert (Hsame : same_on (rs_rels rs) d dp).
    { intros y vs Hy. rewrite <- stratum_rels_in in Hy.
      destruct (Fb0 Hbd y Hy) as [f' [Hf'' Gf']]. exact (Hsy y f' Hf'' Gf' y vs eq_refl). }
    pose proof (saturate_ref_frame fuel rs d dp Sd Sdp Hsame) as Hfr.
    rewrite <- !saturate_eq, Hsat, Hsat' in Hfr.
    intros y vs ->. apply Hfr. unfold rs_rels. apply in_app_iff. right. apply hs_heads. exact Hin.
  - assert (Hff' : nth_error G f = Some (GB false)).
    { destruct (Hfl x f Hf') as [b Hb]. rewrite (Hpref f _ Hb) in Hff. injection Hff as ->. exact Hb. }
    apply (same_trans _ d' d dp'); [apply same_sym, (saturate_other fuel rs d d' Hsat x (Hnh x Hin)) |].
    apply (same_trans _ d dp dp'); [exact (Hsy x f Hf' Hff') | exact (saturate_other fuel rs dp dp' Hsat' x (Hnh x Hin))].
Qed.

Lemma wstratum_ok : forall fuel D ms rs ms', 0 < fuel -> wstratum fuel D ms rs = Some ms' -> wspec fuel ms rs ms'.
Proof.
  intros fuel D ms rs ms' Hf H. unfold wstratum in H. destruct (cacheable D rs).
  - exact (skip_stratum_wspec fuel ms rs ms' Hf H).
  - exact (plain_stratum_ok fuel ms rs ms' Hf H).
Qed.

(** ** All strata ([GirSkip.skip_strata_ok], for either kind) *)

Theorem wstrata_ok : forall fuel D ss ms ms', 0 < fuel -> wstrata fuel D ms ss = Some ms' ->
  exists ds, gs_defs (ms_g ms') = gs_defs (ms_g ms) ++ ds /\ gs_ng (ms_g ms') = gs_ng (ms_g ms) + length ds /\
    cc_ty (gs_ctx (ms_g ms')) = cc_ty (gs_ctx (ms_g ms)) /\
    (forall x, tabof (gs_ctx (ms_g ms)) x <> None -> tabof (gs_ctx (ms_g ms')) x <> None) /\
    ms_cache ms' = ms_cache ms /\ ms_valid ms' = ms_valid ms /\
    forall G d vb, length G = gs_ng (ms_g ms) -> tabs_ok G (gs_ctx (ms_g ms)) d -> arity_ok (gs_ctx (ms_g ms)) d ->
      StronglySorted flt d -> flags_ok G (ms_flags ms) -> nth_error G (ms_valid ms) = Some (GB vb) ->
      (vb = true -> exists dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
         StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G (ms_flags ms) d dp /\
         strata_sep ss [] = true) ->
      forall G', run_defs G ds = Some G' ->
      exists d', run_strata fuel ss d = Some d' /\ StronglySorted flt d' /\ length G' = gs_ng (ms_g ms') /\
        tabs_ok G' (gs_ctx (ms_g ms')) d' /\ arity_ok (gs_ctx (ms_g ms')) d' /\ flags_ok G' (ms_flags ms') /\
        (vb = true -> forall dfp dp, cached G (ms_cache ms) dfp -> arity_ok (gs_ctx (ms_g ms)) dfp ->
           StronglySorted flt dp -> run_strata fuel ss dp = Some dfp -> synced G (ms_flags ms) d dp ->
           strata_sep ss [] = true -> synced G' (ms_flags ms') d' dfp).
Proof.
  intros fuel D ss. induction ss as [|rs ss IH]; intros ms ms' Hfu Hc; cbn [wstrata] in Hc.
  - injection Hc as <-. exists []. rewrite app_nil_r, PeanoNat.Nat.add_0_r. repeat split; auto.
    intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'. cbn in HG'. injection HG' as <-. exists d. cbn [run_strata].
    split; [reflexivity |]. split; [exact Sd |]. split; [exact HG |]. split; [exact Ht |]. split; [exact Ha |].
    split; [exact Hfl |]. intros _ dfp0 dp0 _ _ _ Hr Hsy _. cbn in Hr. injection Hr as <-. exact Hsy.
  - destruct (wstratum fuel D ms rs) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hc.
    destruct (wstratum_ok fuel D ms rs ms1 Hfu Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 [Hca1 [Hva1 Hsem1]]]]]]].
    destruct (IH ms1 ms' Hfu Hc) as [ds2 [Hds2 [Hng2 [Hty2 [Hdom2 [Hca2 [Hva2 Hsem2]]]]]]].
    exists (ds1 ++ ds2). split; [rewrite Hds2, Hds1, app_assoc; reflexivity |].
    split; [rewrite Hng2, Hng1, length_app; lia |]. split; [rewrite Hty2, Hty1; reflexivity |].
    split; [auto |]. split; [rewrite Hca2, Hca1; reflexivity |]. split; [rewrite Hva2, Hva1; reflexivity |].
    intros G d vb HG Ht Ha Sd Hfl Hvb Hpre G' HG'. rewrite run_defs_app in HG'.
    destruct (run_defs G ds1) as [G1|] eqn:HG1; [| discriminate].
    assert (Hpre1 : vb = true -> exists ss' dfp dp, cached G (ms_cache ms) dfp /\ arity_ok (gs_ctx (ms_g ms)) dfp /\
              StronglySorted flt dp /\ run_strata fuel (rs :: ss') dp = Some dfp /\ synced G (ms_flags ms) d dp /\
              (forall h, In h (heads rs) -> ~ In h (flat_map heads ss'))).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep]]]]]]].
      exists ss, dfp, dp. split; [exact Hca |]. split; [exact Had |]. split; [exact Sdp |]. split; [exact Hr |].
      split; [exact Hsy |]. intros h Hh. exact (proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)). }
    destruct (Hsem1 G d vb HG Ht Ha Sd Hfl Hvb Hpre1 G1 HG1) as [d1 [Hsat [Sd1 [LG1 [Ht1 [Ha1 [Hfl1 Hsy1]]]]]]].
    destruct (run_defs_prefix ds1 G G1 HG1) as [G0 EG1].
    assert (Hvb1 : nth_error G1 (ms_valid ms1) = Some (GB vb)) by (rewrite Hva1, EG1; apply nth_error_app_l, Hvb).
    assert (Hpre2 : vb = true -> exists dfp dp, cached G1 (ms_cache ms1) dfp /\ arity_ok (gs_ctx (ms_g ms1)) dfp /\
              StronglySorted flt dp /\ run_strata fuel ss dp = Some dfp /\ synced G1 (ms_flags ms1) d1 dp /\
              strata_sep ss [] = true).
    { intros Evb. destruct (Hpre Evb) as [dfp [dp [Hca [Had [Sdp [Hr [Hsy Hsep]]]]]]].
      destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)))
        as [dp' [_ [Hr' [Sdp' Hsy']]]].
      exists dfp, dp'. split; [rewrite Hca1, EG1; apply cached_app, Hca |].
      split; [apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |].
      split; [exact Sdp' |]. split; [exact Hr' |]. split; [exact Hsy' |]. exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep))). }
    destruct (Hsem2 G1 d1 vb LG1 Ht1 Ha1 Sd1 Hfl1 Hvb1 Hpre2 G' HG') as [d2 [Hr2 [Sd2 [LG' [Ht2 [Ha2 [Hfl2 Hsy2]]]]]]].
    exists d2. cbn [run_strata]. rewrite Hsat. split; [exact Hr2 |]. split; [exact Sd2 |]. split; [exact LG' |].
    split; [exact Ht2 |]. split; [exact Ha2 |]. split; [exact Hfl2 |].
    intros Evb dfp dp Hca Had Sdp Hr Hsy Hsep. cbn [run_strata] in Hr.
    destruct (Hsy1 Evb ss dfp dp Hca Sdp Hr Hsy (fun h Hh => proj1 (proj1 (strata_sep_cons _ _ _ Hsep) h Hh)))
      as [dp' [Hsat' [Hr' [Sdp' Hsy']]]].
    apply (Hsy2 Evb dfp dp'); [rewrite Hca1, EG1; apply cached_app, Hca | apply (arity_ty (gs_ctx (ms_g ms))); [rewrite Hty1; reflexivity | exact Had] |
                              exact Sdp' | exact Hr' | exact Hsy' | exact (proj2 (proj2 (strata_sep_cons _ _ _ Hsep)))].
Qed.

Lemma wheads_nodup : forall p, strata_sep (strata p) [] = true -> NoDup (wheads p).
Proof.
  intros p. unfold wheads. generalize (strata p). intros ss. induction ss as [|rs ss IH]; intros Hs; [constructor |].
  cbn [flat_map]. destruct (strata_sep_cons _ _ _ Hs) as [Hh [_ Hs']].
  destruct (cacheable (decls p) rs) eqn:Ec; [| exact (IH Hs')].
  apply NoDup_app; [apply dedup_rels_nodup | exact (IH Hs') |].
  intros a Ha Hb. apply hs_heads in Ha. apply (proj1 (Hh a Ha)).
  apply in_flat_map in Hb as [rs' [Hrs' Hb]]. apply in_flat_map. exists rs'. split; [exact Hrs' |].
  revert Hb. destruct (cacheable (decls p) rs'); intros Hb; [apply hs_heads, Hb | destruct Hb].
Qed.

Lemma wheads_in : forall p h, In h (wheads p) ->
  exists rs, In rs (strata p) /\ cacheable (decls p) rs = true /\ In h (heads rs).
Proof.
  intros p h Hh. unfold wheads in Hh. apply in_flat_map in Hh as [rs [Hrs Hh]].
  exists rs. split; [exact Hrs |]. revert Hh. destruct (cacheable (decls p) rs); intros Hh; [| destruct Hh].
  split; [reflexivity | apply hs_heads, Hh].
Qed.

Lemma wnames_length : forall n, length (wnames n) = n.
Proof. intros n. unfold wnames. rewrite length_map, length_seq. reflexivity. Qed.

(** Which entry of a list of flags each value is (a step's computed flags). *)
Lemma gevals_bools : forall G rho (es : list ge) (P : nat -> bool -> Prop),
  (forall q e, nth_error es q = Some e -> exists b, geval G rho e = Some (GB b) /\ P q b) ->
  exists bs, gevals G rho es = Some (map GB bs) /\ length bs = length es /\
    forall q b, nth_error bs q = Some b -> P q b.
Proof.
  intros G rho es. induction es as [|e es IH]; intros P Hp.
  - exists []. split; [reflexivity |]. split; [reflexivity |]. intros q b Hq. destruct q; discriminate.
  - destruct (Hp 0 e eq_refl) as [b0 [E0 P0]].
    destruct (IH (fun q => P (S q))) as [bs [Ev [Lb Pb]]]; [intros q e' Hq; exact (Hp (S q) e' Hq) |].
    exists (b0 :: bs). cbn [gevals]. rewrite E0, Ev. split; [reflexivity |]. split; [cbn; rewrite Lb; reflexivity |].
    intros [|q] b Hq; cbn in Hq; [injection Hq as <-; exact P0 | exact (Pb q b Hq)].
Qed.

(** A one-row table of computed fields. *)
Lemma one_row_ok : forall G fs vs, gevals G [] fs = Some vs -> geval G [] (one_row fs) = Some (GA [GT vs]).
Proof.
  intros G fs vs H. unfold one_row. rewrite geval_prim. cbn [gevals]. rewrite geval_cons, geval_tup, H.
  reflexivity.
Qed.

Lemma gevals_trues : forall G rho (l : list rel),
  gevals G rho (map (fun _ => gtrue) l) = Some (map GB (map (fun _ => true) l)).
Proof. intros G rho l. induction l as [|x l IH]; [reflexivity |]. cbn [map gevals]. rewrite IH. reflexivity. Qed.

(** ** The load *)

Lemma genw_shape : forall fuel p g, genw fuel p = Some g ->
  exists tys stys htys,
    all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))) = Some tys /\
    all_some (map (lookup tys) (states_of p)) = Some stys /\
    all_some (map (lookup tys) (wheads p)) = Some htys /\
    gk_states g = states_of p ++ wnames (S (length (wheads p))) /\
    rstrict (states_of p ++ wnames (S (length (wheads p)))) = true /\
    rstrict (rsort (map rname (decls p))) = true /\
    gk_load g = mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 (length (states_of p))) stys)
                          ++ map (fun ts => XPrim PArr [XPrim (PSortRows ts) [XNil]]) htys
                          ++ [one_row (map (fun _ => gtrue) (rsort (map rname (decls p))) ++ [gfalse])])
                         (XTup (map XGlob (seq (length (states_of p) + length (wheads p) + 1)
                                               (length (states_of p) + length (wheads p) + 1)))).
Proof.
  intros fuel p g Hg. unfold genw in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg. apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hok _].
  apply andb_true_iff in Hok as [_ Hrs].
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols (decls p) r)) (rsort (map rname (decls p)))))
    as [tys|] eqn:Htys; [| discriminate]. cbn [obind] in Hg.
  match type of Hg with context [rstrict ?K] =>
    match K with _ ++ _ => destruct (rstrict K) eqn:HK; [| discriminate] end end.
  cbn [negb] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [stys|] eqn:Hstys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some (map (lookup tys) ?st)] =>
    destruct (all_some (map (lookup tys) st)) as [htys|] eqn:Hhtys; [| discriminate] end. cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] =>
    match l with map (lookup _) _ => destruct (all_some l) as [sins|]; [| discriminate] end end.
  cbn [obind] in Hg.
  match type of Hg with context [wstrata ?f ?D ?s0 ?ss] => destruct (wstrata f D s0 ss) as [ms1|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [skip_next ?C ?gv ?F ?rs ?hs ?s ?a] =>
    destruct (skip_next C gv F rs hs s a) as [[s2 nexts]|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [outt|]; [| discriminate] end.
  cbn [obind] in Hg.
  match type of Hg with context [all_some ?l] => destruct (all_some l) as [hT|]; [| discriminate] end.
  cbn [obind] in Hg. injection Hg as <-.
  exists tys, stys, htys. repeat split; auto.
Qed.

Theorem genw_load_spec : forall fuel p g s t,
  genw fuel p = Some g -> StronglySorted flt s -> (forall f, In f s -> In (fst f) (states_of p)) ->
  genc_load g s = Some t -> crepw fuel p t s.
Proof.
  intros fuel p g s t Hg Ss Hsr Hl.
  destruct (genw_shape fuel p g Hg) as [tys [stys [htys [Htys [Hstys [Hhtys [Hst [HK [Hrs Hload]]]]]]]]].
  set (states := states_of p) in *. set (k := length states) in *.
  set (R := rsort (map rname (decls p))) in *. set (H := wheads p) in *. set (m := length H) in *.
  set (K := states ++ wnames (S m)) in *.
  assert (SK : StronglySorted slt K) by exact (rstrict_sorted _ HK).
  assert (LK : length K = k + m + 1) by (unfold K; rewrite length_app, wnames_length; lia).
  assert (Lst : length stys = k) by exact (all_some_length' _ _ _ Hstys).
  assert (Lht : length htys = m) by exact (all_some_length' _ _ _ Hhtys).
  unfold genc_load in Hl. rewrite Hst, (split_rels_spec K s Ss SK), Hload in Hl.
  unfold ir_load, ir_load_ref, run_prog in Hl. cbn [gp_defs gp_main] in Hl.
  set (Gin := map raw_rows (map (fun r => rel_args r s) K)) in *.
  assert (LGin : length Gin = k + m + 1) by (unfold Gin; rewrite !length_map; exact LK).
  destruct (run_defs Gin _) as [G'|] eqn:HG'; [| discriminate].
  destruct (run_defs_nth _ Gin G' HG') as [vs [-> [Lvs Hvs]]].
  assert (LA : length (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys)) = k)
    by (rewrite length_map, length_combine, length_seq, Lst; lia).
  rewrite !length_app, LA, length_map, Lht in Lvs. cbn [length] in Lvs.
  rewrite geval_tup in Hl.
  set (L := map XGlob (seq (k + m + 1) (k + m + 1))) in Hl.
  destruct (gevals (Gin ++ vs) [] L) as [tv|] eqn:Hev; [| discriminate].
  injection Hl as <-.
  assert (Ltv : length tv = k + m + 1).
  { rewrite (gevals_length _ _ _ _ Hev). unfold L. rewrite length_map, length_seq. reflexivity. }
  assert (Hnth : forall x e, nth_error L x = Some e -> exists v, nth_error tv x = Some v /\ geval (Gin ++ vs) [] e = Some v).
  { intros x e Hx. destruct (gevals_nth _ [] L tv x e Hev Hx) as [v [Hv Gv]]. eauto. }
  split; [exact Ltv |]. split.
  - split; [rewrite length_firstn; change (length (states_of p)) with k; lia |]. split; [exact Ss |]. split; [exact Hsr |].
    intros j h Hj. fold states in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup tys) states stys j h Hstys Hj) as [ts [Hts Hsj]].
    destruct (Hvs j (XPrim PArr [enc_rows j ts])) as [v [Hv Gv]].
    { rewrite nth_error_app1 by (rewrite length_map, length_combine, length_seq, Lst; lia).
      rewrite nth_error_map. rewrite (nth_error_combine' (seq 0 k) stys j j ts); [reflexivity | | exact Hsj].
      rewrite nth_error_seq' by lia. reflexivity. }
    assert (HKj : nth_error K j = Some h) by (unfold K; rewrite nth_error_app1 by lia; exact Hj).
    assert (HGi : nth_error (Gin ++ firstn j vs) j = Some (raw_rows (rel_args h s))).
    { rewrite nth_error_app1 by lia. unfold Gin. rewrite !nth_error_map, HKj. reflexivity. }
    destruct (enc_def_ok _ j ts (rel_args h s) v HGi Gv) as [gs [-> [Hgs Hl']]].
    exists gs, ts. split.
    + destruct (Hnth j (XGlob (k + m + 1 + j))) as [w [Hw Gw]].
      { unfold L. rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
      cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia. replace (k + m + 1 + j - length Gin) with j in Gw by lia.
      rewrite Hv in Gw. injection Gw as <-. rewrite nth_error_firstn.
      destruct (Nat.ltb j _) eqn:E; [exact Hw | apply PeanoNat.Nat.ltb_ge in E; unfold k, states in Hjk; lia].
    + split; [| auto]. rewrite <- (lookup_tys (decls p) _ tys Htys h); [exact Hts |].
      apply nth_error_In in Hj. unfold states, states_of in Hj. apply filter_In in Hj as [Hj _]. exact Hj.
  - exists (map (fun _ => true) R), false. split; [| split; [rewrite length_map; reflexivity | discriminate]].
    destruct (Hnth (k + m) (XGlob (k + m + 1 + (k + m)))) as [w [Hw Gw]].
    { unfold L. rewrite nth_error_map, nth_error_seq' by lia. reflexivity. }
    destruct (Hvs (k + m) (one_row (map (fun _ => gtrue) R ++ [gfalse]))) as [v [Hv Gv]].
    { rewrite nth_error_app2, LA by (rewrite LA; lia). replace (k + m - k) with m by lia.
      rewrite nth_error_app2 by (rewrite length_map, Lht; lia).
      rewrite length_map, Lht, PeanoNat.Nat.sub_diag. reflexivity. }
    rewrite (one_row_ok _ _ (map GB (map (fun _ => true) R) ++ [GB false])) in Gv
      by (rewrite GirProof.gevals_app, gevals_trues; reflexivity).
    injection Gv as <-.
    cbn [geval] in Gw. rewrite nth_error_app2 in Gw by lia.
    replace (k + m + 1 + (k + m) - length Gin) with (k + m) in Gw by lia.
    rewrite Hv in Gw. injection Gw as <-. exact Hw.
Qed.

(** ** A tick *)

Lemma nth_error_combine_inv : forall {A B} (l1 : list A) (l2 : list B) i a b,
  nth_error (combine l1 l2) i = Some (a, b) -> nth_error l1 i = Some a /\ nth_error l2 i = Some b.
Proof.
  intros A B l1. induction l1 as [|x l1 IH]; intros [|y l2] i a b Hc; destruct i; cbn in *; try discriminate.
  - injection Hc as <- <-. split; reflexivity.
  - exact (IH l2 i a b Hc).
Qed.

Lemma pget0 : forall x l, prim_sem PGet [GA (x :: l); GI 0] = Some x.
Proof. reflexivity. Qed.

Theorem genw_tick_spec : forall fuel p g t s inputs t' adds dels outs,
  genw fuel p = Some g -> crepw fuel p t s ->
  genc_tick g t inputs = Some (t', adds, dels, outs) ->
  exists s', tick fuel p s inputs = Some (s', outs) /\ crepw fuel p t' s' /\ adds = fresh s' s /\ dels = fresh s s'.
Proof.
  intros fuel p g t s inputs t' adds dels outs Hg Hcm Hr.
  destruct Hcm as [Lt [Hcr [bs [vb [Hfl [Lbs Hval]]]]]].
  pose proof Hcr as [Ltk [Ss [Hsr Hst]]].
  unfold genw in Hg.
  destruct (wf_prog p && rstrict (rsort (map rname (decls p))) && Nat.ltb 0 fuel && strata_sep (strata p) []) eqn:Hok;
    [| discriminate].
  cbn [negb] in Hg.
  apply andb_true_iff in Hok as [Hok Hsep]. apply andb_true_iff in Hok as [Hok Hfuel].
  apply andb_true_iff in Hok as [Hwf Hrs]. apply PeanoNat.Nat.ltb_lt in Hfuel.
  set (D := decls p) in *. set (R := rsort (map rname D)) in *.
  pose proof (rstrict_sorted R Hrs) as SR. pose proof (slt_nodup R SR) as NdR.
  destruct (all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R)) as [tys|] eqn:Htys; [| discriminate].
  cbn [obind] in Hg.
  set (n := length R) in *.
  set (outs0 := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R) in *.
  set (states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R) in *.
  assert (Est : states = states_of p) by reflexivity.
  assert (SS : StronglySorted slt states) by apply (filter_sorted_sub _ R SR).
  assert (NdS : NoDup states) by apply (slt_nodup _ SS).
  set (k := length states) in *.
  change (length (states_of p)) with k in Lt, Hfl, Hval, Hcr, Ltk.
  set (H := wheads p) in *. set (m := length H) in *.
  assert (NdH : NoDup H) by exact (wheads_nodup p Hsep).
  destruct (rstrict (states ++ wnames (S m))) eqn:HK; [| discriminate]. cbn [negb] in Hg.
  set (K := states ++ wnames (S m)) in *.
  assert (SK : StronglySorted slt K) by exact (rstrict_sorted _ HK).
  assert (NdK : NoDup K) by exact (slt_nodup _ SK).
  set (nc := k + m + 1) in *.
  assert (LK : length K = nc) by (unfold K, nc; rewrite length_app, wnames_length; lia).
  destruct (all_some (map (lookup tys) states)) as [stys|] eqn:Hstys; [| discriminate]. cbn [obind] in Hg.
  destruct (all_some (map (lookup tys) H)) as [htys|] eqn:Hhtys; [| discriminate]. cbn [obind] in Hg.
  set (cidx := combine states (seq n k)) in *. set (ridx := combine R (seq 0 n)) in *.
  destruct (all_some (map (lookup ridx) states)) as [sins|] eqn:Hsins; [| discriminate]. cbn [obind] in Hg.
  set (gv0 := n + nc + n) in *.
  set (grow := gv0 + (k + m)) in *.
  set (gvalid := S grow) in *.
  set (gf0 := S gvalid) in *.
  set (encs := map (enc_c tys cidx) ridx) in *.
  set (views := map (fun j => view (n + j)) (seq 0 (k + m))) in *.
  set (aux := [XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]; XProj (S n) n (XGlob grow)]) in *.
  set (bflags := map (fun q => XIf (XGlob gvalid) (gor (XProj (S n) q (XGlob grow)) (nonempty_in q)) gtrue) (seq 0 n)) in *.
  set (C0 := mk_cctx (combine R (seq (n + nc) n)) tys) in *.
  set (s0 := mk_gstate (encs ++ views ++ aux ++ bflags) (gf0 + n) C0) in *.
  set (F0 := combine R (seq gf0 n)) in *.
  set (Cc := combine H (seq (gv0 + k) m)) in *.
  set (ms0 := mk_mstate s0 F0 Cc gvalid) in *.
  destruct (wstrata fuel D ms0 (strata p)) as [ms1|] eqn:Hs1; [| discriminate]. cbn [obind] in Hg.
  set (hs := combine states (combine (seq gv0 k) sins)) in *.
  destruct (skip_next (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) hs (ms_g ms1) []) as [[s2 nexts]|] eqn:Hs2;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                    | Some T, Some ts => Some (T, ts) | _, _ => None end) outs0)) as [outt|] eqn:Hout;
    [| discriminate].
  cbn [obind] in Hg.
  destruct (all_some (map (tabof (gs_ctx s2)) H)) as [hT|] eqn:HhT; [| discriminate].
  cbn [obind] in Hg. injection Hg as <-.
  unfold genc_tick in Hr. cbn [gk_step gk_rels gk_outs gk_states gp_defs gp_main] in Hr.
  rewrite LK in Hr.
  assert (Sin : StronglySorted flt (norm inputs)) by exact (proj2 (norm_spec inputs)).
  rewrite (split_rels_spec R (norm inputs) Sin SR) in Hr.
  unfold ir_step, ir_step_ref, run_prog in Hr. cbn [gp_defs gp_main] in Hr.
  set (Gr0 := map raw_rows (map (fun r => rel_args r (norm inputs)) R)) in *.
  set (Gin := Gr0 ++ t) in *.
  assert (LGr0 : length Gr0 = n) by (unfold Gr0; rewrite !length_map; reflexivity).
  assert (LGin : length Gin = n + nc) by (unfold Gin; rewrite length_app, LGr0, Lt; reflexivity).
  destruct (wstrata_ok fuel D (strata p) ms0 ms1 Hfuel Hs1) as [ds1 [Hds1 [Hng1 [Hty1 [Hdom1 [Hca1 [Hva1 Hsem1]]]]]]].
  destruct (skip_next_ok (gs_ctx (ms_g ms1)) gvalid (ms_flags ms1) (next_rules p) hs (ms_g ms1) [] s2 nexts Hs2)
    as [ds2 [tl [Hds2 [Hng2 [Hctx2 [Hn [Ltl Hsem2]]]]]]].
  cbn [app] in Hn. subst nexts.
  rewrite Hds2, Hds1 in Hr. cbn [ms_g gs_defs s0 ms0] in Hr.
  rewrite (app_assoc encs views (aux ++ bflags)), (app_assoc (encs ++ views) aux bflags) in Hr.
  rewrite !run_defs_app in Hr.
  destruct (run_defs Gin encs) as [G1|] eqn:HG1; [| discriminate].
  destruct (run_defs G1 views) as [G1v|] eqn:HG1v; [| discriminate].
  destruct (run_defs G1v aux) as [G1a|] eqn:HG1a; [| discriminate].
  destruct (run_defs G1a bflags) as [G1b|] eqn:HG1b; [| discriminate].
  destruct (run_defs G1b ds1) as [G2|] eqn:HG2; [| discriminate].
  destruct (run_defs G2 ds2) as [Gf|] eqn:HGf; [| discriminate].
  (* the flags row, the last definition *)
  cbn [run_defs] in Hr.
  match type of Hr with context [geval Gf [] ?d] => destruct (geval Gf [] d) as [vf|] eqn:Hvf; [| discriminate] end.
  (* the carried values, as inputs *)
  assert (Ht_in : forall x v, nth_error t x = Some v -> nth_error Gin (n + x) = Some v).
  { intros x v Hx. unfold Gin. rewrite nth_error_app2, LGr0 by lia. replace (n + x - n) with x by lia. exact Hx. }
  assert (Hcar : forall j h, nth_error states j = Some h -> exists gs ts, nth_error t j = Some (GA gs) /\
             lookup tys h = Some ts /\ all_some (map row_args gs) = Some (rel_args h s) /\
             Forall (fun vs => length vs = length ts) (rel_args h s)).
  { intros j h Hj. destruct (Hst j h ltac:(rewrite <- Est; exact Hj)) as [gs [ts [Htj [Hts [Hgs Hl]]]]].
    exists gs, ts. split.
    - rewrite nth_error_firstn in Htj. destruct (Nat.ltb j _); [exact Htj | discriminate].
    - split; [| auto]. rewrite (lookup_tys D R tys Htys h); [exact Hts |].
      apply nth_error_In in Hj. unfold states in Hj. apply filter_In in Hj as [Hj _]. exact Hj. }
  assert (Hrow : forall r i, nth_error R i = Some r -> nth_error Gin i = Some (raw_rows (rel_args r (norm inputs)))).
  { intros r i Hi. unfold Gin. rewrite nth_error_app1 by (rewrite LGr0; apply nth_error_Some_length' in Hi; exact Hi).
    unfold Gr0. rewrite !nth_error_map, Hi. reflexivity. }
  (* the encoded tables *)
  destruct (encs_c_ok Gin tys cidx inputs s (combine R (seq 0 n)) Gin G1 Ss) as [tbls [-> [Lte Ht0]]].
  { intros r i Hin. apply in_combine_seq in Hin as [_ Hi]. rewrite PeanoNat.Nat.sub_0_r in Hi. exact (Hrow r i Hi). }
  { intros r i c _ Ec. unfold cidx in Ec. apply (lookup_combine_seq states n r NdS c) in Ec as [j [Hj ->]].
    destruct (Hcar j r Hj) as [gs [ts [Hgs Hrest]]]. exists gs, ts. split; [exact (Ht_in _ _ Hgs) | exact Hrest]. }
  { intros r i _ Ec. apply rel_args_nil. intros f Hf Efr.
    assert (Hin : In (fst f) states) by (rewrite Est; exact (Hsr f Hf)).
    rewrite Efr in Hin. destruct (In_nth_error states r Hin) as [j Hj].
    assert (E : lookup cidx r = Some (n + j))
      by exact (proj2 (lookup_combine_seq states n r NdS (n + j)) (ex_intro _ j (conj Hj eq_refl))).
    congruence. }
  { exists []. rewrite app_nil_r. reflexivity. }
  { exact HG1. }
  assert (LG1 : length (Gin ++ tbls) = gv0)
    by (unfold gv0; rewrite length_app, LGin, Lte, length_combine, length_seq; lia).
  (* the views of the carried tables *)
  set (Vt := map (fun j => nth j t GU) (seq 0 (k + m))) in *.
  assert (Hview : run_defs (Gin ++ tbls) views = Some ((Gin ++ tbls) ++ Vt)).
  { unfold views, Vt. apply run_defs_map. intros j G'' Hj. apply in_seq in Hj as [_ Hj]. cbn [plus] in Hj.
    cbv beta. unfold view. rewrite geval_if. cbn [geval gtrue].
    rewrite <- app_assoc. apply nth_error_app_l. apply Ht_in. apply nth_error_nth'. unfold nc in Lt. lia. }
  rewrite Hview in HG1v. injection HG1v as <-.
  set (G1v := (Gin ++ tbls) ++ Vt) in *.
  assert (LG1v : length G1v = grow) by (unfold G1v, Vt, grow; rewrite length_app, LG1, length_map, length_seq; lia).
  (* the flags row and the valid bit *)
  set (row := map GB bs ++ [GB vb]) in *.
  assert (Lrow : length row = S n) by (unfold row; rewrite length_app, length_map, Lbs; cbn; lia).
  assert (Hflt : nth_error G1v (n + (k + m)) = Some (GA [GT row])).
  { unfold G1v. apply nth_error_app_l, nth_error_app_l. apply Ht_in. exact Hfl. }
  assert (E1 : geval G1v [] (XPrim PGet [XGlob (n + (k + m)); XConst (GI 0)]) = Some (GT row)).
  { rewrite geval_prim. cbn [gevals geval]. rewrite Hflt. cbn [gevals geval]. apply pget0. }
  assert (E2 : geval (G1v ++ [GT row]) [] (XProj (S n) n (XGlob grow)) = Some (GB vb)).
  { rewrite geval_proj. cbn [geval]. rewrite nth_error_app2, LG1v, PeanoNat.Nat.sub_diag by lia. cbn [nth_error].
    rewrite Lrow, PeanoNat.Nat.eqb_refl. unfold row. rewrite nth_error_app2 by (rewrite length_map; lia).
    rewrite length_map, Lbs, PeanoNat.Nat.sub_diag. reflexivity. }
  assert (Haux : run_defs G1v aux = Some (G1v ++ [GT row; GB vb])).
  { unfold aux. rewrite run_defs_cons, E1. cbv iota beta. rewrite run_defs_cons, E2. cbv iota beta. cbn [run_defs].
    rewrite <- app_assoc. reflexivity. }
  rewrite Haux in HG1a. injection HG1a as <-.
  set (G1a := G1v ++ [GT row; GB vb]) in *.
  assert (LG1a : length G1a = gf0) by (unfold G1a, gf0, gvalid; rewrite length_app, LG1v; cbn; lia).
  assert (Hgrow : nth_error G1a grow = Some (GT row))
    by (unfold G1a; rewrite nth_error_app2, LG1v, PeanoNat.Nat.sub_diag by lia; reflexivity).
  assert (Hgv : nth_error G1a gvalid = Some (GB vb)).
  { unfold G1a, gvalid. rewrite nth_error_app2, LG1v by lia. replace (S grow - grow) with 1 by lia. reflexivity. }
  (* the flags at the start *)
  set (ne := fun q => match nth_error R q with Some r => match rel_args r (norm inputs) with [] => false | _ => true end | None => false end).
  set (bv := fun q => GB (if vb then nth q bs false || ne q else true)).
  assert (Hbf : run_defs G1a bflags = Some (G1a ++ map bv (seq 0 n))).
  { apply run_defs_map. intros q G'' Hq. apply in_seq in Hq as [_ Hq]. cbn [plus] in Hq.
    rewrite geval_if. cbn [geval]. rewrite (nth_error_app_l _ _ _ _ Hgv).
    unfold bv. destruct vb; [| reflexivity].
    cbv iota. rewrite geval_gor, geval_proj. cbn [geval]. rewrite (nth_error_app_l _ _ _ _ Hgrow), Lrow, PeanoNat.Nat.eqb_refl.
    assert (Hq' : nth_error row q = Some (GB (nth q bs false))).
    { unfold row. rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map.
      rewrite (nth_error_nth' bs false) by lia. reflexivity. }
    cbv iota. rewrite Hq'. destruct (nth q bs false); [reflexivity |].
    destruct (nth_error R q) as [r|] eqn:Hrq; [| apply nth_error_None in Hrq; unfold n in Hq; lia].
    unfold G1a, G1v. rewrite <- !app_assoc.
    rewrite (nonempty_in_ok Gin _ [] q (rel_args r (norm inputs)) (Hrow r q Hrq)).
    unfold ne. rewrite Hrq. reflexivity. }
  rewrite Hbf in HG1b. injection HG1b as <-.
  set (G1b := G1a ++ map bv (seq 0 n)) in *.
  assert (Hpre0 : forall x v, nth_error (Gin ++ tbls) x = Some v -> nth_error G1b x = Some v).
  { intros x v Hx. unfold G1b, G1a, G1v. apply nth_error_app_l, nth_error_app_l, nth_error_app_l, Hx. }
  assert (Hview' : forall j, j < k + m -> nth_error G1b (gv0 + j) = Some (nth j t GU)).
  { intros j Hj. unfold G1b, G1a. apply nth_error_app_l, nth_error_app_l. unfold G1v.
    rewrite nth_error_app2, LG1 by lia. replace (gv0 + j - gv0) with j by lia.
    unfold Vt. rewrite nth_error_map, nth_error_seq' by exact Hj. reflexivity. }
  assert (Hvb0 : nth_error G1b gvalid = Some (GB vb)) by (unfold G1b; apply nth_error_app_l, Hgv).
  assert (HbvG : forall q, q < n -> nth_error G1b (gf0 + q) = Some (bv q)).
  { intros q Hq. unfold G1b. rewrite nth_error_app2, LG1a by lia. replace (gf0 + q - gf0) with q by lia.
    rewrite nth_error_map, nth_error_seq' by exact Hq. reflexivity. }
  (* the tables of the tick *)
  set (d0 := add_facts inputs s) in *.
  assert (Sd0 : StronglySorted flt d0) by (apply add_facts_sorted, Ss).
  assert (HT0 : tabs_ok G1b C0 d0).
  { intros r T ET. unfold tabof, C0 in ET. cbn [cc_tab] in ET.
    apply (lookup_combine_seq R (n + nc) r NdR T) in ET as [i [Hi ->]].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts [Hgs [_ [Hrows _]]]]].
    exists (GA gs). split.
    - apply Hpre0. rewrite nth_error_app2, LGin by lia.
      replace (n + nc + i - (n + nc)) with i by lia. exact Hgs.
    - exists gs. split; [reflexivity | exact Hrows]. }
  assert (HA0 : arity_ok C0 d0).
  { intros r ts f Hts Hf. unfold tyof, C0 in Hts. cbn [cc_ty] in Hts.
    pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    destruct (In_nth_error R r Hr0) as [i Hi].
    destruct (Ht0 i r i ltac:(exact (nth_combine_seq R 0 i r Hi))) as [gs [ts' [_ [Hts' [_ Hl]]]]].
    rewrite Hts in Hts'. injection Hts' as <-. apply (proj1 (Forall_forall _ _) Hl).
    rewrite rel_args_slice. apply in_map, Hf. }
  assert (HF0 : forall x f, lookup F0 x = Some f -> exists q, nth_error R q = Some x /\ f = gf0 + q /\ q < n).
  { intros x f Hf. apply (lookup_combine_seq R _ x NdR f) in Hf as [q [Hq ->]]. exists q. split; [exact Hq |].
    split; [reflexivity |]. apply nth_error_Some_length' in Hq. exact Hq. }
  assert (Hfl0 : flags_ok G1b F0).
  { intros x f Hf. destruct (HF0 x f Hf) as [q [_ [-> Hq]]]. rewrite (HbvG q Hq). unfold bv. eauto. }
  assert (HtysD : forall r ts, lookup tys r = Some ts -> cols D r = Some ts).
  { intros r ts Hts. pose proof (lookup_some_in tys r ts Hts) as Hr0. rewrite (tys_keys D R tys Htys) in Hr0.
    rewrite <- (lookup_tys D R tys Htys r Hr0). exact Hts. }
  assert (HDtys : forall r ts, cols D r = Some ts -> lookup tys r = Some ts).
  { intros r ts Hts. unfold cols in Hts. destruct (find_decl D r) as [dcl|] eqn:Hf; [| discriminate].
    rewrite (lookup_tys D R tys Htys r); [unfold cols; rewrite Hf; exact Hts |].
    unfold R. apply rsort_in. exact (find_decl_name D r dcl Hf). }
  assert (Hin0 : forall q x, nth_error R q = Some x -> ne q = false -> forall vs, ~ In (x, vs) (norm inputs)).
  { intros q x Hq Hne vs Hin. unfold ne in Hne. rewrite Hq in Hne.
    assert (Hv : In vs (rel_args x (norm inputs))) by (apply in_rel_args, Hin).
    destruct (rel_args x (norm inputs)); [destruct Hv | discriminate]. }
  assert (Hd0 : forall x vs, In (x, vs) d0 <-> In (x, vs) s \/ In (x, vs) (norm inputs)).
  { intros x vs. rewrite <- !in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
  (* what the carried values give the strata *)
  assert (HcaG : forall dfp, (forall i h, nth_error H i = Some h -> exists g, nth_error t (k + i) = Some g /\ trep dfp h g) ->
            cached G1b Cc dfp).
  { intros dfp Hcap h c Hc. apply (lookup_combine_seq H (gv0 + k) h NdH c) in Hc as [i [Hi ->]].
    destruct (Hcap i h Hi) as [g [Hg Hrep]]. exists g. split; [| exact Hrep].
    assert (Him : i < m) by (apply nth_error_Some_length' in Hi; exact Hi).
    replace (gv0 + k + i) with (gv0 + (k + i)) by lia. rewrite (Hview' (k + i)) by lia.
    rewrite (nth_of_error t (k + i) g GU Hg). reflexivity. }
  assert (HarG : forall dfp, (forall r ts f, cols D r = Some ts -> In f (slice dfp r) -> length (snd f) = length ts) ->
            arity_ok C0 dfp).
  { intros dfp Hadp r ts f Hts Hf. exact (Hadp r ts f (HtysD r ts Hts) Hf). }
  assert (HsyG : forall d0p, vb = true ->
            (forall q x, nth_error R q = Some x -> nth_error bs q = Some false -> same_on (fun y => y = x) d0p s) ->
            synced G1b F0 d0 d0p).
  { intros d0p Evb Hsyp x f Hf Hff. destruct (HF0 x f Hf) as [q [Hq [-> Hqn]]]. rewrite (HbvG q Hqn) in Hff. injection Hff as Hff.
    rewrite Evb in Hff. apply orb_false_iff in Hff as [Hc Hne].
    assert (Hcq : nth_error bs q = Some false) by (rewrite <- Hc; apply nth_error_nth'; lia).
    intros y vs ->. rewrite Hd0. rewrite <- (Hsyp q x Hq Hcq x vs eq_refl).
    pose proof (Hin0 q x Hq Hne vs). tauto. }
  assert (Hpre1 : vb = true -> exists dfp dp, cached G1b Cc dfp /\ arity_ok C0 dfp /\ StronglySorted flt dp /\
            run_strata fuel (strata p) dp = Some dfp /\ synced G1b F0 d0 dp /\ strata_sep (strata p) [] = true).
  { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
    exists dfp, d0p. split; [exact (HcaG dfp Hcap) |]. split; [exact (HarG dfp Hadp) |].
    split; [exact Sdp |]. split; [exact Hrp |]. split; [exact (HsyG d0p Evb Hsyp) | exact Hsep]. }
  destruct (Hsem1 G1b d0 vb ltac:(cbn [ms_g ms0 s0 gs_ng]; unfold G1b; rewrite length_app, LG1a, length_map, length_seq; lia)
              HT0 HA0 Sd0 Hfl0 Hvb0 Hpre1 G2 HG2) as [df [Hrun [Sdf [LG2 [Htf [Haf [Hfl1 Hsy1]]]]]]].
  cbn [ms_g ms0 ms_cache ms_valid ms_flags s0 gs_ctx] in *.
  destruct (run_defs_prefix ds2 G2 Gf HGf) as [G3 HG3].
  destruct (run_defs_prefix ds1 _ G2 HG2) as [G4 HG4].
  assert (HG1b2 : forall x v, nth_error G1b x = Some v -> nth_error G2 x = Some v).
  { intros x v Hx. rewrite HG4. apply nth_error_app_l, Hx. }
  assert (HGin2 : forall x v, nth_error Gin x = Some v -> nth_error G2 x = Some v).
  { intros x v Hx. apply HG1b2, Hpre0, nth_error_app_l, Hx. }
  assert (Lsins : length sins = k) by exact (all_some_length' _ _ _ Hsins).
  assert (Lhs : length hs = k) by (unfold hs; rewrite !length_combine, length_seq, Lsins; lia).
  assert (Hvb2 : nth_error G2 gvalid = Some (GB vb)) by exact (HG1b2 _ _ Hvb0).
  (* tick's next state *)
  set (s' := fst (apply_all df (next_rules p) [])).
  destruct (apply_all_spec df (next_rules p) []) as [Hall [_ [Hsrt _]]].
  assert (Ss' : StronglySorted flt s') by (apply Hsrt; constructor).
  assert (Hs'st : forall f, In f s' -> In (fst f) states).
  { intros f Hf. unfold s' in Hf. apply Hall in Hf as [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]].
    rewrite (apply_rule_head _ _ _ Hf). rewrite Est. apply states_in. exact (next_head_state p r Hwf Hr0). }
  assert (Hnext_iff : forall dd h vs, In (h, vs) (fst (apply_all dd (next_rules p) [])) <->
            exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out dd r)).
  { intros dd h vs. destruct (apply_all_spec dd (next_rules p) []) as [Hall' _]. rewrite Hall'. split.
    - intros [[] | Hf]. apply in_flat_map in Hf as [r [Hr0 Hf]]. exists r.
      pose proof (apply_rule_head _ _ _ Hf) as Hhd. cbn in Hhd.
      split; [unfold rules_of; apply filter_In; split; [exact Hr0 | rewrite Hhd; apply String.eqb_refl] |].
      apply rule_out_iff. exact Hf.
    - intros [r [Hr0 Hf]]. right. apply in_flat_map. exists r.
      unfold rules_of in Hr0. apply filter_In in Hr0 as [Hr0 _]. split; [exact Hr0 |]. apply rule_out_iff. exact Hf. }
  assert (Hs'iff : forall h vs, In (h, vs) s' <-> exists r, In r (rules_of (next_rules p) h) /\ In (h, vs) (rule_out df r))
    by (intros; apply Hnext_iff).
  (* each state relation's next table and deltas *)
  assert (Hnext : forall j h, nth_error states j = Some h -> exists e ts, nth_error tl j = Some e /\
            lookup tys h = Some ts /\ skip_entry (next_rules p) df Gf h ts (rel_args h s) e).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (all_some_nth (lookup ridx) states sins j h Hsins Hj) as [i [Hri Hsi]].
    apply (lookup_combine_seq R 0 h NdR i) in Hri as [i' [Hi' Ei]]. cbn in Ei. subst i'.
    assert (Hhs : nth_error hs j = Some (h, (gv0 + j, i))).
    { unfold hs. apply nth_error_combine'; [exact Hj |]. apply nth_error_combine'; [apply nth_error_seq'; exact Hjk | exact Hsi]. }
    destruct (Hcar j h Hj) as [cs [ts [Htc [Hts [Hcs Lcs]]]]].
    assert (HGc : nth_error G2 (gv0 + j) = Some (GA cs)).
    { apply HG1b2. rewrite (Hview' j) by lia. rewrite (nth_of_error t j (GA cs) GU Htc). reflexivity. }
    assert (Hts1 : tyof (gs_ctx (ms_g ms1)) h = Some ts) by (unfold tyof; rewrite Hty1; exact Hts).
    assert (Hst_h : grole_of D h = Some State).
    { apply nth_error_In in Hj. rewrite Est in Hj. apply states_in in Hj as [_ Hj]. exact Hj. }
    assert (Hdh : forall vs, In (h, vs) df <-> In vs (rel_args h s) \/ In vs (rel_args h (norm inputs))).
    { intros vs. rewrite (strata_keep_states fuel p d0 df h vs Hwf Hrun Hst_h).
      rewrite <- in_rel_args. unfold d0. rewrite rel_args_add. tauto. }
    destruct (Hsem2 G2 df vb LG2 Htf Haf Sdf Hfl1 Hvb2 Gf HGf j h (gv0 + j) i ts cs (rel_args h s) (rel_args h (norm inputs))
                Hhs Hts1 HGc Hcs (rel_args_sorted h s Ss) Lcs (HGin2 _ _ (Hrow h i Hi')) Hdh) as [e [He Hent]].
    { intros Evb. destruct (Hval Evb) as [d0p [dfp [Sdp [Hrp [Hadp [Hcap [Hsyp Hnxp]]]]]]].
      exists dfp. split.
      - exact (Hsy1 Evb dfp d0p (HcaG dfp Hcap) (HarG dfp Hadp) Sdp Hrp (HsyG d0p Evb Hsyp) Hsep).
      - intros vs. rewrite in_rel_args, Hnxp. apply Hnext_iff. }
    exists e, ts. auto. }
  (* the step's results *)
  rewrite geval_tup in Hr.
  set (sidx := combine states tl) in *.
  set (L6 := map (fun ir => match lookup sidx (fst ir) with
                            | Some (_, ga, gl) => gor (nonempty_in (snd ir))
                                                    (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                            | None => nonempty_in (snd ir)
                            end) ridx) in Hvf.
  set (L1 := map (fun tt => dec_table (fst tt) (snd tt)) outt) in Hr.
  set (L2 := map (fun x => XGlob (snd (fst x))) tl ++ nils (S m)) in Hr.
  set (L3 := map (fun x => XGlob (snd x)) tl ++ nils (S m)) in Hr.
  set (L4 := map (fun x => XGlob (fst (fst x))) tl ++ map XGlob hT ++ [XGlob (gs_ng s2)]) in Hr.
  destruct (gevals (Gf ++ [vf]) [] (L1 ++ L2 ++ L3 ++ L4)) as [res|] eqn:Hev; [| discriminate].
  cbv beta iota zeta in Hr.
  destruct (all_some (map unrows (firstn (length res - length t) res))) as [rows|] eqn:Hrows; [| discriminate].
  cbv beta iota zeta in Hr. injection Hr as Htabs' Ha Hdl Houts.
  set (no := length outs0) in *.
  assert (Lout : length outt = no) by exact (all_some_length' _ _ _ Hout).
  assert (Ltl' : length tl = k) by (rewrite Ltl; exact Lhs).
  assert (LhT : length hT = m) by exact (all_some_length' _ _ _ HhT).
  assert (Lnils : forall q, length (nils q) = q) by (intros q; unfold nils; rewrite length_map, length_seq; reflexivity).
  assert (EL1 : length L1 = no) by (unfold L1; rewrite length_map; exact Lout).
  assert (EL2 : length L2 = nc) by (unfold L2, nc; rewrite length_app, length_map, Lnils, Ltl'; lia).
  assert (EL3 : length L3 = nc) by (unfold L3, nc; rewrite length_app, length_map, Lnils, Ltl'; lia).
  assert (EL4 : length L4 = nc) by (unfold L4, nc; rewrite !length_app, !length_map, Ltl', LhT; cbn; lia).
  assert (Lres : length res = no + nc + nc + nc).
  { rewrite (gevals_length _ _ _ _ Hev). rewrite !length_app, EL1, EL2, EL3, EL4. lia. }
  assert (Lnr : length res - length t = no + nc + nc) by (rewrite Lres, Lt; lia).
  rewrite Lnr in Hrows, Htabs'.
  assert (Hcomp : forall x e, nth_error (L1 ++ L2 ++ L3 ++ L4) x = Some e ->
            exists v, nth_error res x = Some v /\ geval (Gf ++ [vf]) [] e = Some v).
  { intros x e Hx. destruct (gevals_nth (Gf ++ [vf]) [] _ res x e Hev Hx) as [v [Hv Gv]]. eauto. }
  assert (Hrowx : forall x v vr, x < no + nc + nc -> nth_error res x = Some v -> v = raw_rows vr -> nth_error rows x = Some vr).
  { intros x v vr Hx Hv ->. assert (Hf : nth_error (firstn (no + nc + nc) res) x = Some (raw_rows vr)).
    { rewrite nth_error_firstn. rewrite (proj2 (PeanoNat.Nat.ltb_lt x (no + nc + nc)) Hx). exact Hv. }
    destruct (all_some_nth unrows _ rows x _ Hrows Hf) as [y [Hy Ny]]. rewrite unrows_raw in Hy. injection Hy as <-. exact Ny. }
  assert (Htab : forall x v, nth_error res (no + nc + nc + x) = Some v -> nth_error t' x = Some v).
  { intros x v Hx. rewrite <- Htabs', nth_error_skipn. exact Hx. }
  assert (Hat : forall z e, nth_error L4 z = Some e -> exists v, nth_error t' z = Some v /\ geval (Gf ++ [vf]) [] e = Some v).
  { intros z e Hz. destruct (Hcomp (no + nc + nc + z) e) as [v [Hv Gv]].
    { rewrite nth_error_app2 by lia. replace (no + nc + nc + z - length L1) with (nc + nc + z) by lia.
      rewrite nth_error_app2 by lia. replace (nc + nc + z - length L2) with (nc + z) by lia.
      rewrite nth_error_app2 by lia. replace (nc + z - length L3) with z by lia. exact Hz. }
    exists v. split; [exact (Htab z v Hv) | exact Gv]. }
  (* the outputs *)
  assert (Fo : Forall2 (fun r vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (r, vs) df)
                 outs0 (firstn no rows)).
  { apply Forall2_nth_iff; [rewrite length_firstn, (all_some_length' _ _ _ Hrows), length_firstn; lia |].
    intros i r vss Hri Hv. rewrite nth_error_firstn in Hv.
    destruct (Nat.ltb i no) eqn:Li; [| discriminate]. apply PeanoNat.Nat.ltb_lt in Li.
    destruct (all_some_nth _ outs0 outt i r Hout Hri) as [[T ts] [ETt Nt]].
    destruct (tabof (gs_ctx s2) r) as [T'|] eqn:ET; [| discriminate].
    destruct (lookup tys r) as [ts'|]; [| discriminate]. injection ETt as -> ->.
    rewrite Hctx2 in ET. destruct (Htf r T ET) as [gT [HgT [gs [-> Hgs]]]].
    assert (HgTf : nth_error (Gf ++ [vf]) T = Some (GA gs)) by (apply nth_error_app_l; rewrite HG3; apply nth_error_app_l, HgT).
    destruct (Hcomp i (dec_table T ts)) as [v [Hv' Gv]].
    { rewrite nth_error_app1 by lia. unfold L1. rewrite nth_error_map, Nt. reflexivity. }
    destruct (dec_table_ok (Gf ++ [vf]) T ts gs v HgTf Gv) as [vss' [-> Hvss]].
    rewrite (Hrowx i _ vss' ltac:(lia) Hv' eq_refl) in Hv. injection Hv as <-. rewrite Hgs in Hvss. injection Hvss as <-.
    split; [apply slice_sorted, Sdf |]. intros vs. apply in_slice. }
  (* the deltas, and the next tables *)
  assert (Hdelta : forall j h, nth_error states j = Some h -> exists gN ga gl ts ol ovs, nth_error tl j = Some (gN, ga, gl) /\
            cols D h = Some ts /\ nth_error Gf gN = Some (GA ol) /\ all_some (map row_args ol) = Some ovs /\
            ovs = rel_args h s' /\ Forall (fun vs => length vs = length ts) ovs /\
            (exists va, nth_error Gf ga = Some (raw_rows va) /\ nth_error rows (no + j) = Some va /\ StronglySorted rlt va /\
               forall vs, In vs va <-> In (h, vs) s' /\ ~ In (h, vs) s) /\
            (exists vd, nth_error Gf gl = Some (raw_rows vd) /\ nth_error rows (no + nc + j) = Some vd /\ StronglySorted rlt vd /\
               forall vs, In vs vd <-> In (h, vs) s /\ ~ In (h, vs) s')).
  { intros j h Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
    destruct (Hnext j h Hj) as [[[gN ga] gl] [ts [He [Hts Hent]]]].
    destruct Hent as [ol [ovs [HN [Hod [So [Lo [Io [[va [Hva [Sva Iva]]] [vd [Hvd [Svd Ivd]]]]]]]]]]].
    assert (Iovs : forall vs, In vs ovs <-> In (h, vs) s') by (intros vs; rewrite Io, Hs'iff; reflexivity).
    exists gN, ga, gl, ts, ol, ovs. split; [exact He |]. split; [exact (HtysD h ts Hts) |].
    split; [exact HN |]. split; [exact Hod |].
    split; [apply rlt_unique; [exact So | apply rel_args_sorted, Ss' |]; intros vs; rewrite in_rel_args; apply Iovs |].
    split; [exact Lo |]. split.
    - exists va. split; [exact Hva |].
      destruct (Hcomp (no + j) (XGlob ga)) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. unfold L2. rewrite nth_error_app1 by (rewrite length_map; lia).
        rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite (nth_error_app_l _ _ _ _ Hva) in Gv. injection Gv as <-.
      split; [exact (Hrowx (no + j) _ va ltac:(lia) Hv eq_refl) |]. split; [exact Sva |].
      intros vs. rewrite Iva, Iovs, in_rel_args. reflexivity.
    - exists vd. split; [exact Hvd |].
      destruct (Hcomp (no + nc + j) (XGlob gl)) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + nc + j - length L1) with (nc + j) by lia.
        rewrite nth_error_app2 by lia. replace (nc + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. unfold L3. rewrite nth_error_app1 by (rewrite length_map; lia).
        rewrite nth_error_map, He. reflexivity. }
      cbn [geval] in Gv. rewrite (nth_error_app_l _ _ _ _ Hvd) in Gv. injection Gv as <-.
      split; [exact (Hrowx (no + nc + j) _ vd ltac:(lia) Hv eq_refl) |]. split; [exact Svd |].
      intros vs. rewrite Ivd, Iovs, in_rel_args. reflexivity. }
  (* the cache tables add and remove nothing *)
  assert (Hpseudo : forall j, k <= j -> j < nc -> nth_error rows (no + j) = Some [] /\ nth_error rows (no + nc + j) = Some []).
  { intros j Hkj Hjn. split.
    - destruct (Hcomp (no + j) XNil) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + j - length L1) with j by lia.
        rewrite nth_error_app1 by lia. unfold L2. rewrite nth_error_app2 by (rewrite length_map; lia).
        rewrite length_map, Ltl'. unfold nils. rewrite nth_error_map, nth_error_seq' by (unfold nc in Hjn; lia). reflexivity. }
      cbn [geval] in Gv. injection Gv as <-. exact (Hrowx (no + j) _ [] ltac:(lia) Hv eq_refl).
    - destruct (Hcomp (no + nc + j) XNil) as [v [Hv Gv]].
      { rewrite nth_error_app2 by lia. replace (no + nc + j - length L1) with (nc + j) by lia.
        rewrite nth_error_app2 by lia. replace (nc + j - length L2) with j by lia.
        rewrite nth_error_app1 by lia. unfold L3. rewrite nth_error_app2 by (rewrite length_map; lia).
        rewrite length_map, Ltl'. unfold nils. rewrite nth_error_map, nth_error_seq' by (unfold nc in Hjn; lia). reflexivity. }
      cbn [geval] in Gv. injection Gv as <-. exact (Hrowx (no + nc + j) _ [] ltac:(lia) Hv eq_refl). }
  (* the facts *)
  assert (Lrows : length rows = no + nc + nc) by (rewrite (all_some_length' _ _ _ Hrows), length_firstn; lia).
  assert (HKs : forall j x, nth_error K j = Some x -> j < k -> nth_error states j = Some x).
  { intros j x Hj Hjk. unfold K in Hj. rewrite nth_error_app1 in Hj by lia. exact Hj. }
  assert (HKw : forall j x, nth_error K j = Some x -> k <= j -> ~ In x states).
  { intros j x Hj Hkj Hx. destruct (In_nth_error states x Hx) as [j' Hj'].
    assert (Hj'k : j' < k) by (apply nth_error_Some_length' in Hj'; exact Hj').
    assert (HKj' : nth_error K j' = Some x) by (unfold K; rewrite nth_error_app1 by lia; exact Hj').
    assert (Ejj : j = j').
    { apply (proj1 (NoDup_nth_error K) NdK j j'); [apply nth_error_Some_length' in Hj; exact Hj | congruence]. }
    lia. }
  assert (Fa : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s' /\ ~ In (h, vs) s)
                 K (firstn nc (skipn no rows))).
  { apply Forall2_nth_iff; [rewrite length_firstn, length_skipn, Lrows, LK; lia |].
    intros j h vss Hj Hv. rewrite nth_error_firstn in Hv. destruct (Nat.ltb j nc) eqn:Lj; [| discriminate].
    apply PeanoNat.Nat.ltb_lt in Lj. rewrite nth_error_skipn in Hv.
    destruct (PeanoNat.Nat.lt_ge_cases j k) as [Hjk | Hkj].
    - destruct (Hdelta j h (HKs j h Hj Hjk)) as [gN [ga [gl [ts [ol [ovs [_ [_ [_ [_ [_ [_ [[va [_ [Hva [Sva Iva]]]] _]]]]]]]]]]]]].
      rewrite Hva in Hv. injection Hv as <-. auto.
    - rewrite (proj1 (Hpseudo j Hkj Lj)) in Hv. injection Hv as <-. split; [constructor |].
      intros vs. split; [intros [] |]. intros [Hs' _]. exfalso. exact (HKw j h Hj Hkj (Hs'st _ Hs')). }
  assert (Fd : Forall2 (fun h vss => StronglySorted rlt vss /\ forall vs, In vs vss <-> In (h, vs) s /\ ~ In (h, vs) s')
                 K (skipn (no + nc) rows)).
  { apply Forall2_nth_iff; [rewrite length_skipn, Lrows, LK; lia |].
    intros j h vss Hj Hv. rewrite nth_error_skipn in Hv.
    assert (Lj : j < nc) by (rewrite <- LK; apply nth_error_Some_length' in Hj; exact Hj).
    destruct (PeanoNat.Nat.lt_ge_cases j k) as [Hjk | Hkj].
    - destruct (Hdelta j h (HKs j h Hj Hjk)) as [gN [ga [gl [ts [ol [ovs [_ [_ [_ [_ [_ [_ [_ [vd [_ [Hvd [Svd Ivd]]]]]]]]]]]]]]]]].
      rewrite Hvd in Hv. injection Hv as <-. auto.
    - rewrite (proj2 (Hpseudo j Hkj Lj)) in Hv. injection Hv as <-. split; [constructor |].
      intros vs. split; [intros [] |]. intros [Hs _]. exfalso. apply (HKw j h Hj Hkj). rewrite Est. exact (Hsr _ Hs). }
  destruct (facts_of_spec _ outs0 _ (filter_sorted_sub _ R SR) Fo) as [So' Io'].
  destruct (facts_of_spec _ K _ SK Fa) as [Sa' Ia'].
  destruct (facts_of_spec _ K _ SK Fd) as [Sd' Id'].
  assert (Hsr' : forall f, In f s -> In (fst f) states) by (intros f Hf; rewrite Est; exact (Hsr f Hf)).
  assert (HKst : forall x, In x states -> In x K) by (intros x Hx; unfold K; apply in_or_app; left; exact Hx).
  exists s'. split; [| split; [| split]].
  - assert (Eo : outputs D df = outs).
    { rewrite <- Houts, outputs_eq. apply fsorted_unique; [apply sorted_filter, Sdf | exact So' |].
      intros [x vs]. rewrite filter_In, Io'. cbn [fst snd]. unfold outs0. rewrite filter_In.
      rewrite has_role_out. unfold R. rewrite rsort_in. fold D.
      destruct (grole_of D x) as [[]|]; split; intros H0; intuition congruence. }
    rewrite tick_eq. fold d0. fold D. rewrite Hrun. cbv zeta. rewrite Eo. reflexivity.
  - (* what the next carried values stand for *)
    assert (Lt' : length t' = nc) by (rewrite <- Htabs', length_skipn, Lres; lia).
    split; [exact Lt' |]. split.
    { split; [rewrite length_firstn, Lt'; rewrite <- Est; fold k; unfold nc; lia |].
      split; [exact Ss' |]. split; [intros f Hf; rewrite <- Est; exact (Hs'st f Hf) |].
      intros j h Hj. rewrite <- Est in Hj. assert (Hjk : j < k) by (apply nth_error_Some_length' in Hj; exact Hj).
      destruct (Hdelta j h Hj) as [gN [ga [gl [ts [ol [ovs [He [Hts [HN [Hod [Eovs [Lo _]]]]]]]]]]]].
      exists ol, ts. split.
      - try change (length (states_of p)) with k. rewrite nth_error_firstn, (proj2 (PeanoNat.Nat.ltb_lt j k) Hjk).
        destruct (Hat j (XGlob gN)) as [v [Hv Gv]].
        { unfold L4. rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map, He. reflexivity. }
        cbn [geval] in Gv. rewrite (nth_error_app_l _ _ _ _ HN) in Gv. injection Gv as <-. exact Hv.
      - split; [exact Hts |]. rewrite <- Eovs. auto. }
    (* the flags it leaves *)
    assert (HGinf : forall x v, nth_error Gin x = Some v -> nth_error Gf x = Some v).
    { intros x v Hx. rewrite HG3. apply nth_error_app_l, HGin2, Hx. }
    assert (Hne_ev : forall q x, nth_error R q = Some x -> geval Gf [] (nonempty_in q) = Some (GB (ne q))).
    { intros q x Hq. unfold nonempty_in. rewrite geval_matchl. cbn [geval]. rewrite (HGinf q _ (Hrow x q Hq)).
      unfold ne. rewrite Hq. destruct (rel_args x (norm inputs)); reflexivity. }
    assert (Hmt : forall g rs0, nth_error Gf g = Some (raw_rows rs0) ->
              geval Gf [] (XMatchL (XGlob g) gfalse gtrue) = Some (GB (match rs0 with [] => false | _ => true end))).
    { intros g0 rs0 Hg0. rewrite geval_matchl. cbn [geval]. rewrite Hg0. destruct rs0; reflexivity. }
    assert (Hoflag : forall q x, nth_error R q = Some x -> exists b,
              geval Gf [] (match lookup sidx x with
                           | Some (_, ga, gl) => gor (nonempty_in q)
                                                   (gor (XMatchL (XGlob ga) gfalse gtrue) (XMatchL (XGlob gl) gfalse gtrue))
                           | None => nonempty_in q
                           end) = Some (GB b) /\ (b = false -> same_on (fun y => y = x) d0 s')).
    { intros q x Hq.
      destruct (in_dec string_dec x states) as [Hxs | Hxs].
      - destruct (In_nth_error states x Hxs) as [j Hj].
        destruct (Hdelta j x Hj) as [gN [ga [gl [ts [ol [ovs [He [_ [_ [_ [Eovs [_ [[va [Hva [_ [_ Iva]]]] [vd [Hvd [_ [_ Ivd]]]]]]]]]]]]]]]]].
        assert (Hlk : lookup sidx x = Some (gN, ga, gl)) by exact (lookup_combine_nth states tl j x _ NdS Hj He).
        rewrite Hlk, !geval_gor, (Hne_ev q x Hq), (Hmt ga va Hva), (Hmt gl vd Hvd).
        destruct (ne q) eqn:Ene; [exists true; split; [reflexivity | discriminate] |].
        destruct va as [|va0 va']; [| exists true; split; [reflexivity | discriminate]].
        destruct vd as [|vd0 vd']; [| exists true; split; [reflexivity | discriminate]].
        exists false. split; [reflexivity |]. intros _ y vs ->. rewrite Hd0.
        pose proof (Hin0 q x Hq Ene vs) as Hni.
        destruct (in_dec fact_eq_dec (x, vs) s) as [Hs | Hs]; destruct (in_dec fact_eq_dec (x, vs) s') as [Hs' | Hs'].
        + tauto.
        + exfalso. apply (proj2 (Ivd vs)). auto.
        + exfalso. apply (proj2 (Iva vs)). auto.
        + tauto.
      - assert (Hlk : lookup sidx x = None) by exact (lookup_combine_none states tl x Hxs).
        rewrite Hlk, (Hne_ev q x Hq). exists (ne q). split; [reflexivity |].
        intros Ene y vs ->. rewrite Hd0. pose proof (Hin0 q x Hq Ene vs) as Hni. split.
        + intros [Hs | Hs]; [exfalso; apply Hxs, (Hsr' _ Hs) | contradiction].
        + intros Hs'. exfalso. apply Hxs, (Hs'st _ Hs'). }
    destruct (gevals_bools Gf [] L6 (fun q b => forall x, nth_error R q = Some x -> b = false -> same_on (fun y => y = x) d0 s'))
      as [obs [Eobs [Lobs Pobs]]].
    { intros q e Hqe. unfold L6 in Hqe. rewrite nth_error_map in Hqe.
      destruct (@nth_error (string * nat) ridx q) as [[x q']|] eqn:Hrq; cbn [option_map] in Hqe; [| discriminate Hqe].
      injection Hqe as <-.
      unfold ridx in Hrq. apply nth_error_combine_inv in Hrq as [Hxq Hq'].
      assert (Hqn : q < n) by (apply nth_error_Some_length' in Hxq; exact Hxq).
      rewrite nth_error_seq' in Hq' by exact Hqn.
      assert (Eq' : q' = q) by (injection Hq' as Hq'; lia). subst q'. cbn [fst snd].
      destruct (Hoflag q x Hxq) as [b [Eb Pb]]. exists b. split; [exact Eb |].
      intros x' Hx'. pose proof (eq_trans (eq_sym Hx') Hxq) as Ex. injection Ex as ->. exact Pb. }
    destruct (Hat (k + m) (XGlob (gs_ng s2))) as [v [Hv Gv]].
    { unfold L4. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
      rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, LhT.
      replace (k + m - k - m) with 0 by lia. reflexivity. }
    rewrite (one_row_ok Gf (L6 ++ [gtrue]) (map GB obs ++ [GB true])) in Hvf
      by (rewrite GirProof.gevals_app, Eobs; reflexivity).
    injection Hvf as <-.
    assert (LGf : length Gf = gs_ng s2).
    { destruct (run_defs_nth ds2 G2 Gf HGf) as [vs2 [EGf [Lvs2 _]]]. rewrite EGf, length_app, Lvs2, LG2, Hng2.
      reflexivity. }
    cbn [geval] in Gv. rewrite <- LGf, nth_error_app2, PeanoNat.Nat.sub_diag in Gv by lia. cbn in Gv.
    injection Gv as <-.
    exists obs, true. split; [exact Hv |].
    split; [rewrite Lobs; unfold L6, ridx; rewrite length_map, length_combine, length_seq; apply PeanoNat.Nat.min_id |].
    intros _. exists d0, df. split; [exact Sd0 |]. split; [exact Hrun |].
    split.
    { intros r ts f Hts Hf. apply (Haf r ts f); [unfold tyof; rewrite Hty1; cbn [cc_ty C0]; exact (HDtys r ts Hts) | exact Hf]. }
    split.
    { intros i h Hi. destruct (all_some_nth _ H hT i h HhT Hi) as [T [ET NT]].
      rewrite Hctx2 in ET. destruct (Htf h T ET) as [g [Hg Hrep]].
      assert (Hi' : i < m) by (apply nth_error_Some_length' in Hi; exact Hi).
      destruct (Hat (k + i) (XGlob T)) as [v' [Hv' Gv']].
      { unfold L4. rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Ltl'.
        replace (k + i - k) with i by lia. rewrite nth_error_app1 by (rewrite length_map; lia).
        rewrite nth_error_map, NT. reflexivity. }
      cbn [geval] in Gv'. rewrite HG3, (nth_error_app_l _ _ _ _ (nth_error_app_l _ _ _ _ Hg)) in Gv'. injection Gv' as <-.
      exists g. split; [exact Hv' | exact Hrep]. }
    split.
    { intros q x Hq Hff. exact (Pobs q false Hff x Hq eq_refl). }
    intros f. reflexivity.
  - rewrite <- Ha. apply fsorted_unique; [exact Sa' | apply fresh_sorted, Ss' |].
    intros f. rewrite (fresh_iff s' s f Ss' Ss). etransitivity; [exact (Ia' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (HKst _ (Hs'st _ H1)) | auto].
  - rewrite <- Hdl. apply fsorted_unique; [exact Sd' | apply fresh_sorted, Ss |].
    intros f. rewrite (fresh_iff s s' f Ss Ss'). etransitivity; [exact (Id' f) |]. destruct f as [x vs]. cbn [fst snd]. split.
    + intros [_ H0]. exact H0.
    + intros [H1 H2]. split; [exact (HKst _ (Hsr' _ H1)) | auto].
Qed.

Print Assumptions genw_load_spec.
Print Assumptions genw_tick_spec.
