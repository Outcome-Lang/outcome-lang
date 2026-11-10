(** * The web platform, inside the verified core.

    The runtime hands the core one raw event per tick: an HTTP request (its
    method, target, content type and body), a WebSocket message, a connection
    opening or closing, or the boot of the server. [inputs_of] turns it into
    the program's input facts: [request], [segment] (the path split on "/"),
    [form] (query string and url-encoded body), [ws_msg], [ws_arg] (the message
    split on spaces), and so on.

    So nothing about these facts has to be assumed. Their properties
    ([platform_props]) are theorems here ([inputs_inv]), and [reach_ev_props]
    states the result for whole runs with no assumption about the inputs at
    all: any sequence of events, from any client.

    Two string functions run as native OCaml code: splitting on a character
    ([str_split], as [String.split_on_char]) and percent-decoding ([url_dec]).
    Both are defined here over character lists, and
    [runtime/test/platform_agrees.ml] checks the native versions against these
    definitions. *)

From Stdlib Require Import ZArith String Ascii List Bool Lia Arith.
From OC Require Import Types Expr Rules Safety Semantics Props Protocol Json Outcomes.
Import ListNotations.
Open Scope string_scope.

(** ** String functions *)

Fixpoint split_chars (c : ascii) (l : list ascii) : list (list ascii) :=
  match l with
  | [] => [[]]
  | x :: r =>
      let rest := split_chars c r in
      if ceq x c then [] :: rest
      else match rest with w :: ws => (x :: w) :: ws | [] => [[x]] end
  end.

(** The fields of [s] between occurrences of [c], empty ones included. *)
Definition split_ref (c : ascii) (s : string) : list string :=
  map string_of_list_ascii (split_chars c (list_ascii_of_string s)).

Definition str_split (c : ascii) (s : string) : list string := split_ref c s.

(** [s] up to the first [c], and the rest after it. *)
Definition str_cut (c : ascii) (s : string) : string * string :=
  match str_split c s with
  | [] => (s, "")
  | p :: rest => (p, String.concat (String c EmptyString) rest)
  end.

Definition hexv (c : ascii) : option nat :=
  let n := nat_of_ascii c in
  if Nat.leb 48 n && Nat.leb n 57 then Some (n - 48)
  else if Nat.leb 97 n && Nat.leb n 102 then Some (n - 87)
  else if Nat.leb 65 n && Nat.leb n 70 then Some (n - 55)
  else None.

(** Percent-decoding: [%XX] (two hex digits) is that byte; with [plus], [+]
    is a space (form fields). Anything else stays as it is. *)
Fixpoint dec_chars (plus : bool) (l : list ascii) : list ascii :=
  match l with
  | [] => []
  | c :: r =>
      if plus && ceq c "+"%char then " "%char :: dec_chars plus r
      else if ceq c "%"%char then
        match r with
        | a :: b :: r2 =>
            match hexv a, hexv b with
            | Some x, Some y => ascii_of_nat (16 * x + y) :: dec_chars plus r2
            | _, _ => "%"%char :: dec_chars plus r
            end
        | _ => "%"%char :: dec_chars plus r
        end
      else c :: dec_chars plus r
  end.

Definition url_dec_ref (plus : bool) (s : string) : string :=
  string_of_list_ascii (dec_chars plus (list_ascii_of_string s)).

Definition url_dec (plus : bool) (s : string) : string := url_dec_ref plus s.

(** ** Events and the facts they give *)

(** An HTTP request's headers come as the runtime read them, name and value;
    the facts give each name in lower case (names are case-insensitive). *)
Inductive event : Type :=
| EvHttp (rid tm : Z) (meth target ctype body : string) (hdrs : list (string * string)) (rnd : string)
| EvBoot (rid tm : Z)
| EvClock (rid tm : Z)
| EvWsOpen (rid tm conn : Z)
| EvWsMsg (rid tm conn : Z) (text : string)
| EvWsClose (rid tm conn : Z)
| EvExtern (rid tm : Z) (text : string).

Fixpoint numbered {A} (n : nat) (l : list A) : list (nat * A) :=
  match l with
  | [] => []
  | x :: r => (n, x) :: numbered (S n) r
  end.

Definition nonempty (l : list string) : list string :=
  filter (fun w => negb (String.eqb w "")) l.

Definition form_pairs (s : string) : list (string * string) :=
  flat_map (fun kv =>
    if String.eqb kv "" then []
    else let (k, v) := str_cut "="%char kv in [(url_dec true k, url_dec true v)])
  (str_split "&"%char s).

(** A field given more than once: the first value counts, so a request has
    at most one value per field. *)
Fixpoint first_keys (seen : list string) (kvs : list (string * string)) : list (string * string) :=
  match kvs with
  | [] => []
  | (k, v) :: r => if existsb (String.eqb k) seen then first_keys seen r else (k, v) :: first_keys (k :: seen) r
  end.

(** Headers by lower-case name; a header given twice: the first value counts. *)
Definition lower_key (kv : string * string) : string * string := (lower (fst kv), snd kv).

Fixpoint ltrim_chars (l : list ascii) : list ascii :=
  match l with
  | c :: r => if Ascii.eqb c " "%char then ltrim_chars r else l
  | [] => []
  end.

Definition ltrim (s : string) : string := string_of_list_ascii (ltrim_chars (list_ascii_of_string s)).

(** The cookies of a request: every [Cookie] header is [name=value] pairs
    separated by [;] (and spaces). A cookie with no name is no cookie; one
    given twice: the first value counts. *)
Definition cookie_piece (p : string) : list (string * string) :=
  let p' := ltrim p in
  let (k, v) := str_cut "="%char p' in
  if String.eqb k "" then [] else [(k, v)].

Definition cookie_pairs (hs : list (string * string)) : list (string * string) :=
  flat_map (fun kv => if String.eqb (lower (fst kv)) "cookie" then flat_map cookie_piece (str_split ";"%char (snd kv)) else [])
    hs.

(** A request's headers, its cookies, and [random(rid, hex)]: bits the
    runtime drew for it (a session token, say), part of the event so that a
    replay sees the same ones. *)
Definition hdr_facts (rid : Z) (hs : list (string * string)) (rnd : string) : db :=
  app (map (fun kv => ("header", [VInt rid; VStr (fst kv); VStr (snd kv)])) (first_keys [] (map lower_key hs)))
      (app (map (fun kv => ("cookie", [VInt rid; VStr (fst kv); VStr (snd kv)])) (first_keys [] (cookie_pairs hs)))
           [("random", [VInt rid; VStr rnd])]).

Lemma hdr_facts_name : forall rid hs rnd f, In f (hdr_facts rid hs rnd) ->
  fst f = "header" \/ fst f = "cookie" \/ fst f = "random".
Proof.
  unfold hdr_facts. intros rid hs rnd f H. apply in_app_or in H as [H | H];
    [| apply in_app_or in H as [H | [<- | []]]; [| simpl; auto]];
    apply in_map_iff in H as [x [<- _]]; simpl; auto.
Qed.

Definition max_words : nat := 64.

Lemma max_words_eq : max_words = 64.
Proof. reflexivity. Qed.
#[global] Opaque max_words.

(** The relations the platform defines itself; a client message never takes
    one of their names. *)
Definition platform_names : list string :=
  ["request"; "segment"; "form"; "response"; "redirect"; "tick"; "boot"; "clock"; "ws_open"; "ws_msg"; "ws_arg";
   "ws_close"; "ws_send"; "header"; "cookie"; "response_header"; "random"; "time"].

(** A text message the program declares ([from client name(...)]), decoded by
    [Protocol.decode], as the fact [name(rid, conn, fields...)]. Text that is
    not such a message gives no fact. *)
Definition message_facts (S : list (string * list ty)) (rid c : Z) (text : string) : db :=
  match decode S text with
  | Some (name, vs) => if mem name platform_names then [] else [(name, VInt rid :: VInt c :: vs)]
  | None => []
  end.

(** What the platform knows of a program: the messages its clients may send
    ([msgs]), the messages its ports (external handlers it runs) may send
    ([exts], each as the fact [name(rid, fields...)]), and what each port
    message must meet to be let in ([contract]: properties of those
    relations, about their own columns), and the replies to outbound
    requests whose bodies are JSON of a declared shape ([jsons]: the reply's
    relation, the relation of its data, and the data's fields, each the path
    in the body it is read from and its shape, [Json.jpath], [Json.jshape]). *)
Record schema := {
  msgs : list (string * list ty);
  exts : list (string * list ty);
  contract : props;
  jsons : list (string * (string * list (jpath * jshape)))
}.

(** A reply [name(rid, fields..., status, body)] whose status is 2xx and
    whose body is a JSON object with the declared fields ([Json.json_get_at])
    also gives [data(rid, fields..., values...)]: one fact, of a relation
    that is neither the reply's nor the platform's. *)
Fixpoint last2 (vs : list value) : option (list value * value * value) :=
  match vs with
  | [a; b] => Some ([], a, b)
  | v :: r => match last2 r with Some (pre, a, b) => Some (v :: pre, a, b) | None => None end
  | [] => None
  end.

Definition json_facts (J : list (string * (string * list (jpath * jshape)))) (name : string) (rid : Z) (vs : list value) : db :=
  match lookup J name, last2 vs with
  | Some (data, fs), Some (pre, VInt st, VStr body) =>
      if mem data platform_names || String.eqb data name || negb ((200 <=? st)%Z && (st <? 300)%Z) then []
      else match json_get_at fs body with Some ws => [(data, VInt rid :: pre ++ ws)] | None => [] end
  | _, _ => []
  end.

(** A port's message, decoded like a client's, as [name(rid, fields...)];
    a reply with JSON data, also the data ([json_facts]). *)
Definition ext_facts (X : list (string * list ty)) (J : list (string * (string * list (jpath * jshape)))) (rid : Z) (text : string) : db :=
  match decode X text with
  | Some (name, vs) => if mem name platform_names then [] else (name, VInt rid :: vs) :: json_facts J name rid vs
  | None => []
  end.

Definition expand_event (S : schema) (ev : event) : db :=
  match ev with
  | EvHttp rid _ meth target ctype body hs rnd =>
      let (rawpath, query) := str_cut "?"%char target in
      let path := url_dec false rawpath in
      let body_form :=
        if String.prefix "application/x-www-form-urlencoded" ctype then form_pairs body else []
      in
      ("request", [VInt rid; VStr meth; VStr path])
      :: map (fun ns => ("segment", [VInt rid; VInt (Z.of_nat (fst ns)); VStr (snd ns)]))
             (numbered 0 (nonempty (str_split "/"%char path)))
      ++ map (fun kv => ("form", [VInt rid; VStr (fst kv); VStr (snd kv)]))
             (first_keys [] (form_pairs query ++ body_form))
      ++ hdr_facts rid hs rnd
  | EvBoot rid _ => [("boot", [VInt rid])]
  | EvClock rid _ => [("clock", [VInt rid])]
  | EvWsOpen rid _ c => [("ws_open", [VInt rid; VInt c])]
  | EvWsMsg rid _ c text =>
      ("ws_msg", [VInt rid; VInt c; VStr text])
      :: map (fun ns => ("ws_arg", [VInt rid; VInt (Z.of_nat (fst ns)); VStr (snd ns)]))
             (numbered 0 (firstn max_words (nonempty (str_split " "%char text))))
      ++ message_facts (msgs S) rid c text
  | EvWsClose rid _ c => [("ws_close", [VInt rid; VInt c])]
  | EvExtern rid _ text => ext_facts (exts S) (jsons S) rid text
  end.

(** A string a program receives is UTF-8 text ([Expr.utf8_valid]): a fact
    with bytes that are not is no fact at all, so [char_count] counts its
    characters. *)
Definition text_ok (v : value) : bool := match v with VStr s => utf8_valid s | _ => true end.

(** The facts a program receives: those of the input relations it declares,
    with their declared types, and their text UTF-8. *)
Definition input_ok (D : list reldecl) (f : fact) : bool :=
  match find_decl D (fst f) with
  | Some d => role_eqb (rrole d) Input && check_values (snd f) (rcols d) && forallb text_ok (snd f)
  | None => false
  end.

(** Every event is one tick, named by its id: [tick(rid)], one fact per
    tick whatever the event, so rules of different events can share it. *)
Definition ev_rid (ev : event) : Z :=
  match ev with
  | EvHttp rid _ _ _ _ _ _ _ | EvBoot rid _ | EvClock rid _ | EvWsOpen rid _ _ | EvWsMsg rid _ _ _ | EvWsClose rid _ _
  | EvExtern rid _ _ => rid
  end.

(** ... and happens at a time: [time(rid, ms)], the platform's clock in
    milliseconds when the event arrived. [rid] only names the tick (it is
    unique and increasing); [time] is the clock, which several ticks can
    share. *)
Definition ev_time (ev : event) : Z :=
  match ev with
  | EvHttp _ tm _ _ _ _ _ _ | EvBoot _ tm | EvClock _ tm | EvWsOpen _ tm _ | EvWsMsg _ tm _ _ | EvWsClose _ tm _
  | EvExtern _ tm _ => tm
  end.

(** A fact meets the contract of its relation: each property of it there,
    each about the fact's own columns, holds (checked by [pf_check]). *)
Definition contract_ok (C : props) (f : fact) : bool :=
  forallb (fun pr => pf_pure (pbody pr) && pf_check [] (combine (pvars pr) (snd f)) (pbody pr)) (props_of C (fst f)).

(** An explicit input contract accepts or refuses the entire batch, before
    evaluation. Unlike a port's filter, it never removes just the bad rows. *)
Definition input_contracts_ok (C : props) (K : list (rel * list nat)) (d : db) : bool :=
  forallb (contract_ok C) d && forallb (fun k => key_check d (fst k) (snd k)) K.

(** The input facts of an event: well typed, of a declared input relation,
    and meeting their contract (a port message that does not is dropped). *)
Definition inputs_of (D : list reldecl) (S : schema) (ev : event) : db :=
  filter (fun f => input_ok D f && contract_ok (contract S) f)
    (("tick", [VInt (ev_rid ev)]) :: ("time", [VInt (ev_rid ev); VInt (ev_time ev)]) :: expand_event S ev).

(** ** What the platform guarantees *)

Definition c_int (z : Z) : expr := EConst (VInt z) TInt.

Definition nonblank (x : string) : expr := EUn ONot (EBin OEq (EVar x) (EConst (VStr "") TStr)).

(** [ws_arg(rid, pos, arg) => pos >= 0 && pos < 64 && arg != ""] and
    [segment(rid, pos, seg) => pos >= 0 && seg != ""]. *)
Definition platform_props : props :=
  [ ("ws_arg", mkProp ["rid"; "pos"; "arg"]
       (PfGuard (EBin OAnd (EBin OAnd (EBin OLe (c_int 0) (EVar "pos"))
                                       (EBin OLt (EVar "pos") (c_int 64)))
                           (nonblank "arg"))));
    ("segment", mkProp ["rid"; "pos"; "seg"]
       (PfGuard (EBin OAnd (EBin OLe (c_int 0) (EVar "pos")) (nonblank "seg")))) ].

(** The ones that apply to a program (its relations, with the platform's
    types). *)
Definition platform_props_for (D : list reldecl) : props := filter (prop_wf D) platform_props.

Lemma numbered_in : forall {A} (l : list A) k n x,
  In (n, x) (numbered k l) -> k <= n < k + length l /\ In x l.
Proof.
  intros A l. induction l as [|y l IH]; intros k n x H; simpl in H; [contradiction |].
  destruct H as [H | H].
  - inversion H; subst. simpl. split; [lia | auto].
  - destruct (IH (S k) n x H) as [Hn Hx]. simpl. split; [lia | auto].
Qed.

Lemma nonempty_in : forall l w, In w (nonempty l) -> w <> "".
Proof.
  unfold nonempty. intros l w H. apply filter_In in H as [_ H].
  apply negb_true_iff, String.eqb_neq in H. exact H.
Qed.

Lemma in_firstn : forall {A} n (l : list A) x, In x (firstn n l) -> In x l.
Proof.
  intros A n. induction n as [|n IH]; intros l x H; [contradiction |].
  destruct l as [|y l]; simpl in H; [contradiction |]. destruct H as [<- | H]; [left | right]; eauto.
Qed.

Lemma message_facts_name : forall S rid c text f, In f (message_facts S rid c text) ->
  mem (fst f) platform_names = false.
Proof.
  unfold message_facts. intros S rid c text f H.
  destruct (decode S text) as [[name vs]|]; [| contradiction].
  destruct (mem name platform_names) eqn:E; [contradiction |].
  destruct H as [<- | []]. exact E.
Qed.

Lemma json_facts_shape : forall J name rid vs f, In f (json_facts J name rid vs) ->
  mem (fst f) platform_names = false /\ fst f <> name /\ json_facts J name rid vs = [f].
Proof.
  unfold json_facts. intros J name rid vs f H.
  destruct (lookup J name) as [[data fs]|]; [| contradiction].
  destruct (last2 vs) as [[[pre a] b]|]; [| contradiction].
  destruct a; try contradiction. destruct b; try contradiction.
  destruct (mem data platform_names) eqn:Em; [contradiction |].
  destruct (String.eqb data name) eqn:Ee; [contradiction |].
  destruct (negb _); [contradiction |].
  destruct (json_get_at fs s) as [ws|]; [| contradiction].
  destruct H as [<- | []]. simpl. split; [exact Em | split; [| reflexivity]].
  intros E. subst. rewrite String.eqb_refl in Ee. discriminate.
Qed.

Lemma ext_facts_name : forall X J rid text f, In f (ext_facts X J rid text) -> mem (fst f) platform_names = false.
Proof.
  unfold ext_facts. intros X J rid text f H.
  destruct (decode X text) as [[name vs]|]; [| contradiction].
  destruct (mem name platform_names) eqn:E; [contradiction |].
  destruct H as [<- | H]; [exact E |]. exact (proj1 (json_facts_shape _ _ _ _ _ H)).
Qed.

(** At most one fact of each relation: the reply, and its data. *)
Lemma ext_facts_one : forall X J rid text f g, In f (ext_facts X J rid text) -> In g (ext_facts X J rid text) ->
  fst f = fst g -> f = g.
Proof.
  unfold ext_facts. intros X J rid text f g Hf Hg Hn.
  destruct (decode X text) as [[n vs]|]; [| contradiction].
  destruct (mem n platform_names); [contradiction |].
  destruct Hf as [<- | Hf]; destruct Hg as [<- | Hg]; [reflexivity | | |].
  - destruct (json_facts_shape _ _ _ _ _ Hg) as [_ [Hne _]]. simpl in Hn. exfalso. apply Hne. symmetry. exact Hn.
  - destruct (json_facts_shape _ _ _ _ _ Hf) as [_ [Hne _]]. simpl in Hn. exfalso. apply Hne. exact Hn.
  - destruct (json_facts_shape _ _ _ _ _ Hf) as [_ [_ E]]. rewrite E in Hg.
    destruct Hg as [<- | []]. reflexivity.
Qed.

(** A fact that meets its contract satisfies the contract's properties. *)
Lemma contract_ok_holds : forall C f P, contract_ok C f = true -> inv_fact C P f.
Proof.
  unfold contract_ok, inv_fact. intros C f P H pr Hin. rewrite forallb_forall in H.
  apply (proj2 (props_of_In C (fst f) pr)) in Hin. specialize (H pr Hin).
  apply andb_true_iff in H as [Hp Hc]. unfold prop_holds.
  eapply pf_pure_indep; [exact Hp |]. apply (pf_check_sound [] _ _ Hc).
Qed.

Theorem input_contracts_ok_sound : forall C K d P,
  input_contracts_ok C K d = true ->
  (forall f, In f d -> inv_fact C P f) /\
  (forall k, In k K -> key_check d (fst k) (snd k) = true).
Proof.
  intros C K d P H. unfold input_contracts_ok in H.
  apply andb_true_iff in H as [HC HK].
  rewrite forallb_forall in HC, HK. split.
  - intros f Hf. apply contract_ok_holds, HC, Hf.
  - exact HK.
Qed.

Lemma ws_arg_facts : forall S ev f, In f (expand_event S ev) -> fst f = "ws_arg" ->
  exists rid n w, snd f = [VInt rid; VInt (Z.of_nat n); VStr w] /\ n < 64 /\ w <> "".
Proof.
  intros S ev f H Hr. destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H.
  - destruct (str_cut "?"%char t) as [rp q]. destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply hdr_facts_name in H. rewrite Hr in H. destruct H as [H | [H | H]]; discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H];
      [| apply message_facts_name in H; rewrite Hr in H; discriminate].
    apply in_map_iff in H as [[n w] [<- Hin]].
    destruct (numbered_in _ _ _ _ Hin) as [Hn Hw].
    rewrite length_firstn, max_words_eq in Hn.
    exists rid, n, w. repeat split; [lia |]. eapply nonempty_in, in_firstn, Hw.
  - destruct H as [<- | []]. discriminate.
  - apply ext_facts_name in H. rewrite Hr in H. discriminate.
Qed.

Lemma segment_facts : forall S ev f, In f (expand_event S ev) -> fst f = "segment" ->
  exists rid n w, snd f = [VInt rid; VInt (Z.of_nat n); VStr w] /\ w <> "".
Proof.
  intros S ev f H Hr. destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H.
  - destruct (str_cut "?"%char t) as [rp q]. destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H].
    + apply in_map_iff in H as [x [<- Hin]].
      destruct x as [n w]. destruct (numbered_in _ _ _ _ Hin) as [_ Hw].
      exists rid, n, w. split; [reflexivity | eapply nonempty_in, Hw].
    + exfalso. apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
      apply hdr_facts_name in H. rewrite Hr in H. destruct H as [H | [H | H]]; discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | []]. discriminate.
  - destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H];
      [apply in_map_iff in H as [x [<- _]]; discriminate
      | apply message_facts_name in H; rewrite Hr in H; discriminate].
  - destruct H as [<- | []]. discriminate.
  - apply ext_facts_name in H. rewrite Hr in H. discriminate.
Qed.

Lemma value_eqb_str_neq : forall w, w <> "" -> value_eqb (VStr w) (VStr "") = false.
Proof.
  intros w H. unfold value_eqb. destruct (value_eq_dec (VStr w) (VStr "")); [| reflexivity].
  inversion e. contradiction.
Qed.

Lemma expand_event_no_tick : forall S ev f, In f (expand_event S ev) -> fst f <> "tick".
Proof.
  intros S ev f H. destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H.
  - destruct (str_cut "?"%char t). destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply hdr_facts_name in H. intros E. rewrite E in H. destruct H as [H | [H | H]]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply message_facts_name in H. intros E. rewrite E in H. discriminate.
  - destruct H as [<- | []]; discriminate.
  - apply ext_facts_name in H. intros E. rewrite E in H. discriminate.
Qed.

Lemma expand_event_no_time : forall S ev f, In f (expand_event S ev) -> fst f <> "time".
Proof.
  intros S ev f H. destruct ev as [rid tm m t ct b hs rnd | rid tm | rid tm | rid tm c | rid tm c t | rid tm c | rid tm t]; simpl in H.
  - destruct (str_cut "?"%char t). destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply hdr_facts_name in H. intros E. rewrite E in H. destruct H as [H | [H | H]]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | []]; discriminate.
  - destruct H as [<- | H]; [discriminate |].
    apply in_app_or in H as [H | H]; [apply in_map_iff in H as [x [<- _]]; discriminate |].
    apply message_facts_name in H. intros E. rewrite E in H. discriminate.
  - destruct H as [<- | []]; discriminate.
  - apply ext_facts_name in H. intros E. rewrite E in H. discriminate.
Qed.

(** Every fact the platform produces satisfies its properties. *)
Theorem platform_inv : forall P S ev f, In f (expand_event S ev) -> inv_fact platform_props P f.
Proof.
  intros P S ev f H pr Hpr. simpl in Hpr.
  destruct Hpr as [Hpr | [Hpr | []]]; injection Hpr as Hr Hp; subst pr; unfold prop_holds; simpl.
  - destruct (ws_arg_facts S ev f H (eq_sym Hr)) as [rid [n [w [-> [Hn Hw]]]]]. simpl.
    rewrite value_eqb_str_neq by exact Hw.
    replace (0 <=? Z.of_nat n)%Z with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.of_nat n <? 64)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  - destruct (segment_facts S ev f H (eq_sym Hr)) as [rid [n [w [-> Hw]]]]. simpl.
    rewrite value_eqb_str_neq by exact Hw.
    replace (0 <=? Z.of_nat n)%Z with true by (symmetry; apply Z.leb_le; lia).
    reflexivity.
Qed.

(** ** Runs with no assumptions *)

(** The program states no properties of input relations itself: all it knows
    about its inputs is what the platform proves. *)
Definition no_input_props (D : list reldecl) (U : props) : bool :=
  forallb (fun rp =>
    match find_decl D (fst rp) with
    | Some d => negb (role_eqb (rrole d) Input)
    | None => true
    end) U.

Lemma inputs_db_ok : forall D S ev, db_ok D (inputs_of D S ev).
Proof.
  unfold inputs_of, input_ok. intros D S ev f Hf. apply filter_In in Hf as [_ Hf].
  apply andb_true_iff in Hf as [Hf _].
  destruct (find_decl D (fst f)) as [d|] eqn:Hd; try discriminate.
  apply andb_true_iff in Hf as [Hf _]. apply andb_true_iff in Hf as [_ Hf]. exists (rcols d). unfold cols. rewrite Hd. auto.
Qed.

Lemma inputs_inv : forall D S U ev f, no_input_props D U = true ->
  In f (inputs_of D S ev) -> inv_fact (platform_props_for D ++ contract S ++ U)%list (in_db (inputs_of D S ev)) f.
Proof.
  intros D S U ev f HU Hf pr Hpr. unfold inputs_of in Hf. apply filter_In in Hf as [Hf Hok].
  apply andb_true_iff in Hok as [Hok Hc].
  apply in_app_or in Hpr as [Hpr | Hpr];
    [| apply in_app_or in Hpr as [Hpr | Hpr]; [exact (contract_ok_holds _ f _ Hc pr Hpr) |]].
  - unfold platform_props_for in Hpr. apply filter_In in Hpr as [Hpr _].
    destruct Hf as [<- | [<- | Hf]]; [| | exact (platform_inv _ S ev f Hf pr Hpr)];
      exfalso; simpl in Hpr; destruct Hpr as [E | [E | []]]; discriminate.
  - exfalso. unfold no_input_props in HU. rewrite forallb_forall in HU.
    specialize (HU _ Hpr). simpl in HU. unfold input_ok in Hok.
    destruct (find_decl D (fst f)) as [d|]; try discriminate.
    apply andb_true_iff in Hok as [Hok _]. apply andb_true_iff in Hok as [Hr _]. rewrite Hr in HU. discriminate.
Qed.

(** The states reachable from [init] through any sequence of events. *)
Inductive reach_ev (fuel : nat) (p : prog) (S : schema) (init : db) : db -> Prop :=
| rev_init : reach_ev fuel p S init init
| rev_step : forall st ev st' out,
    reach_ev fuel p S init st -> tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
    reach_ev fuel p S init st'.

(** Every reachable state satisfies the properties, and so does every fact of
    every tick taken from one, the messages and responses sent included. *)
Theorem reach_ev_props : forall fuel p S U init st,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach_ev fuel p S init st ->
  db_ok (decls p) st /\ (forall f, In f st -> inv_fact I (in_db st) f).
Proof.
  intros fuel p S U init st I Hwf Hok HU Hdb Hinit Hr.
  induction Hr as [| st ev st' out Hr IH Ht].
  - split; [apply db_okb_ok; exact Hdb | apply inv_check_sound; exact Hinit].
  - destruct IH as [Hst Hinv]. split.
    + destruct (tick_sound fuel p st _ st' out Hwf Hst (inputs_db_ok _ S ev) Ht) as [H _]. exact H.
    + apply (proj1 (tick_props fuel p I st _ st' out Hwf Hok Hst (inputs_db_ok _ S ev) Hinv
                      (fun f Hf => inputs_inv _ S U ev f HU Hf) Ht)).
Qed.

(** Every tick taken from a reachable state: the tick's facts [d] (what
    [run_strata] computes from the state and the event's inputs) include the
    outputs, and each of them satisfies the properties, with the facts a
    property requires looked up in [d]. *)
Theorem reach_ev_outputs : forall fuel p S U init st ev st' out,
  let I := (platform_props_for (decls p) ++ contract S ++ U)%list in
  wf_prog p = true -> props_ok p I = true -> no_input_props (decls p) U = true ->
  db_okb (decls p) init = true -> inv_check I init init = true ->
  reach_ev fuel p S init st -> tick fuel p st (inputs_of (decls p) S ev) = Some (st', out) ->
  exists d, run_strata fuel (strata p) (add_facts (inputs_of (decls p) S ev) st) = Some d /\
    (forall f, In f out -> In f d) /\ (forall f, In f d -> inv_fact I (in_db d) f).
Proof.
  intros fuel p S U init st ev st' out I Hwf Hok HU Hdb Hinit Hr Ht.
  destruct (reach_ev_props fuel p S U init st Hwf Hok HU Hdb Hinit Hr) as [Hst Hinv].
  apply (proj2 (tick_props fuel p I st _ st' out Hwf Hok Hst (inputs_db_ok _ S ev) Hinv
                  (fun f Hf => inputs_inv _ S U ev f HU Hf) Ht)).
Qed.

(** What a program receives from a client is exactly what the client sent:
    a client that sends [encode name vs] (a declared message, well typed)
    makes the program see the fact [name(rid, conn, vs...)], and the same
    text can mean nothing else ([Protocol.encode_decode]). *)
Theorem client_message : forall S name ts vs rid tm c,
  lookup (msgs S) name = Some ts -> name_ok name = true ->
  forallb wire_ty ts = true -> check_values vs ts = true ->
  mem name platform_names = false ->
  In (name, VInt rid :: VInt c :: vs) (expand_event S (EvWsMsg rid tm c (encode name vs))).
Proof.
  intros S name ts vs rid tm c Hl Hn Hw Hv Hp. simpl. right. apply in_or_app. right.
  unfold message_facts. rewrite (decode_encode (msgs S) name ts vs Hl Hn Hw Hv), Hp. left. reflexivity.
Qed.
