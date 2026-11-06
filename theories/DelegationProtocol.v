(** * The coordinator's executable wire boundary.

    Raw HTTP headers are not collapsed before this module sees them.  All
    command selection, exact-field decoding, credential selection and response
    construction is extracted from this file.  Socket framing, time, entropy
    and durable ordering remain the host's responsibilities.

    The token endpoint implements a deliberately narrow RFC 8693 profile:
    opaque, client-bound authorization-grant references, not OAuth access
    tokens.  The private token type URI is not an IANA registration. *)
From Stdlib Require Import ZArith String Ascii List Bool Lia.
From OC Require Import Types Expr Protocol Json Platform Delegation Coordination CoordinationImpl.
Import ListNotations.
Open Scope string_scope.

Definition delegation_token_type := "urn:outcome:token-type:delegation".
Definition token_exchange_type := "urn:ietf:params:oauth:grant-type:token-exchange".

Definition key_allowed (names : list string) (k : string) :=
  existsb (String.eqb k) names.
Definition only_keys {A} (names : list string) (kvs : list (string * A)) :=
  forallb (fun kv => key_allowed names (fst kv)) kvs.

Definition strict_fields (fs : list (string * ty)) (kvs : list (string * json)) :=
  if only_keys (map fst fs) kvs then json_fields fs kvs else None.
Definition strict_json (fs : list (string * ty)) (body : string) :=
  if utf8_valid body then
    match jparse body with Some (JObj kvs) => strict_fields fs kvs | _ => None end
  else None.

Lemma strict_fields_spec : forall fs kvs vs,
  strict_fields fs kvs = Some vs ->
  json_fields fs kvs = Some vs /\
  Forall (fun kv => In (fst kv) (map fst fs)) kvs.
Proof.
  intros fs kvs vs H. unfold strict_fields in H.
  destruct (only_keys (map fst fs) kvs) eqn:E; try discriminate.
  split; [exact H|]. unfold only_keys in E.
  apply Forall_forall. intros kv Hin. apply forallb_forall with (x := kv) in E; auto.
  unfold key_allowed in E. apply existsb_exists in E.
  destruct E as [x [Hx He]]. apply String.eqb_eq in He. subst. exact Hx.
Qed.

Theorem strict_json_spec : forall fs body vs,
  strict_json fs body = Some vs ->
  json_get fs body = Some vs /\
  exists kvs, jparse body = Some (JObj kvs) /\
    Forall (fun kv => In (fst kv) (map fst fs)) kvs.
Proof.
  intros fs body vs H. unfold strict_json in H.
  destruct (utf8_valid body); try discriminate.
  destruct (jparse body) as [[|b|n|s|a|kvs]|] eqn:E; try discriminate.
  apply strict_fields_spec in H. destruct H as [Hf Hk]. split.
  - unfold json_get. rewrite E. exact Hf.
  - exists kvs. auto.
Qed.

Theorem strict_json_typed : forall fs body vs,
  strict_json fs body = Some vs -> check_values vs (map snd fs) = true.
Proof. intros. apply json_get_typed with (s := body). apply (strict_json_spec _ _ _ H). Qed.

Definition header_matches (name : string) (hs : list (string * string)) :=
  filter (fun kv => String.eqb (lower (fst kv)) name) hs.
Definition single_header (name : string) (hs : list (string * string)) :=
  match header_matches name hs with [(_, v)] => Some v | _ => None end.

Theorem single_header_exact : forall name hs v,
  single_header name hs = Some v ->
  exists k, header_matches name hs = [(k, v)].
Proof.
  intros name hs v H. unfold single_header in H.
  destruct (header_matches name hs) as [|[k x] [|p rest]] eqn:E; try discriminate.
  injection H as <-. exists k. reflexivity.
Qed.

Theorem duplicate_header_denied : forall name hs k1 v1 k2 v2 rest,
  header_matches name hs = (k1,v1)::(k2,v2)::rest -> single_header name hs = None.
Proof. intros. unfold single_header. rewrite H. reflexivity. Qed.

Definition reserve_fields : list (string * ty) :=
  [("request_id",TStr);("audience",TStr);("scope",TStr);("resource",TStr);("amount",TInt)].
Definition reference_fields : list (string * ty) :=
  [("request_id",TStr);("reservation",TStr)].
Definition revoke_fields : list (string * ty) := [("request_id",TStr);("token",TStr)].
Definition exchange_fields : list (string * ty) :=
  [("request_id",TStr);("subject_token",TStr);("target_client",TStr);
   ("audience",TStr);("scope",TStr);("resource",TStr);("expires_at",TInt);
   ("depth",TInt);("budget",TInt);("uses",TInt)].

(** This profile accepts one nonempty scope token and one resource in the
    documented private URI namespace; it does not pretend to parse all URIs. *)
Definition profile_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  (Nat.leb 48 n && Nat.leb n 57 || Nat.leb 65 n && Nat.leb n 90 ||
   Nat.leb 97 n && Nat.leb n 122 || Ascii.eqb c "-" || Ascii.eqb c "_" || Ascii.eqb c ".")%bool.
Definition profile_word (s : string) :=
  negb (String.eqb s "") && forallb profile_char (list_ascii_of_string s).
(** Untrusted strings are inspected as character lists. With [nat] kept
    inductive for extraction, [String.length] and [substring] copy the rest of
    the string at every character, which is quadratic in the input size. *)
Definition resource_prefix := "urn:outcome:resource:".
Fixpoint ascii_prefixb (p cs : list ascii) : bool :=
  match p, cs with
  | [], _ => true
  | a :: p', c :: cs' => Ascii.eqb a c && ascii_prefixb p' cs'
  | _ :: _, [] => false
  end.
Definition profile_chars (cs : list ascii) : bool :=
  match cs with [] => false | _ => forallb profile_char cs end.
Definition profile_resource (s : string) :=
  let cs := list_ascii_of_string s in
  let p := list_ascii_of_string resource_prefix in
  ascii_prefixb p cs && profile_chars (skipn (List.length p) cs).

(** The body length as an exact integer, in one linear pass. *)
Definition byte_count (s : string) : Z :=
  fold_left (fun n (_ : ascii) => Z.succ n) (list_ascii_of_string s) 0%Z.

Lemma byte_count_length : forall s, byte_count s = Z.of_nat (String.length s).
Proof.
  assert (F : forall l n, fold_left (fun n (_ : ascii) => Z.succ n) l n =
    (n + Z.of_nat (List.length l))%Z).
  { induction l as [|c l IH]; intros n; simpl; [lia|]. rewrite IH. lia. }
  assert (L : forall s, List.length (list_ascii_of_string s) = String.length s).
  { induction s as [|c s IH]; simpl; [reflexivity|]. rewrite IH; reflexivity. }
  intros s; unfold byte_count; rewrite F, L; lia.
Qed.
Definition profile_permissions (a sc r : string) :=
  profile_word a && profile_word sc && profile_resource r.

Definition decode_json_command (path grant body : string) : option (string * coord_command) :=
  if String.eqb path "/v1/reserve" then
    match strict_json reserve_fields body with
    | Some [VStr rid; VStr aud; VStr scope; VStr resource; VInt amount] =>
        if profile_permissions aud scope resource then
          Some (rid, CmdReserve grant aud scope resource amount) else None
    | _ => None end
  else if String.eqb path "/v1/commit" then
    match strict_json reference_fields body with
    | Some [VStr rid; VStr r] => Some (rid, CmdCommit r) | _ => None end
  else if String.eqb path "/v1/release" then
    match strict_json reference_fields body with
    | Some [VStr rid; VStr r] => Some (rid, CmdRelease r) | _ => None end
  else if String.eqb path "/v1/status" then
    match strict_json reference_fields body with
    | Some [VStr rid; VStr r] => Some (rid, CmdStatus r) | _ => None end
  else if String.eqb path "/v1/revoke" then
    match strict_json revoke_fields body with
    | Some [VStr rid; VStr t] => Some (rid, CmdRevoke t) | _ => None end
  else if String.eqb path "/v1/exchange" then
    match strict_json exchange_fields body with
    | Some [VStr rid; VStr tok; VStr client; VStr aud; VStr scope; VStr resource;
            VInt expires; VInt depth; VInt budget; VInt uses] =>
        if profile_permissions aud scope resource then
          Some (rid, CmdExchange tok client [aud] [scope] [resource] expires depth budget uses)
        else None
    | _ => None end
  else None.

Theorem reserve_decoding_exact : forall grant body rid aud sc res amount,
  decode_json_command "/v1/reserve" grant body =
    Some (rid, CmdReserve grant aud sc res amount) ->
  json_get reserve_fields body = Some [VStr rid;VStr aud;VStr sc;VStr res;VInt amount] /\
  profile_permissions aud sc res = true.
Proof.
  intros grant body rid aud sc res amount H. unfold decode_json_command in H.
  rewrite String.eqb_refl in H.
  destruct (strict_json reserve_fields body) as [vs|] eqn:E; try discriminate.
  destruct vs as [|v1 vs]; try discriminate. destruct v1; try discriminate.
  destruct vs as [|v2 vs]; try discriminate. destruct v2; try discriminate.
  destruct vs as [|v3 vs]; try discriminate. destruct v3; try discriminate.
  destruct vs as [|v4 vs]; try discriminate. destruct v4; try discriminate.
  destruct vs as [|v5 vs]; try discriminate. destruct v5; try discriminate.
  destruct vs; try discriminate.
  destruct (profile_permissions s0 s1 s2) eqn:P; try discriminate.
  injection H as <- <- <- <- <-. split; [apply (strict_json_spec _ _ _ E)|exact P].
Qed.

Definition form_one (name : string) (ps : list (string * string)) : option string :=
  match filter (fun kv => String.eqb (fst kv) name) ps with
  | [(_,v)] => Some v | _ => None end.
Definition form_number (s : string) : option Z :=
  match decode [("n",[TInt])] ("n " ++ s) with
  | Some (_, [VInt n]) => Some n | _ => None end.
Definition form_value (t : ty) (s : string) : option value :=
  match t with
  | TStr => Some (VStr s)
  | TInt => match form_number s with Some n => Some (VInt n) | None => None end
  | _ => None end.
Fixpoint form_values (fs : list (string * ty)) (ps : list (string * string)) : option (list value) :=
  match fs with
  | [] => Some []
  | (name,t)::rest =>
      match form_one name ps, form_values rest ps with
      | Some text, Some vs => match form_value t text with Some v => Some (v::vs) | _ => None end
      | _,_ => None end
  end.

Theorem form_values_exact : forall fs ps vs,
  form_values fs ps = Some vs ->
  Forall2 (fun ft v => exists text, form_one (fst ft) ps = Some text /\
    form_value (snd ft) text = Some v) fs vs.
Proof.
  induction fs as [|[name t] fs IH]; intros ps vs H; cbn [form_values] in H.
  - injection H as <-. constructor.
  - destruct (form_one name ps) as [s|] eqn:E; try discriminate.
    destruct (form_values fs ps) as [rest|] eqn:F; try discriminate.
    destruct (form_value t s) as [v|] eqn:V; try discriminate.
    injection H as <-. constructor; [exists s; auto|eapply IH; eauto].
Qed.

Definition oauth_fields : list (string * ty) :=
  [("grant_type",TStr);("subject_token_type",TStr);("subject_token",TStr);
   ("outcome_request_id",TStr);("outcome_target_client",TStr);
   ("audience",TStr);("scope",TStr);("resource",TStr);
   ("outcome_expires_at",TInt);("outcome_depth",TInt);("outcome_budget",TInt);("outcome_uses",TInt)].
Definition requested_type_ok (ps : list (string * string)) :=
  match filter (fun kv => String.eqb (fst kv) "requested_token_type") ps with
  | [] => true
  | [(_,t)] => String.eqb t delegation_token_type
  | _ => false end.
Fixpoint percent_octets (cs : list ascii) : bool :=
  match cs with
  | [] => true
  | c::rest =>
      if Ascii.eqb c "%" then
        match rest with
        | a::b::tail => match Platform.hexv a, Platform.hexv b with
                       | Some _,Some _ => percent_octets tail | _,_ => false end
        | _ => false end
      else percent_octets rest
  end.
Definition form_encoding_ok (body : string) : bool :=
  utf8_valid body && percent_octets (list_ascii_of_string body) &&
  forallb (fun kv => utf8_valid (fst kv) && utf8_valid (snd kv)) (form_pairs body).
Definition decode_oauth (body : string) : option (string * coord_command) :=
  if form_encoding_ok body then
  let ps := form_pairs body in
  if only_keys ("requested_token_type" :: map fst oauth_fields) ps && requested_type_ok ps then
    match form_values oauth_fields ps with
    | Some [VStr gt; VStr typ; VStr tok; VStr rid; VStr client;
            VStr aud; VStr scope; VStr resource; VInt expires; VInt depth; VInt budget; VInt uses] =>
        if String.eqb gt token_exchange_type && String.eqb typ delegation_token_type &&
           profile_permissions aud scope resource then
          Some (rid, CmdExchange tok client [aud] [scope] [resource] expires depth budget uses)
        else None
    | _ => None end
  else None else None.

(** Client-chosen references (request keys, grant and reservation
    references, recipients) are at most [max_reference] bytes. They are keys of
    the coordinator's search trees, so this bounds the cost of each lookup. *)
Definition max_reference : Z := 256.
Definition short_reference (s : string) : bool := Z.leb (byte_count s) max_reference.
Definition refs_bounded (rc : string * coord_command) : bool :=
  let '(rid, cmd) := rc in
  short_reference rid &&
  match cmd with
  | CmdExchange tok client _ _ _ _ _ _ _ => short_reference tok && short_reference client
  | CmdReserve tok _ _ _ _ => short_reference tok
  | CmdCommit r | CmdRelease r | CmdStatus r => short_reference r
  | CmdRevoke t => short_reference t
  end.

Definition protocol_decode (meth path : string) (hs : list (string * string)) (body : string)
  : option (string * (string * coord_command)) :=
  if (match header_matches "transfer-encoding" hs, single_header "content-length" hs with
      | [], Some len => String.eqb len (show_int (byte_count body))
      | _, _ => false end) then
  if String.eqb meth "POST" then
    match single_header "authorization" hs, single_header "content-type" hs with
    | Some credential, Some ctype =>
        let decoded :=
          if String.eqb path "/oauth/token" then
            if String.eqb ctype "application/x-www-form-urlencoded" then decode_oauth body else None
          else if String.eqb ctype "application/json" then
            if String.eqb path "/v1/reserve" then
              match single_header "x-outcome-grant" hs with
              | Some tok => decode_json_command path tok body | None => None end
            else decode_json_command path "" body
          else None in
        match decoded with
        | Some rc => if refs_bounded rc then Some (credential,rc) else None
        | None => None end
    | _,_ => None end
  else None else None.

Theorem protocol_auth_exact : forall meth path hs body credential rc,
  protocol_decode meth path hs body = Some (credential,rc) ->
  meth = "POST" /\ exists k, header_matches "authorization" hs = [(k,credential)].
Proof.
  intros meth path hs body credential rc H. unfold protocol_decode in H.
  destruct (match header_matches "transfer-encoding" hs, single_header "content-length" hs with
      | [], Some len => String.eqb len (show_int (byte_count body))
      | _, _ => false end); try discriminate.
  destruct (String.eqb meth "POST") eqn:M; try discriminate. apply String.eqb_eq in M.
  destruct (single_header "authorization" hs) as [c|] eqn:A; try discriminate.
  destruct (single_header "content-type" hs) as [ct|] eqn:C; try discriminate.
  destruct (if String.eqb path "/oauth/token"
            then if String.eqb ct "application/x-www-form-urlencoded" then decode_oauth body else None
            else if String.eqb ct "application/json"
                 then if String.eqb path "/v1/reserve"
                      then match single_header "x-outcome-grant" hs with
                           | Some tok => decode_json_command path tok body | None => None end
                      else decode_json_command path "" body
                 else None) as [p|]; try discriminate.
  destruct (refs_bounded p); try discriminate.
  injection H as <- <-. split; [exact M|eapply single_header_exact; eauto].
Qed.

Theorem protocol_refs_bounded : forall meth path hs body credential rc,
  protocol_decode meth path hs body = Some (credential,rc) -> refs_bounded rc = true.
Proof.
  intros meth path hs body credential rc H. unfold protocol_decode in H.
  repeat match type of H with
  | context [if ?b then _ else _] => destruct b eqn:?; try discriminate
  | context [match ?e with _ => _ end] => destruct e eqn:?; try discriminate
  end.
  all: injection H as _ <-; assumption.
Qed.

Definition reply_fields : list (string * ty) :=
  [("ok",TBool);("status",TStr);("reservation",TStr);("receipt",TStr);
   ("access_token",TStr);("expires_in",TInt);("issued_token_type",TStr);("token_type",TStr)].
Definition reply_values (r : coord_response) : list value :=
  [VBool (response_ok r);VStr (response_status r);VStr (response_reservation r);
   VStr (response_receipt r);VStr (response_token r);VInt (response_expires r);
   VStr delegation_token_type;VStr "N_A"].
Definition protocol_reply (r : coord_response) : string := json_enc reply_fields (reply_values r).
Definition protocol_error : string :=
  json_enc [("ok",TBool);("status",TStr);("error",TStr)]
           [VBool false;VStr "invalid_request";VStr "invalid_request"].
(** RFC 6749 section 5.2: a client that fails authentication gets
    [invalid_client]; an unusable, revoked or expired subject token gets
    [invalid_grant]; an audience or resource outside the parent grant gets
    [invalid_target] (RFC 8693 section 2.2.2); anything else [invalid_request]. *)
Definition oauth_error_code (r : coord_response) :=
  if String.eqb (response_status r) "invalid_client" then "invalid_client"
  else if String.eqb (response_status r) "invalid_grant" then "invalid_grant"
  else if String.eqb (response_status r) "invalid_target" then "invalid_target"
  else "invalid_request".
Definition oauth_error_reply (r : coord_response) :=
  json_enc [("error",TStr)] [VStr (oauth_error_code r)].
(** 401 (with a challenge) for a missing or unknown client credential, 409 for
    a reused request key with a different command, 400 for a malformed
    request and 403 for every authority decision. *)
Definition response_code (r : coord_response) : Z :=
  if response_ok r then 200
  else if String.eqb (response_status r) "invalid_client" then 401
  else if String.eqb (response_status r) "invalid_request" then 400
  else if String.eqb (response_status r) "idempotency_conflict" then 409
  else 403.
Definition protocol_response (path : string) (r : coord_response) : Z * string :=
  if String.eqb path "/oauth/token" && negb (response_ok r) then
    ((if String.eqb (response_status r) "invalid_client" then 401 else 400)%Z,oauth_error_reply r)
  else (response_code r, protocol_reply r).

Theorem protocol_response_ok : forall path r,
  response_ok r = true -> protocol_response path r = (200%Z, protocol_reply r).
Proof.
  intros path r H; unfold protocol_response, response_code; rewrite H.
  simpl; rewrite andb_false_r; reflexivity.
Qed.

Theorem protocol_response_invalid_client : forall path,
  fst (protocol_response path (coord_error "invalid_client")) = 401%Z.
Proof.
  intros path; unfold protocol_response; simpl.
  destruct (String.eqb path "/oauth/token"); reflexivity.
Qed.
Definition protocol_headers (status : Z) : list (string * string) :=
  [("Content-Type","application/json");("Cache-Control","no-store");("Pragma","no-cache")]
  ++ if Z.eqb status 401 then [("WWW-Authenticate","Bearer realm=""ol-coordinator""")] else [].

Theorem protocol_unauthorized_challenge :
  In ("WWW-Authenticate","Bearer realm=""ol-coordinator""") (protocol_headers 401).
Proof. cbn. auto. Qed.

Theorem protocol_response_no_store : forall status,
  In ("Cache-Control","no-store") (protocol_headers status).
Proof. intros; unfold protocol_headers; simpl; auto. Qed.

Theorem oauth_error_roundtrip : forall r,
  json_get [("error",TStr)] (oauth_error_reply r) = Some [VStr (oauth_error_code r)].
Proof.
  intros. unfold oauth_error_reply. apply json_get_enc.
  - repeat constructor; simpl; intuition discriminate.
  - reflexivity.
  - reflexivity.
Qed.

Theorem protocol_reply_roundtrip : forall r,
  json_get reply_fields (protocol_reply r) = Some (reply_values r).
Proof.
  intros r. unfold protocol_reply. apply json_get_enc.
  - repeat constructor; simpl; intuition discriminate.
  - reflexivity.
  - reflexivity.
Qed.

(** The serializer receives only the public result; changing credentials,
    request headers, or the grant store cannot affect these bytes except
    through those explicitly selected result fields. *)
Theorem protocol_reply_extensional : forall a b,
  reply_values a = reply_values b -> protocol_reply a = protocol_reply b.
Proof. intros a b H. unfold protocol_reply. rewrite H. reflexivity. Qed.

(** A request that does not decode is answered 401 with a challenge when it
    carries no credential at all, and 400 otherwise (including duplicated
    credentials, which RFC 6749 treats as an invalid request). *)
Definition protocol_reject (path : string) (hs : list (string * string)) : Z * string :=
  match header_matches "authorization" hs with
  | [] => protocol_response path (coord_error "invalid_client")
  | _ => (400%Z, protocol_error)
  end.

Definition protocol_apply (now : Z) (entropy meth path : string)
  (hs : list (string * string)) (body : string) (s : coord_state)
  : coord_state * (Z * string) :=
  match protocol_decode meth path hs body with
  | None => (s, protocol_reject path hs)
  | Some (credential,(rid,cmd)) =>
      let '(s',r) := coord_apply now entropy credential rid cmd s in
      (s', protocol_response path r)
  end.

Theorem malformed_request_no_effect : forall now entropy meth path hs body s,
  protocol_decode meth path hs body = None ->
  protocol_apply now entropy meth path hs body s = (s, protocol_reject path hs).
Proof. intros. unfold protocol_apply. rewrite H. reflexivity. Qed.

Theorem protocol_missing_credential_challenge : forall now entropy meth path hs body s,
  header_matches "authorization" hs = [] ->
  protocol_apply now entropy meth path hs body s =
    (s, protocol_response path (coord_error "invalid_client")) /\
  fst (protocol_response path (coord_error "invalid_client")) = 401%Z.
Proof.
  intros now entropy meth path hs body s H. split; [|apply protocol_response_invalid_client].
  unfold protocol_apply. destruct (protocol_decode meth path hs body) as [[c rc]|] eqn:D.
  - apply protocol_auth_exact in D as [_ [k K]]. rewrite H in K; discriminate.
  - unfold protocol_reject; rewrite H; reflexivity.
Qed.

Theorem protocol_dispatch_exact : forall now entropy meth path hs body s c rid cmd,
  protocol_decode meth path hs body = Some (c,(rid,cmd)) ->
  protocol_apply now entropy meth path hs body s =
    let '(s',r) := coord_apply now entropy c rid cmd s in
    (s',protocol_response path r).
Proof. intros. unfold protocol_apply. rewrite H. reflexivity. Qed.

Definition credential_fields : list (string * ty) := [("secret",TStr);("principal",TStr)].
Definition edge_fields : list (string * ty) := [("from",TStr);("to",TStr)].
Definition root_fields : list (string * ty) :=
  [("id",TStr);("subject",TStr);("tenant",TStr);("actor",TStr);
   ("audience",TStr);("scope",TStr);("resource",TStr);("expires_at",TInt);
   ("depth",TInt);("budget",TInt);("uses",TInt)].
Definition decode_credential (j : json) : option coord_credential :=
  match j with
  | JObj kvs => match strict_fields credential_fields kvs with
                | Some [VStr secret;VStr principal] => Some (mkCoordCredential secret principal)
                | _ => None end
  | _ => None end.
Definition decode_edge (j : json) : option (string * string) :=
  match j with
  | JObj kvs => match strict_fields edge_fields kvs with
                | Some [VStr source;VStr target] => Some (source,target)
                | _ => None end
  | _ => None end.
Definition decode_root (now : Z) (j : json) : option grant :=
  match j with
  | JObj kvs => match strict_fields root_fields kvs with
      | Some [VStr id;VStr subject;VStr tenant;VStr actor;VStr aud;VStr scope;VStr resource;
              VInt expires;VInt depth;VInt budget;VInt uses] =>
          if profile_permissions aud scope resource then
            Some (mkGrant id None subject tenant subject actor [scope] [resource] [aud]
                          now expires depth budget uses)
          else None
      | _ => None end
  | _ => None end.
Fixpoint decode_list {A} (f : json -> option A) (js : list json) : option (list A) :=
  match js with
  | [] => Some []
  | j::rest => match f j, decode_list f rest with
               | Some x,Some xs => Some (x::xs) | _,_ => None end
  end.
Definition json_member (name : string) (kvs : list (string * json)) :=
  match named name kvs with [(_,j)] => Some j | _ => None end.
Definition decode_config (now : Z) (body : string)
  : option (list coord_credential * list (string * string) * list grant) :=
  if utf8_valid body then
  match jparse body with
  | Some (JObj kvs) =>
      if only_keys ["credentials";"edges";"roots"] kvs then
        match json_member "credentials" kvs, json_member "edges" kvs, json_member "roots" kvs with
        | Some (JArr cs),Some (JArr es),Some (JArr rs) =>
            match decode_list decode_credential cs,decode_list decode_edge es,decode_list (decode_root now) rs with
            | Some credentials,Some edges,Some roots => Some (credentials,edges,roots)
            | _,_,_ => None end
        | _,_,_ => None end
      else None
  | _ => None end else None.
Definition protocol_init (now : Z) (body : string) : option coord_state :=
  match decode_config now body with
  | Some (credentials,edges,roots) => coord_init now credentials edges roots
  | None => None end.

Theorem protocol_init_checked : forall now body s,
  protocol_init now body = Some s ->
  exists credentials edges roots, decode_config now body = Some (credentials,edges,roots) /\
    coord_init now credentials edges roots = Some s.
Proof.
  intros now body s H. unfold protocol_init in H.
  destruct (decode_config now body) as [[[cs es] rs]|] eqn:E; try discriminate.
  exists cs,es,rs. auto.
Qed.

Corollary protocol_init_valid : forall now body s,
  protocol_init now body = Some s -> CoordValid s.
Proof.
  intros now body s H. apply protocol_init_checked in H.
  destruct H as [cs [edges [roots [_ H]]]]. eapply coord_init_valid; eauto.
Qed.

Theorem decode_list_exact : forall A (f : json -> option A) js xs,
  decode_list f js = Some xs -> Forall2 (fun j x => f j = Some x) js xs.
Proof.
  intros A f js. induction js as [|j js IH]; intros xs H; cbn [decode_list] in H.
  - injection H as <-. constructor.
  - destruct (f j) as [x|] eqn:E; try discriminate.
    destruct (decode_list f js) as [rest|] eqn:F; try discriminate.
    injection H as <-. constructor; [exact E|eapply IH; eauto].
Qed.

Theorem strict_json_utf8 : forall fs body vs,
  strict_json fs body = Some vs -> utf8_valid body = true.
Proof. intros; unfold strict_json in H; destruct (utf8_valid body); congruence. Qed.

Theorem oauth_encoding_checked : forall body rc,
  decode_oauth body = Some rc -> form_encoding_ok body = true.
Proof. intros; unfold decode_oauth in H; destruct (form_encoding_ok body); congruence. Qed.

Theorem config_utf8_checked : forall now body config,
  decode_config now body = Some config -> utf8_valid body = true.
Proof. intros; unfold decode_config in H; destruct (utf8_valid body); congruence. Qed.

Theorem protocol_framing_exact : forall meth path hs body credential rc,
  protocol_decode meth path hs body = Some (credential,rc) ->
  header_matches "transfer-encoding" hs = [] /\
  exists k len, header_matches "content-length" hs = [(k,len)] /\
    len = show_int (Z.of_nat (String.length body)).
Proof.
  intros meth path hs body credential rc H. unfold protocol_decode in H.
  destruct (header_matches "transfer-encoding" hs) as [|h rest] eqn:T; try discriminate.
  destruct (single_header "content-length" hs) as [len|] eqn:L; try discriminate.
  destruct (String.eqb len (show_int (byte_count body))) eqn:E; try discriminate.
  apply single_header_exact in L. destruct L as [k K]. apply String.eqb_eq in E.
  rewrite byte_count_length in E.
  split; [reflexivity|exists k,len; auto].
Qed.

Theorem protocol_success_credential_bound : forall now entropy meth path hs body s credential rid cmd,
  protocol_decode meth path hs body = Some (credential,(rid,cmd)) ->
  response_ok (snd (coord_apply now entropy credential rid cmd s)) = true ->
  exists k principal, header_matches "authorization" hs = [(k,credential)] /\
    coord_authenticate credential (coord_credentials s) = Some principal.
Proof.
  intros now entropy meth path hs body s credential rid cmd H A.
  apply protocol_auth_exact in H. destruct H as [_ [k K]].
  apply coord_success_authenticated in A. destruct A as [principal P].
  exists k,principal. auto.
Qed.

Theorem protocol_preserves_validity : forall now entropy meth path hs body s,
  CoordValid s -> CoordValid (fst (protocol_apply now entropy meth path hs body s)).
Proof.
  intros now entropy meth path hs body s H. unfold protocol_apply.
  destruct (protocol_decode meth path hs body) as [[credential [rid cmd]]|]; [|exact H].
  destruct (coord_apply now entropy credential rid cmd s) as [next answer] eqn:E. simpl.
  pose proof (coord_apply_preserves now entropy credential rid cmd s H) as V.
  rewrite E in V. exact V.
Qed.

(** ** The deployed, indexed coordinator behind the same wire protocol *)

Definition protocol_init_impl (now : Z) (body : string) : option coord_impl :=
  match protocol_init now body with Some s => Some (impl_init s) | None => None end.

Theorem protocol_init_impl_spec : forall now body i,
  protocol_init_impl now body = Some i ->
  exists s, protocol_init now body = Some s /\ impl_abs i = s /\ ImplInv i.
Proof.
  intros now body i H. unfold protocol_init_impl in H.
  destruct (protocol_init now body) as [s|] eqn:P; [|discriminate]. injection H as <-.
  exists s. split; [reflexivity|].
  apply protocol_init_checked in P as [cs [es [roots [_ C]]]].
  unfold coord_init in C. destruct (_ && coord_validb _); [|discriminate]. injection C as <-.
  apply impl_init_spec; reflexivity.
Qed.

Definition protocol_apply_impl (now : Z) (entropy meth path : string)
  (hs : list (string * string)) (body : string) (i : coord_impl)
  : coord_impl * (Z * string) :=
  match protocol_decode meth path hs body with
  | None => (i, protocol_reject path hs)
  | Some (credential,(rid,cmd)) =>
      let '(i',r) := impl_apply now entropy credential rid cmd i in
      (i', protocol_response path r)
  end.

(** Every request to the deployed coordinator yields exactly the spec's
    successor state and the spec's reply bytes. *)
Theorem protocol_apply_impl_refines : forall now entropy meth path hs body i i' out,
  ImplInv i -> protocol_apply_impl now entropy meth path hs body i = (i', out) ->
  protocol_apply now entropy meth path hs body (impl_abs i) = (impl_abs i', out) /\ ImplInv i'.
Proof.
  intros now entropy meth path hs body i i' out Inv H.
  unfold protocol_apply_impl in H; unfold protocol_apply.
  destruct (protocol_decode meth path hs body) as [[c [rid cmd]]|].
  - destruct (impl_apply now entropy c rid cmd i) as [i1 r] eqn:A.
    destruct (impl_apply_refines now entropy c rid cmd i i1 r Inv A) as [E I1].
    rewrite E. inversion H; subst. split; [reflexivity|exact I1].
  - inversion H; subst. split; [reflexivity|exact Inv].
Qed.
