(* olserve.js: the verified core as a server, for hosts other than ol run.

   `ol build cloudflare` compiles and proves a program and writes it as a
   compiled server program (Olart.server). A host (runtime/cloudflare's
   Durable Object) loads it here and hands over each event; this runs the
   tick as ol run does (runtime/src/server.ml): the input facts from the raw
   event (Platform.inputs_of), the verified tick, the outcomes still checked
   on every tick, the reply to a request, the messages to connections (typed,
   ws_send, and the changes to shared relations, Replica.v), and the
   requests of [to net] contracts. It returns what changed in the state, for
   the host to store before it sends anything. It does no I/O.

     const ol = OLServer.load(text)          // a compiled server program
     ol.initial()                            // a new store's facts (as text): the program's init facts
     ol.restore(facts, lastRid)              // the stored facts (as text); throws if they break the program
     ol.http(now, method, target, ctype, body)   // -> result, with .status .headers .body
     ol.open(now)                            // a connection opens -> result, with .conn
     ol.message(now, conn, text), ol.close(now, conn)
     ol.clock(now), ol.boot(now), ol.extern(now, text)
     ol.declared(name), ol.nets(), ol.report(), ol.lastRid()

   A result is { ok, error, rid, sends: [[conn, text]], nets: [[name, text]],
   dels: [fact], adds: [fact] }, facts as text (Olart's s-expressions).

   Tick ids and connection ids are milliseconds since 1970, past 2^31, and
   OCaml ints are 31 bits in JavaScript: they are kept as big integers here,
   and cross to JavaScript as doubles (exact up to 2^53). *)

open Js_of_ocaml
module C = Oc_core
module Z = Big_int_Z

let fuel = 100_000

let fail msg =
  Js.Js_error.raise_ (Js.Js_error.of_error (Js.Unsafe.new_obj Js.error_constr [| Js.Unsafe.inject (Js.string msg) |]))

let fact_text f = Olart.to_string (Olart.fact_sx f)
let text_fact s = Olart.sx_fact (Olart.of_string s)
let js_num (x : Z.big_int) = Js.Unsafe.inject (Js.number_of_float (Z.float_of_big_int x))
let of_num (x : Js.Unsafe.any) = Z.big_int_of_string (Printf.sprintf "%.0f" (Float.round (Js.float_of_number (Js.Unsafe.coerce x))))
let jstrs l = Js.Unsafe.inject (Js.array (Array.of_list (List.map (fun s -> Js.Unsafe.inject (Js.string s)) l)))

(* Facts in [a] but not [b], and in [b] but not [a]; both strictly sorted. *)
let diff (a : C.db) (b : C.db) : C.db * C.db =
  let rec go a b dels adds =
    match (a, b) with
    | [], [] -> (List.rev dels, List.rev adds)
    | x :: a', [] -> go a' [] (x :: dels) adds
    | [], y :: b' -> go [] b' dels (y :: adds)
    | x :: a', y :: b' -> (
        match C.fact_cmp x y with
        | C.Eq -> go a' b' dels adds
        | C.Lt -> go a' b (x :: dels) adds
        | C.Gt -> go a b' dels (y :: adds))
  in
  go a b [] []

let header_safe v = not (String.exists (fun c -> Char.code c < 32 || Char.code c = 127) v)
let show_fact f = fact_text f

let make (a : Olart.server) =
  let state = ref (C.add_facts a.Olart.sinit []) in
  let last_rid = ref Z.zero_big_int in
  (* open connections, by id: whether they have had their snapshot of the shared state *)
  let conns : (string, Z.big_int * bool ref) Hashtbl.t = Hashtbl.create 16 in
  let schema = { C.msgs = a.Olart.smsgs_in; exts = a.Olart.sexts; contract = a.Olart.scontracts } in
  let decl n = List.find_opt (fun (d : C.reldecl) -> d.C.rname = n) a.Olart.sprog.C.decls in
  let declared n = decl n <> None in
  let is_state n = match decl n with Some d -> d.C.rrole = C.State | None -> false in
  let net_names = List.map (fun (n : Olart.net) -> n.Olart.nname) a.Olart.snets in
  (* ids come from the clock and only ever increase (programs name new
     entities by them) *)
  let next_rid now =
    let r = if Z.gt_big_int now !last_rid then now else Z.succ_big_int !last_rid in
    last_rid := r;
    r
  in
  let mine rid out =
    List.filter (fun ((_, vs) : C.fact) -> match vs with C.VInt x :: _ -> Z.eq_big_int x rid | _ -> false) out
  in
  let violations inputs state' out =
    let db_of name = if is_state name then state' else out in
    List.filter_map
      (fun (name, ks) ->
        if C.key_check (db_of name) name ks then None
        else Some (Printf.sprintf "key %s does not hold: two facts share a key" name))
      a.Olart.skeys
    @ List.concat_map
        (fun (src, k, targets) ->
          List.filter_map
            (fun ((r, _) as f) ->
              if r <> src then None
              else if List.exists (fun (t, kt) -> C.answers_check [ f ] (db_of t) src [ k ] t [ kt ]) targets then None
              else Some (show_fact f ^ " is not answered"))
            inputs)
        a.Olart.sanswers
  in
  let view_of r c db =
    match List.assoc_opt r a.Olart.sscopes with
    | Some (v, i) -> C.scoped (Olart.intern r) (Olart.intern v) i c db
    | None -> db
  in
  let open_shares, scoped_shares = List.partition (fun (r, _) -> not (List.mem_assoc r a.Olart.sscopes)) a.Olart.sshares in
  (* one event: its tick, and what follows from it *)
  let run ev rid =
    let inputs = List.map (fun (r, vs) -> (Olart.intern r, vs)) (C.inputs_of a.Olart.sprog.C.decls schema ev) in
    match C.tick fuel a.Olart.sprog !state inputs with
    | None -> Error "tick did not reach a fixpoint within the fuel bound"
    | Some (state', out) -> (
        match violations inputs state' out with
        | _ :: _ as errs -> Error ("Outcome violated, so this tick was rolled back:\n\n" ^ String.concat "\n" errs ^ "\n")
        | [] ->
            let old = !state in
            state := state';
            let dels, adds = diff old state' in
            let to_conn c text = if Hashtbl.mem conns (Z.string_of_big_int c) then [ (c, text) ] else [] in
            (* messages of this tick, then the shared relations' changes to synced connections *)
            let messages =
              List.concat_map
                (fun ((r, vs) : C.fact) ->
                  match (r, vs) with
                  | "ws_send", [ _; C.VInt c; C.VStr text ] -> to_conn c text
                  | name, _ :: C.VInt c :: fields when List.mem_assoc name a.Olart.smsgs_out -> to_conn c (C.encode name fields)
                  | _ -> [])
                (mine rid out)
            in
            let synced = Hashtbl.fold (fun _ (c, s) acc -> if !s then c :: acc else acc) conns [] in
            let shared =
              if dels = [] && adds = [] then []
              else
                let texts = List.concat_map (fun (r, _) -> C.sync_texts (Olart.intern r) old state') open_shares in
                List.concat_map
                  (fun c ->
                    List.map (fun t -> (c, t)) texts
                    @ List.concat_map
                        (fun (r, _) -> List.map (fun t -> (c, t)) (C.sync_texts (Olart.intern r) (view_of r c old) (view_of r c state')))
                        scoped_shares)
                  synced
            in
            let nets =
              List.filter_map
                (fun ((r, vs) : C.fact) ->
                  match vs with _ :: fields when List.mem r net_names -> Some (r, C.encode r fields) | _ -> None)
                out
            in
            Ok (out, dels, adds, messages @ shared, nets))
  in
  let result ?(extra = []) rid res =
    let base ok error sends nets dels adds =
      [ ("ok", Js.Unsafe.inject (Js.bool ok)); ("error", Js.Unsafe.inject (Js.string error)); ("rid", js_num rid);
        ("sends", Js.Unsafe.inject (Js.array (Array.of_list (List.map (fun (c, t) -> Js.Unsafe.inject (Js.array [| js_num c; Js.Unsafe.inject (Js.string t) |])) sends))));
        ("nets", Js.Unsafe.inject (Js.array (Array.of_list (List.map (fun (n, t) -> Js.Unsafe.inject (Js.array [| Js.Unsafe.inject (Js.string n); Js.Unsafe.inject (Js.string t) |])) nets))));
        ("dels", jstrs (List.map fact_text dels)); ("adds", jstrs (List.map fact_text adds)) ]
    in
    let fields =
      match res with
      | Error e -> base false e [] [] [] []
      | Ok (_, dels, adds, sends, nets) -> base true "" sends nets dels adds
    in
    Js.Unsafe.obj (Array.of_list (fields @ extra))
  in
  let event_of f now = let rid = next_rid now in (rid, run (f rid) rid) in
  let http now meth target ctype body =
    let now = of_num now and meth = Js.to_string meth and target = Js.to_string target in
    let ctype = Js.to_string ctype and body = Js.to_string body in
    let rid, res = event_of (fun rid -> C.EvHttp (rid, meth, target, ctype, body)) now in
    let status, headers, text =
      match res with
      | Error msg -> (500, [ ("Content-Type", "text/plain; charset=utf-8") ], msg)
      | Ok (out, _, _, _, _) -> (
          let replies =
            List.filter_map
              (fun ((r, vs) : C.fact) ->
                match (r, vs) with
                | "response", [ _; C.VInt s; C.VStr ct; C.VStr b ] ->
                    let s = Z.int_of_big_int s in
                    if not (header_safe ct) then Some (500, [ ("Content-Type", "text/plain") ], "a content type is one line\n")
                    else if s < 100 || s > 599 then Some (500, [ ("Content-Type", "text/plain") ], "a response's status is 100 to 599\n")
                    else Some (s, [ ("Content-Type", ct) ], b)
                | "redirect", [ _; C.VStr loc ] ->
                    if header_safe loc then Some (303, [ ("Location", loc) ], "")
                    else Some (500, [ ("Content-Type", "text/plain") ], "a redirect's location is one line\n")
                | _ -> None)
              (mine rid out)
          in
          match replies with
          | [ r ] -> r
          | [] -> (500, [ ("Content-Type", "text/plain") ], "the program produced no response for this request\n")
          | _ -> (500, [ ("Content-Type", "text/plain") ], "the program produced several responses for this request\n"))
    in
    result rid res
      ~extra:
        [ ("status", Js.Unsafe.inject (Js.number_of_float (float_of_int status)));
          ("headers", Js.Unsafe.inject (Js.array (Array.of_list (List.map (fun (k, v) -> jstrs [ k; v ]) headers))));
          ("body", Js.Unsafe.inject (Js.string text)) ]
  in
  (* A connection is named by the id of the tick that opens it; once that
     tick is done it gets every shared fact (its view of scoped ones), then
     each later tick's changes. *)
  let open_ now =
    let now = of_num now in
    let c = next_rid now in
    let key = Z.string_of_big_int c in
    let synced = ref false in
    Hashtbl.replace conns key (c, synced);
    let res = run (C.EvWsOpen (c, c)) c in
    let res =
      match res with
      | Ok (out, dels, adds, sends, nets) ->
          let snapshot =
            List.concat_map
              (fun (r, _) -> List.map (fun t -> (c, t)) (C.snapshot_texts (Olart.intern r) (view_of r c !state)))
              a.Olart.sshares
          in
          synced := true;
          Ok (out, dels, adds, sends @ snapshot, nets)
      | Error _ as e -> e
    in
    result c res ~extra:[ ("conn", js_num c) ]
  in
  let message now conn text =
    let c = of_num conn and text = Js.to_string text in
    let rid, res = event_of (fun rid -> C.EvWsMsg (rid, c, text)) (of_num now) in
    result rid res
  in
  let close now conn =
    let c = of_num conn in
    Hashtbl.remove conns (Z.string_of_big_int c);
    let rid, res = event_of (fun rid -> C.EvWsClose (rid, c)) (of_num now) in
    result rid res
  in
  let simple f now = let rid, res = event_of f (of_num now) in result rid res in
  (* the stored state: checked against the program before it is used (it may
     have been written by an earlier version), as ol run does *)
  let restore (facts : Js.js_string Js.t Js.js_array Js.t) last =
    let db = List.map (fun s -> text_fact (Js.to_string s)) (Array.to_list (Js.to_array facts)) in
    let bad = List.filter (fun f -> not (C.db_okb a.Olart.sprog.C.decls [ f ] && C.inv_check a.Olart.sprops db [ f ])) db in
    if bad <> [] then fail ("the stored state breaks this program's properties (or types), e.g. " ^ show_fact (List.hd bad));
    List.iter
      (fun (r, ks) -> if not (C.key_check db r ks) then fail ("the stored state breaks key " ^ r))
      a.Olart.sstate_keys;
    state := C.add_facts db [];
    last_rid := of_num last;
    jstrs (List.map fact_text !state)
  in
  let nets_json () =
    let jstr s = Js.to_string (Json.output (Js.string s)) in
    let value = function
      | C.VStr s -> jstr s
      | C.VInt z -> Z.string_of_big_int z
      | C.VBool b -> string_of_bool b
      | _ -> "null"
    in
    "{"
    ^ String.concat ","
        (List.map
           (fun (n : Olart.net) ->
             Printf.sprintf "%s:{\"method\":%s,\"url\":%s,\"headers\":[%s],\"fixed\":[%s],\"fields\":[%s]}" (jstr n.Olart.nname)
               (jstr n.Olart.nmethod) (jstr n.Olart.nurl)
               (String.concat ","
                  (List.map
                     (fun (h, parts) ->
                       Printf.sprintf "[%s,[%s]]" (jstr h)
                         (String.concat "," (List.map (fun (sec, t) -> Printf.sprintf "[%s,%s]" (jstr (if sec then "secret" else "text")) (jstr t)) parts)))
                     n.Olart.nheaders))
               (String.concat "," (List.map (fun (f, v) -> Printf.sprintf "[%s,%s]" (jstr f) (value v)) n.Olart.nfixed))
               (String.concat "," (List.map jstr n.Olart.nfields)))
           a.Olart.snets)
    ^ "}"
  in
  let fn1 f = Js.Unsafe.inject (Js.wrap_callback f) in
  Js.Unsafe.obj
    [| ("restore", fn1 restore);
       ("initial", fn1 (fun () -> jstrs (List.map fact_text (C.add_facts a.Olart.sinit []))));
       ("http", fn1 http);
       ("open", fn1 open_);
       ("message", fn1 message);
       ("close", fn1 close);
       ("clock", fn1 (simple (fun rid -> C.EvClock rid)));
       ("boot", fn1 (simple (fun rid -> C.EvBoot rid)));
       ("extern", fn1 (fun now text -> simple (fun rid -> C.EvExtern (rid, Js.to_string text)) now));
       ("declared", fn1 (fun n -> Js.bool (declared (Js.to_string n))));
       ("lastRid", fn1 (fun () -> js_num !last_rid));
       ("stateRelations",
         fn1 (fun () ->
             jstrs
               (List.filter_map
                  (fun (d : C.reldecl) ->
                    if d.C.rrole = C.State then Some (Olart.to_string (Olart.decl_sx d)) else None)
                  a.Olart.sprog.C.decls)));
       ("nets", fn1 (fun () -> Js.string (nets_json ())));
       ("report", fn1 (fun () -> jstrs a.Olart.sreport)) |]

(* The host's PBKDF2, if it gives one by the time a program is loaded
   (globalThis.OL_HOST_CRYPTO.pbkdf2(password, salt, count) -> hex, the
   strings as bytes, one per character): the Workers runtime's node:crypto
   takes milliseconds where digestif's OCaml, compiled to JavaScript, takes
   seconds. *)
let use_host_crypto () =
  let host = Js.Unsafe.get Js.Unsafe.global "OL_HOST_CRYPTO" in
  if Js.Optdef.test host && Js.Opt.test host then
    let f = Js.Unsafe.get host "pbkdf2" in
    if Js.Optdef.test f then
      Olcrypto.pbkdf2_host :=
        Some
          (fun pw salt count ->
            Js.to_string
              (Js.Unsafe.fun_call f
                 [| Js.Unsafe.inject (Js.bytestring pw); Js.Unsafe.inject (Js.bytestring salt);
                    Js.Unsafe.inject (Js.number_of_float (float_of_int count)) |]))

let load (text : Js.js_string Js.t) =
  use_host_crypto ();
  match Olart.decode_server (Js.to_string text) with
  | a -> make a
  | exception Olart.Bad msg -> fail ("not a compiled server program: " ^ msg)

let () = Js.export "OLServer" (Js.Unsafe.obj [| ("load", Js.Unsafe.inject (Js.wrap_callback load)) |])
