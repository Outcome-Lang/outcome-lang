(** * Example programs from docs/internals.md, checked and executed inside Rocq. *)

From Stdlib Require Import ZArith String List Bool.
From OC Require Import Types Expr Rules Safety.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition var x := EVar x.
Definition int z := EConst (VInt z) TInt.
Definition str s := EConst (VStr s) TStr.

(** Ticks produce sets of facts; compare results as sets. *)
Definition same_db (a b : db) : bool :=
  forallb (fun f => existsb (fact_eqb f) b) a && forallb (fun f => existsb (fact_eqb f) a) b.

Definition tick_gives (fuel : nat) (p : prog) (st inp st' out : db) : bool :=
  match tick fuel p st inp with
  | Some (s, o) => same_db s st' && same_db o out
  | None => false
  end.

(** ** Static web server *)

Definition server_decls : list reldecl := [
  mkDecl "request"  [TInt; TStr; TStr] Input;
  mkDecl "page"     [TStr; TStr]       State;
  mkDecl "has_page" [TStr]             Derived;
  mkDecl "response" [TInt; TInt; TStr] Output
].

(* has_page(p) :- page(p, b). *)
Definition r_has_page :=
  mkRule "has_page" [var "p"] Now [LPos "page" [PVar "p"; PWild]].

(* response(id, 200, b) :- request(id, m, p), guard m == "GET", page(p, b). *)
Definition r_ok :=
  mkRule "response" [var "id"; int 200; var "b"] Now
    [ LPos "request" [PVar "id"; PVar "m"; PVar "p"];
      LGuard (EBin OEq (var "m") (str "GET"));
      LPos "page" [PVar "p"; PVar "b"] ].

(* response(id, 404, "") :- request(id, m, p), not has_page(p). *)
Definition r_404 :=
  mkRule "response" [var "id"; int 404; str ""] Now
    [ LPos "request" [PVar "id"; PVar "m"; PVar "p"];
      LNeg "has_page" [PVar "p"] ].

(* page(p, b) @next :- page(p, b). *)
Definition r_keep_pages :=
  mkRule "page" [var "p"; var "b"] Next [LPos "page" [PVar "p"; PVar "b"]].

Definition server : prog :=
  mkProg server_decls [[r_has_page]; [r_ok; r_404]] [r_keep_pages].

Example server_wf : wf_prog server = true := eq_refl.

(** Putting the 404 rule in the same stratum as [has_page] would let it read
    an incomplete [has_page]; the stratification checker rejects it. *)
Example server_bad_strata :
  wf_prog (mkProg server_decls [[r_has_page; r_ok; r_404]] [r_keep_pages]) = false
  := eq_refl.

(** A status code written as a string is a type error. *)
Example server_bad_type :
  wf_prog (mkProg server_decls
     [[r_has_page];
      [mkRule "response" [var "id"; str "200"; var "b"] Now (body r_ok); r_404]]
     [r_keep_pages]) = false
  := eq_refl.

(** Using a variable that nothing binds is rejected (range restriction). *)
Example server_unbound :
  check_rule server_decls
    (mkRule "response" [var "id"; int 200; var "body"] Now (body r_ok)) = false
  := eq_refl.

Definition pages : db := [("page", [VStr "/"; VStr "<h1>hi</h1>"])].

Definition server_inputs : db := [
  ("request", [VInt 1; VStr "GET"; VStr "/"]);
  ("request", [VInt 2; VStr "GET"; VStr "/missing"]);
  ("request", [VInt 3; VStr "POST"; VStr "/"])
].

(** Request 3 (a POST to an existing page) gets no response at all: the gap a
    future coverage check ([answers request by response]) should report. *)
Example server_run :
  tick_gives 10 server pages server_inputs pages
    [("response", [VInt 1; VInt 200; VStr "<h1>hi</h1>"]);
         ("response", [VInt 2; VInt 404; VStr ""])] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Reverse proxy *)

Definition proxy_decls : list reldecl := [
  mkDecl "request"  [TInt; TStr; TStr]       Input;
  mkDecl "reply"    [TInt; TInt; TStr]       Input;
  mkDecl "timeout"  [TInt]                   Input;
  mkDecl "forward"  [TStr; TInt; TStr; TStr] Output;
  mkDecl "response" [TInt; TInt; TStr]       Output;
  mkDecl "pending"  [TInt]                   State;
  mkDecl "done"     [TInt]                   Derived
].

Definition proxy : prog :=
  mkProg proxy_decls
    [[ (* forward("api", id, m, p) :- request(id, m, p), guard prefix("/api/", p). *)
       mkRule "forward" [str "api"; var "id"; var "m"; var "p"] Now
         [ LPos "request" [PVar "id"; PVar "m"; PVar "p"];
           LGuard (EBin OPrefix (str "/api/") (var "p")) ];
       (* done(id) :- reply(id, _, _).   done(id) :- timeout(id). *)
       mkRule "done" [var "id"] Now [LPos "reply" [PVar "id"; PWild; PWild]];
       mkRule "done" [var "id"] Now [LPos "timeout" [PVar "id"]];
       (* response(id, s, b) :- pending(id), reply(id, s, b). *)
       mkRule "response" [var "id"; var "s"; var "b"] Now
         [ LPos "pending" [PVar "id"]; LPos "reply" [PVar "id"; PVar "s"; PVar "b"] ];
       (* response(id, 504, "") :- pending(id), timeout(id), not reply(id, _, _). *)
       mkRule "response" [var "id"; int 504; str ""] Now
         [ LPos "pending" [PVar "id"]; LPos "timeout" [PVar "id"];
           LNeg "reply" [PVar "id"; PWild; PWild] ] ]]
    [ (* pending(id) @next :- forward(u, id, m, p). *)
      mkRule "pending" [var "id"] Next [LPos "forward" [PWild; PVar "id"; PWild; PWild]];
      (* pending(id) @next :- pending(id), not done(id). *)
      mkRule "pending" [var "id"] Next [LPos "pending" [PVar "id"]; LNeg "done" [PVar "id"]] ].

Example proxy_wf : wf_prog proxy = true := eq_refl.

(** Tick 1: two requests arrive; only the /api/ one is forwarded. *)
Example proxy_tick1 :
  tick_gives 10 proxy []
    [("request", [VInt 1; VStr "GET"; VStr "/api/users"]);
     ("request", [VInt 2; VStr "GET"; VStr "/other"])]
    [("pending", [VInt 1])]
    [("forward", [VStr "api"; VInt 1; VStr "GET"; VStr "/api/users"])] = true.
Proof. vm_compute. reflexivity. Qed.

(** Tick 2: the upstream replies; the client gets its response and the pending
    entry is dropped. *)
Example proxy_tick2 :
  tick_gives 10 proxy [("pending", [VInt 1])] [("reply", [VInt 1; VInt 200; VStr "ok"])]
    []
    [("response", [VInt 1; VInt 200; VStr "ok"])] = true.
Proof. vm_compute. reflexivity. Qed.

(** Tick 2': the upstream timed out instead. *)
Example proxy_timeout :
  tick_gives 10 proxy [("pending", [VInt 1])] [("timeout", [VInt 1])]
    []
    [("response", [VInt 1; VInt 504; VStr ""])] = true.
Proof. vm_compute. reflexivity. Qed.

(** Both programs inherit [tick_sound] for free, e.g. for the proxy: *)
Corollary proxy_tick_sound : forall fuel st inp st' out,
  db_ok proxy_decls st -> db_ok proxy_decls inp ->
  tick fuel proxy st inp = Some (st', out) ->
  db_ok proxy_decls st' /\ db_ok proxy_decls out.
Proof.
  intros fuel st inp st' out Hst Hinp Ht.
  destruct (tick_sound fuel proxy st inp st' out eq_refl Hst Hinp Ht) as [? [? _]].
  auto.
Qed.
