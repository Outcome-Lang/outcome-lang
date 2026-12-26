(* Parts of the server that a request cannot reach alone: see
   server_guards/guards.py for what clients, handlers and files can do. *)
open Olc

let require b m = if not b then failwith m

let net_program host =
  Elab.compile ~file:"server_checks.ol"
    (Printf.sprintf
       {|
input request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
to net ask(id: int)
  post "https://%s/ask"
  header "Authorization" = "Bearer " ++ secret NET_KEY ++ secret NET_OTHER
  id from request.rid[path = "/"]
  when request[path = "/"].
ask(rid, rid) :- request(rid, _, "/").
response(rid, 200, "text/plain", "sent") :- request(rid, _, _).
|}
       host)

(* A secret the operator gave for one host reaches the net port only if every
   contract sends it there, even if the compiler had let one through. *)
let secrets () =
  let p = net_program "Api.Example:8443" in
  let with_grants g = Elab.secret_grants := Some g; Server.net_secrets p in
  require (with_grants [] = [ "NET_KEY"; "NET_OTHER" ]) "secrets a contract names";
  require (with_grants [ ("NET_KEY", "API.example:8443") ] = [ "NET_KEY"; "NET_OTHER" ]) "a secret given for the contract's host";
  require (with_grants [ ("NET_KEY", "other.example") ] = [ "NET_OTHER" ]) "a secret given for another host";
  Elab.secret_grants := None

(* where a message's fields end: the net port repeats a request's *)
let fields () =
  let text = "ask_reply 12 5:a b c t -7 200 2:ok" in
  let at k = Server.skip_fields text 9 k in
  require (at 0 = Some 9 && at 1 = Some 12 && at 2 = Some 20 && at 3 = Some 22 && at 4 = Some 25) "fields skipped";
  require (at 7 = None && Server.skip_fields "a 9:short" 1 1 = None) "fields that are not there"

let () =
  secrets ();
  fields ();
  print_endline "server: secrets for the net port and its messages' fields"
