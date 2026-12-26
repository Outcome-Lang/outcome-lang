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

(* A sandboxed program's own markup: what would leave this server without a
   click is refused, however it is spelled, and what cannot is not. *)
let markup () =
  let html = "text/html" and xml = "application/xhtml+xml" in
  let refused ct body = require (Result.is_error (Server.sandbox_type ct body)) ("sent: " ^ ct ^ " " ^ body) in
  let sent ?(as_ = "text/html; charset=utf-8") ct body =
    match Server.sandbox_type ct body with
    | Ok t -> require (t = as_) (Printf.sprintf "%s sent as %s" ct t)
    | Error why -> failwith (Printf.sprintf "refused (%s): %s" (String.trim why) body)
  in
  List.iter (refused html)
    [ "<meta http-equiv=refresh content='0;url=https://x.example'>"; "<META\nHTTP-EQUIV = \"Refresh\" content=0>";
      "<meta/http-equiv='&#114;efresh'>"; "<p title='<'><meta content='>' http-equiv=refresh>";
      "<!-- > --><meta http-equiv=refresh>"; "<meta =x http-equiv=refresh>"; "<meta http-equiv=refresh"; "<svg><meta http-equiv='refresh'/>";
      "<link rel=preconnect href=//x.example>"; "<link rel=dns-prefetch href='https://x.example'>";
      "<LINK href='/ok' rel=preconnect HREF=//x.example>"; "<link href='&#47;/x.example'>"; "<link href='/\t/x.example'>";
      "<link href='\\\\x.example'>"; "<iframe srcdoc='&lt;meta http-equiv=refresh>'>"; "<iframe\012SRCDOC=x>"; "\xff<p>" ];
  List.iter (sent html)
    [ ""; "<p>http-equiv=refresh</p>"; "&lt;meta http-equiv=refresh&gt;"; "<meta charset=utf-8><meta name=viewport content='x'>";
      "<meta http-equiv='Content-Type' content='text/html'>"; "<link rel=stylesheet href='/style.css?a=1&b=2'>";
      "<link rel=icon href=icon.png>"; "<a href='https://x.example/?q=1'>out</a>"; "1 < 2 && a<b"; "<p title='srcdoc='>caf\xc3\xa9" ];
  List.iter (refused xml)
    [ "<h:meta http-equiv='refresh'/>"; "<h:link rel='preconnect' href='//x.example'/>"; "<!DOCTYPE a [<!ENTITY e '&#60;meta/>'>]><a>&e;</a>";
      "<?xml-stylesheet type='text/xsl' href='/x'?><a/>" ];
  sent ~as_:"image/svg+xml; charset=utf-8" "image/svg+xml" "<svg xmlns='http://www.w3.org/2000/svg'><a href='/x'/></svg>";
  (* types a browser may read as another, or as several documents *)
  List.iter (fun ct -> refused ct "x")
    [ "text/plain, text/html"; "text/html x"; "html"; ""; "multipart/x-mixed-replace; boundary=b"; "message/rfc822"; "text/javascript"; "application/ecmascript; charset=x" ];
  sent "Text/HTML; charset=utf-7" "+ADw-";
  sent ~as_:"text/plain" "text/plain" "<meta http-equiv=refresh>";
  sent ~as_:"application/json; charset=utf-8" "application/json; charset=utf-8" "{}";
  (* reading it costs its length, whatever it is *)
  let t0 = Sys.time () in
  let many = String.concat "" (List.init 300_000 (fun _ -> "<a ")) in
  ignore (Server.sandbox_type html many);
  ignore (Server.sandbox_type html (String.concat "" (List.init 300_000 (fun _ -> "<a x='"))));
  let nested = Sys.time () -. t0 in
  let t0 = Sys.time () in
  sent html (String.concat "" (List.init 300_000 (fun _ -> "<p class='a'>x</p>")));
  require (nested < 1. +. (10. *. (Sys.time () -. t0))) "tags inside tags"

(* the headers a sandboxed program may add, and those any other may *)
let headers () =
  let ok n v = Result.is_ok (Server.program_header n v) in
  Elab.sandbox := true;
  require (ok "Set-Cookie" "sid=domain; Path=/; HttpOnly") "a cookie";
  require (not (ok "Set-Cookie" "sid=1; Path=/; DOMAIN = example.org")) "a sandboxed cookie for a whole domain";
  require (not (ok "Content-Security-Policy" "default-src *")) "a sandboxed program's own policy";
  Elab.sandbox := false;
  require (ok "Set-Cookie" "sid=1; Domain=example.org") "a cookie for a domain";
  require (ok "Content-Security-Policy" "default-src 'self'") "a program's own policy";
  require (not (ok "X-Content-Type-Options" "x")) "nosniff"

(* The net port's script, when ol has to bring its own: in a directory that was
   not there before, only this user's, and gone when the process is. *)
let port_script () =
  let tmp = Filename.temp_file "ol_script" "" in
  Sys.remove tmp;
  Unix.mkdir tmp 0o700;
  let saved = Filename.get_temp_dir_name () in
  Filename.set_temp_dir_name tmp;
  (* what another user could have put there first *)
  let digest = String.sub (Digest.to_hex (Digest.string Olnet_py.text)) 0 12 in
  let planted = Filename.concat tmp ("ol-ports-" ^ Olart.version ^ "-" ^ digest) in
  Unix.mkdir planted 0o700;
  let write path text = let oc = open_out_bin path in output_string oc text; close_out oc in
  let read path = let ic = open_in_bin path in let s = really_input_string ic (in_channel_length ic) in close_in ic; s in
  write (Filename.concat planted "olnet.py") "planted";
  let check path =
    require (read path = Olnet_py.text) "the net port's script is not ol's own";
    if not Sys.win32 then
      require ((Unix.stat (Filename.dirname path)).Unix.st_perm = 0o700 && (Unix.stat path).Unix.st_perm land 0o077 = 0)
        "others can read or change the net port's script"
  in
  if not Sys.win32 then begin
    let name = Filename.concat tmp "name" in
    (match Unix.fork () with
     | 0 ->
         let path = Ol_assets.write_embedded_olnet () in
         (try check path; write name path; exit 0 with Failure e -> prerr_endline e; Unix._exit 1)
     | pid -> require (snd (Unix.waitpid [] pid) = Unix.WEXITED 0) "the net port's script in a process of its own");
    require (not (Sys.file_exists (Filename.dirname (read name)))) "the net port's script stayed after its process";
    Sys.remove name
  end;
  let path = Ol_assets.write_embedded_olnet () in
  check path;
  require (Ol_assets.write_embedded_olnet () = path) "a second script in one process";
  Sys.remove path;
  Unix.rmdir (Filename.dirname path);
  Sys.remove (Filename.concat planted "olnet.py");
  Unix.rmdir planted;
  Unix.rmdir tmp;
  Filename.set_temp_dir_name saved

(* Who a connection counts for *)
let addresses () =
  let key a = Ol_platform.addr_key (Unix.ADDR_INET (Unix.inet_addr_of_string a, 1)) in
  require (key "192.0.2.1" <> key "192.0.2.2") "two IPv4 addresses";
  require (key "192.0.2.1" = key "::ffff:192.0.2.1") "an IPv4 address over an IPv6 socket";
  require (key "::ffff:192.0.2.1" <> key "::ffff:192.0.2.2") "two IPv4 addresses over an IPv6 socket";
  require (key "2001:db8:1:2::1" = key "2001:db8:1:2:ffff::9") "two addresses of one IPv6 network";
  require (key "2001:db8:1:2::1" <> key "2001:db8:1:3::1") "two IPv6 networks"

let () =
  secrets ();
  fields ();
  markup ();
  headers ();
  port_script ();
  addresses ();
  print_endline "server: the net port's secrets, script and messages, whom a connection counts for, and a sandboxed program's pages, types and headers"
