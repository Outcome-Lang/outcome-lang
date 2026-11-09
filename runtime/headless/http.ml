(* HTTP/TLS and SSE transport port. curl is a short-lived native transport,
   configured over stdin so credentials never appear in process arguments. *)
open Common
let endpoint url =
  check (not(String.contains url '\000') && not(String.contains url '\r') && not(String.contains url '\n')) "invalid URL";
  let secure=String.starts_with ~prefix:"https://" url in
  let plain=String.starts_with ~prefix:"http://" url in
  check (secure||plain) "HTTP(S) URL required";
  let start=if secure then 8 else 7 in
  let stop=try String.index_from url start '/' with Not_found->String.length url in
  let authority=String.sub url start (stop-start) in
  check (authority<>"" && not(String.contains authority '@') && not(String.contains url '#')) "invalid endpoint"
let quoted s =
  check (not(String.contains s '\000') && not(String.contains s '\r') && not(String.contains s '\n')) "invalid HTTP configuration";
  "\""^String.concat "\\\"" (String.split_on_char '"' (String.concat "\\\\" (String.split_on_char '\\' s)))^"\""
let request jobs ~url ?body ?(headers=[]) ?(redirects=false) ~limit ~timeout consume =
  endpoint url;
  let path=match body with None->None|Some s->
    let p=Filename.temp_file "ol-request-" ".json" in write_file p s;Some p in
  let c=Process.spawn ~cwd:"/tmp" ~timeout:(float timeout) [|"curl";"--config";"-"|] in
  protect (fun()->
    let wire=ref 0 and tail=ref "" in
    c.Process.consume <- (fun chunk->
      let all= !tail^chunk in let n=max 0 (String.length all-4) in
      tail:=String.sub all n (String.length all-n);
      if n>0 then (wire:= !wire+n;check(!wire<=limit) "HTTP response byte cap";consume(String.sub all 0 n)));
    let cfg=["silent";"show-error";"no-buffer";"write-out = \"\\n%{http_code}\"";
             "proto = \"=http,https\"";"proto-redir = \"=http,https\"";
             "connect-timeout = 10";"max-time = "^string_of_int timeout;"url = "^quoted url]
      @ (if redirects then ["location";"max-redirs = 5"] else [])
      @ List.map(fun(k,v)->"header = "^quoted(k^": "^v)) headers
      @ (match path with None->[]|Some p->["request = \"POST\"";"data-binary = "^quoted("@"^p)]) in
    Process.write jobs c (String.concat "\n" cfg^"\n");Process.close_input c;
    Process.wait jobs c;
    check (not c.timed_out) "HTTP timeout";
    check (c.exit=Some 0) "native HTTP transport failed";
    check(String.length !tail=4 && (!tail).[0]='\n') "missing HTTP status";
    let status=int_of_string(String.sub !tail 1 3) in
    check(status>=200 && status<300) ("HTTP "^string_of_int status);status
  ) (fun()->Process.stop c;Option.iter(fun p->try Unix.unlink p with _->()) path)

