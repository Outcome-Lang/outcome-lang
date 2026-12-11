(* HTTP/TLS and SSE transport port. curl is a short-lived native transport,
   configured over stdin so credentials never appear in process arguments. *)
open Common
let is_token_char = function
  | '!' | '#' | '$' | '%' | '&' | '\'' | '*' | '+' | '-' | '.' | '^' | '_' | '`' | '|' | '~'
  | '0'..'9' | 'A'..'Z' | 'a'..'z' -> true
  | _ -> false

let check_header (k, v) =
  check (k <> "" && String.for_all is_token_char k) "invalid HTTP header name";
  check (not (String.contains v '\000') && not (String.contains v '\r') && not (String.contains v '\n')) "invalid HTTP header value"

let is_private_ipv4 ip =
  match String.split_on_char '.' ip |> List.map int_of_string_opt with
  | [ Some a; Some b; Some c; Some d ]
    when a >= 0 && a <= 255 && b >= 0 && b <= 255 && c >= 0 && c <= 255 && d >= 0 && d <= 255 ->
      a = 0 || a = 10 || a = 127
      || (a = 169 && b = 254)
      || (a = 172 && b >= 16 && b <= 31)
      || (a = 192 && b = 168)
      || (a = 100 && b >= 64 && b <= 127)
      || a >= 224
  | _ -> false

let is_private_ip ip =
  let s = String.lowercase_ascii ip in
  is_private_ipv4 s || s = "::1" || s = "::"
  || String.starts_with ~prefix:"fc" s || String.starts_with ~prefix:"fd" s
  || String.starts_with ~prefix:"fe8" s || String.starts_with ~prefix:"fe9" s
  || String.starts_with ~prefix:"fea" s || String.starts_with ~prefix:"feb" s
  || String.starts_with ~prefix:"ff" s
  || (String.starts_with ~prefix:"::ffff:" s && is_private_ipv4 (String.sub s 7 (String.length s - 7)))

let parse_host_port authority default_port =
  if String.length authority > 0 && authority.[0] = '[' then
    match String.index_opt authority ']' with
    | None -> invalid_arg "invalid IPv6 endpoint"
    | Some i ->
        let host = String.sub authority 1 (i - 1) in
        let rest = String.sub authority (i + 1) (String.length authority - i - 1) in
        let port =
          if rest = "" then default_port
          else if rest.[0] = ':' then int_of_string (String.sub rest 1 (String.length rest - 1))
          else invalid_arg "invalid endpoint port"
        in
        (host, port)
  else
    match String.rindex_opt authority ':' with
    | Some i ->
        (String.sub authority 0 i, int_of_string (String.sub authority (i + 1) (String.length authority - i - 1)))
    | None -> (authority, default_port)

let endpoint url =
  check (not(String.contains url '\000') && not(String.contains url '\r') && not(String.contains url '\n')) "invalid URL";
  let secure=String.starts_with ~prefix:"https://" url in
  let plain=String.starts_with ~prefix:"http://" url in
  check (secure||plain) "HTTP(S) URL required";
  let start=if secure then 8 else 7 in
  let stop=try String.index_from url start '/' with Not_found->String.length url in
  let authority=String.sub url start (stop-start) in
  check (authority<>"" && not(String.contains authority '@') && not(String.contains url '#')) "invalid endpoint";
  let host, port = parse_host_port authority (if secure then 443 else 80) in
  check (port >= 1 && port <= 65535 && host <> "") "invalid endpoint";
  let allow_private = Sys.getenv_opt "OL_HEADLESS_ALLOW_PRIVATE_NET" = Some "1" in
  if not allow_private then begin
    let lh = String.lowercase_ascii host in
    check (lh <> "localhost" && not (String.ends_with ~suffix:".localhost" lh) && not (is_private_ip lh))
      "private or loopback HTTP endpoint refused";
    let addrs =
      try Unix.getaddrinfo host (string_of_int port) [ Unix.AI_SOCKTYPE Unix.SOCK_STREAM ]
      with _ -> []
    in
    List.iter
      (fun ai ->
        match ai.Unix.ai_addr with
        | Unix.ADDR_INET (a, _) ->
            check (not (is_private_ip (Unix.string_of_inet_addr a))) "private or loopback HTTP endpoint refused"
        | _ -> ())
      addrs
  end

let quoted s =
  check (not(String.contains s '\000') && not(String.contains s '\r') && not(String.contains s '\n')) "invalid HTTP configuration";
  "\""^String.concat "\\\"" (String.split_on_char '"' (String.concat "\\\\" (String.split_on_char '\\' s)))^"\""
let request jobs ~url ?body ?(headers=[]) ?(redirects=false) ~limit ~timeout consume =
  endpoint url;
  List.iter check_header headers;
  let path=match body with None->None|Some s->
    let p=Filename.temp_file "ol-request-" ".json" in write_file p s;Some p in
  let c=Process.spawn ~cwd:"/tmp" ~timeout:(float timeout) [|"curl";"--config";"-"|] in
  protect (fun()->
    let wire=ref 0 and tail=ref "" in
    c.Process.consume <- (fun chunk->
      let all= !tail^chunk in let n=max 0 (String.length all-4) in
      tail:=String.sub all n (String.length all-n);
      if n>0 then (wire:= !wire+n;check(!wire<=limit) "HTTP response byte cap";consume(String.sub all 0 n)));
    let cfg=["silent";"show-error";"no-buffer";"globoff";"write-out = \"\\n%{http_code}\"";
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

