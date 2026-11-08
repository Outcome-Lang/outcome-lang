(* OSC 7501 (the Program Status Protocol) in std/term.ol, on the verified
   core: the query is answered (before the device attributes asked after
   it); a report gives status(state, kind, msg, record), msg decoded from
   base64, the last of a key winning; a report with an unknown state, a msg
   that is not base64 or decodes to control characters is dropped. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("term status: " ^ m); exit 1) fmt

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let file = Filename.concat (Elab.std_dir ()) "term.ol"
let p = Elab.compile ~file (read_file file)
let vint i = C.VInt (Zint.z_of_int i)
let esc = "\027"
let st = esc ^ "\\"

(* what one tick of output makes: the replies, and the statuses *)
let feed bytes =
  match C.tick 100_000 p.Elab.prog (C.add_facts [] []) [ ("data", [ vint 1; C.VStr bytes ]) ] with
  | None -> fail "a tick ran out of fuel"
  | Some (_, out) ->
      ( String.concat "" (List.filter_map (function "reply", [ _; C.VStr b ] -> Some b | _ -> None) out),
        List.filter_map
          (function
            | "status", [ _; C.VStr s; C.VStr k; C.VStr m; C.VStr r ] -> Some (s, k, m, r)
            | _ -> None)
          out )

let show s = String.concat "" (List.map (fun c -> if c = '\027' then "\\e" else String.make 1 c) (List.of_seq (String.to_seq s)))
let b64 s =
  let t = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" in
  let n = String.length s and b = Buffer.create 64 in
  let byte i = if i < n then Char.code s.[i] else 0 in
  let rec go i =
    if i < n then begin
      let x = (byte i lsl 16) lor (byte (i + 1) lsl 8) lor byte (i + 2) in
      for k = 0 to 3 do
        Buffer.add_char b (if i + k - 1 < n || k < 2 then t.[(x lsr (18 - 6 * k)) land 63] else '=')
      done;
      go (i + 3)
    end
  in
  go 0;
  Buffer.contents b

let () =
  (match feed (esc ^ "]7501;?" ^ st ^ esc ^ "[c") with
   | r, [] when r = esc ^ "]7501;?" ^ st ^ esc ^ "[?1;2c" -> ()
   | r, _ -> fail "the query: replied %S" (show r));
  let msg = "Claude needs your permission to use Bash" in
  (match feed (esc ^ "]7501;state=blocked:kind=permission:app=claude:msg=" ^ b64 msg ^ st) with
   | _, [ ("blocked", "permission", m, "") ] when m = msg -> ()
   | _, l -> fail "a blocked report: %d statuses" (List.length l));
  (* BEL ends it too; unpadded base64; the last state wins; a record's id *)
  (match feed (esc ^ "]7501;state=idle:state=done:id=sub/1:msg=" ^ String.concat "" (String.split_on_char '=' (b64 "ok")) ^ "\007") with
   | _, [ ("done", "", "ok", "sub/1") ] -> ()
   | _, l -> fail "a done report with an id: %d statuses" (List.length l));
  (match feed (esc ^ "]7501;state=working" ^ st) with
   | _, [ ("working", "", "", "") ] -> ()
   | _, l -> fail "a working report: %d statuses" (List.length l));
  List.iter
    (fun (what, bytes) ->
      match feed bytes with
      | _, [] -> ()
      | _, _ -> fail "%s was not dropped" what)
    [ ("an unknown state", esc ^ "]7501;state=sleeping" ^ st);
      ("no state", esc ^ "]7501;kind=permission" ^ st);
      ("a msg that is not base64", esc ^ "]7501;state=done:msg=!!!" ^ st);
      ("a msg with a newline", esc ^ "]7501;state=done:msg=" ^ b64 "two\nlines" ^ st) ];
  print_endline "term status: OSC 7501 queries answered, reports decoded, bad ones dropped"
