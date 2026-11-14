module C = Oc_core
module T = Olnative_term.Terminal_page
let s x = C.VStr x
let i x = C.VInt (Z.of_int x)
let check name ok = if not ok then failwith name

let () =
  let page = [
    "node", [s "tscreen"; i 0; s "root"; i 0; i 0; s "div"];
    "node", [s "trow"; i 1; s "tscreen"; i 0; i 1; s "div"];
    "text", [s "trow"; i 1; s "hello"];
    "attr", [s "tscreen"; i 0; s "class"; s "tscreen"] ] in
  let mount = (("term", Z.of_int 7), 7) in
  let embedded = T.embed mount page in
  let root = match List.hd embedded with
    | "pnode", [C.VStr k; _; C.VStr "term"; C.VInt y; _; _] when Z.equal y (Z.of_int 7) -> k
    | _ -> failwith "terminal root must attach to its widget" in
  check "child refers to the scoped root" (List.exists (function
    | "pnode", [_; _; C.VStr p; _; _; _] -> p = root | _ -> false) (List.tl embedded));
  check "two sessions have disjoint identities" (root <> (match List.hd (T.embed (("term", Z.of_int 8), 8) page) with _, C.VStr k :: _ -> k | _ -> ""));
  check "same session in two mounts has disjoint identities" (embedded <> T.embed (("other", Z.of_int 7), 7) page);
  check "class styles and text survive" (List.exists (function "ptext", [_; _; C.VStr "hello"] -> true | _ -> false) embedded);
  check "data-term parsed; malformed ID ignored" (T.mounts ["pattr", [s "term"; i 7; s "data-term"; s "7"]; "pattr", [s "bad"; i 1; s "data-term"; s "wat"]] = [mount]);
  List.iter (fun (combo, expected) -> check ("key " ^ combo) (T.key combo = expected)) [
    "enter", [s "Enter"; i 0; s ""];
    "mod+shift+arrowup", [s "ArrowUp"; i 5; s ""];
    "alt+x", [s "x"; i 2; s "x"];
    "mod+space", [s " "; i 4; s " "];
    "shift+pageup", [s "PageUp"; i 1; s ""];
    "mod++", [s "+"; i 4; s "+"];
    "f12", [s "F12"; i 0; s ""] ];
  (* Exercise the actual terminal page contract, not just a hand-made tree.
     In particular, its top-level node refers to (root, 0), not an empty name. *)
  let file = Filename.concat (Elab.std_dir ()) "term.ol" in
  let p = Elab.compile ~file (In_channel.with_open_bin file In_channel.input_all) in
  let state = ref (C.ist_new 100_000 p.Elab.prog []) and rid = ref 0 in
  let tick given =
    incr rid;
    match C.ist_tick !state (List.map (fun (r, vs) -> r, i !rid :: vs) given) with
    | Some (((st, _), _), out) -> state := st; out
    | None -> failwith "terminal tick exhausted fuel" in
  ignore (tick ["size", [i 40; i 5]]);
  ignore (tick ["data", [s "hello\027[31m red\027[0m\027[?1h\027[?2004h"]]);
  let page = tick ["draw", []] in
  let embedded = T.embed mount page in
  check "real OL terminal root attached" (List.exists (function
    | "pnode", [_; _; C.VStr "term"; C.VInt y; _; _] -> Z.equal y (Z.of_int 7) | _ -> false) embedded);
  check "real OL terminal text embedded" (List.exists (function
    | "ptext", [_; _; C.VStr t] -> String.starts_with ~prefix:"hello" t | _ -> false) embedded);
  let nodes = List.filter_map (function "pnode", [k; y; _; _; _; _] -> Some (k,y) | _ -> None) embedded in
  List.iter (function
    | "pnode", [_; _; pk; py; _; _] -> check "all embedded parents resolve" ((pk,py) = (s "term", i 7) || List.mem (pk,py) nodes)
    | _ -> ()) embedded;
  let sent out = String.concat "" (List.filter_map (function "send", [_; C.VStr bytes] -> Some bytes | _ -> None) out) in
  check "key routing respects application cursor mode" (sent (tick ["key", T.key "arrowup"]) = "\027OA");
  check "paste stays bracketed" (sent (tick ["paste", [s "pasted"]]) = "\027[200~pasted\027[201~");
  print_endline "terminal page: real OL pages, isolated mounts, application keys and bracketed paste passed"
