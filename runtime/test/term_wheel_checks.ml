(* The wheel in std/term.ol, on the verified core: a program that asked for
   the mouse gets the mouse's wheel (and no keys); on the alternate screen
   the up and down keys go only to a program that asked for them (?1007);
   on the normal screen the wheel scrolls the view, and sends nothing. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("term wheel: " ^ m); exit 1) fmt

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let file = Filename.concat (Elab.std_dir ()) "term.ol"
let p = Elab.compile ~file (read_file file)
let vint i = C.VInt (Zint.z_of_int i)

(* the program after the given output, then one wheel at (col, row): what it sends, and how far it scrolled *)
let wheel ?(output = "") lines col row =
  let st = ref (C.add_facts [] []) and rid = ref 0 in
  let tick inputs =
    incr rid;
    match C.tick 100_000 p.Elab.prog !st (List.map (fun (n, vs) -> (n, vint !rid :: vs)) inputs) with
    | Some (s, out) -> st := s; out
    | None -> fail "a tick ran out of fuel"
  in
  ignore (tick [ ("size", [ vint 80; vint 24 ]) ]);
  ignore (tick [ ("data", [ C.VStr (String.concat "" (List.init 40 (fun i -> Printf.sprintf "line %d\r\n" i))) ]) ]);
  if output <> "" then ignore (tick [ ("data", [ C.VStr output ]) ]);
  let out = tick [ ("wheel", [ vint lines; vint col; vint row ]) ] in
  let sent = String.concat "" (List.filter_map (function "send", [ _; C.VStr b ] -> Some b | _ -> None) out) in
  let off = List.find_map (function "voff", [ C.VInt n ] -> Some (Z.to_int n) | _ -> None) !st in
  (sent, Option.value off ~default:0)

let esc = "\027"
let show s = String.concat "" (List.map (fun c -> if c = '\027' then "\\e" else String.make 1 c) (List.of_seq (String.to_seq s)))

let () =
  (match wheel 3 0 0 with
   | "", 3 -> ()
   | s, off -> fail "the normal screen: sent %S, scrolled %d (want nothing sent, 3 lines up)" (show s) off);
  (match wheel ~output:(esc ^ "[?1049h") 3 0 0 with
   | "", _ -> ()
   | s, _ -> fail "the alternate screen, nothing asked: sent %S (want nothing)" (show s));
  (match wheel ~output:(esc ^ "[?1049h" ^ esc ^ "[?1007h") 2 0 0 with
   | s, _ when s = esc ^ "[A" ^ esc ^ "[A" -> ()
   | s, _ -> fail "the alternate screen with ?1007: sent %S (want two up keys)" (show s));
  (match wheel ~output:(esc ^ "[?1049h" ^ esc ^ "[?1000h" ^ esc ^ "[?1006h") 2 5 7 with
   | s, _ when s = esc ^ "[<64;6;8M" ^ esc ^ "[<64;6;8M" -> ()
   | s, _ -> fail "the mouse asked for (?1000, ?1006): sent %S (want two wheel-up reports at 6;8)" (show s));
  (match wheel ~output:(esc ^ "[?1000h" ^ esc ^ "[?1006h") (-1) 0 0 with
   | s, 0 when s = esc ^ "[<65;1;1M" -> ()
   | s, off -> fail "the mouse on the normal screen: sent %S, scrolled %d (want one wheel-down report, no scrolling)" (show s) off);
  (match wheel ~output:(esc ^ "[?1049h" ^ esc ^ "[?1002h") 1 2 3 with
   | s, _ when s = esc ^ "[M" ^ String.make 1 (Char.chr 96) ^ String.make 1 (Char.chr 35) ^ String.make 1 (Char.chr 36) -> ()
   | s, _ -> fail "the mouse in the old encoding: sent %S" (show s));
  print_endline
    "term wheel: the mouse's wheel to programs that asked for the mouse, keys only with ?1007, the scrollback otherwise"
