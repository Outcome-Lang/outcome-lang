(* Module instances (use "FILE" as NAME with ...): two instances of one
   module are two copies, each with its own state, over the relations they
   are given; and what a module does not export, a wrong or missing
   parameter, and a module with parameters used without "as" are compile
   errors. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("modules: " ^ m); exit 1) fmt
let z n = C.VInt (Big_int_Z.big_int_of_int n)

let dir = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "ol_modules_%d" (Unix.getpid ()))

let write name text =
  let f = Filename.concat dir name in
  Out_channel.with_open_bin f (fun oc -> output_string oc text);
  f

let counter =
  {|param ev(rid: int).
param step: int = 1.
export total.
state n(c: int)
init n(0).
next n(c + step()) :- n(c), ev(_).
next n(c) :- n(c), not ev(_).
view total(c: int)
total(c) :- n(c).
|}

let compile src = Elab.compile ~file:(write "main.ol" src) src

let rejects what needle src =
  match compile src with
  | _ -> fail "accepted %s" what
  | exception Ast.Error (_, m) ->
      let has s sub =
        let n = String.length sub in
        let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
        go 0
      in
      if not (has m needle) then fail "%s: the message does not say %S: %s" what needle m

let () =
  (try Unix.mkdir dir 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  ignore (write "counter.ol" counter);
  let main =
    {|use "counter.ol" as a with ev = e1.
use "counter.ol" as b with ev = e2, step = 10.
input e1(rid: int)
input e2(rid: int)
output seen(rid: int, x: int, y: int)
seen(rid, x, y) :- e1(rid), a.total(x), b.total(y).
seen(rid, x, y) :- e2(rid), a.total(x), b.total(y).
|}
  in
  let p = try compile main with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  let tick st facts = match C.tick 10_000 p.Elab.prog st facts with Some r -> r | None -> fail "tick failed" in
  let st = C.add_facts p.Elab.init [] in
  let st, _ = tick st [ ("e1", [ z 1 ]) ] in
  let st, _ = tick st [ ("e1", [ z 2 ]) ] in
  let st, _ = tick st [ ("e2", [ z 3 ]) ] in
  let _, out = tick st [ ("e1", [ z 4 ]) ] in
  (match List.filter (fun (r, _) -> r = "seen") out with
   | [ (_, [ _; C.VInt x; C.VInt y ]) ] when Big_int_Z.int_of_big_int x = 2 && Big_int_Z.int_of_big_int y = 10 -> ()
   | o -> fail "two instances should count 2 and 10 before the last tick, got %s" (String.concat " " (List.map Zint.show_fact o)));
  rejects "a name the module does not export" "private"
    "use \"counter.ol\" as a with ev = e1.\ninput e1(rid: int)\noutput o(rid: int, c: int)\no(rid, c) :- e1(rid), a.n(c).\n";
  rejects "a missing parameter" "needs ev"
    "use \"counter.ol\" as a.\ninput e1(rid: int)\n";
  rejects "a parameter with other columns" "must have the columns"
    "use \"counter.ol\" as a with ev = e1.\ninput e1(rid: int, x: str)\n";
  rejects "an unknown parameter" "no parameter"
    "use \"counter.ol\" as a with ev = e1, speed = 2.\ninput e1(rid: int)\n";
  rejects "a module with parameters used without as" "use it as an instance"
    "use \"counter.ol\".\ninput ev(rid: int)\n";
  rejects "two instances with one name" "already an instance"
    "use \"counter.ol\" as a with ev = e1.\nuse \"counter.ol\" as a with ev = e1.\ninput e1(rid: int)\n";
  print_endline "modules: two instances keep their own state; private names, wrong or missing parameters are compile errors"
