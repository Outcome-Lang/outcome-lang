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
  (* One name, one meaning. A function the program and a module both declare is one
     function only when they say the same; the first used to win, so the program below
     was proved to grant to admins only, with the module's idea of an admin. *)
  let grants =
    {|input header(rid: int, name: str, value: str)
view grant(rid: int, u: str)
grant(rid, u) :- header(rid, "x-user", u), is_admin(u).
always grant(rid, u) => is_admin(u).
|}
  in
  ignore (write "helpers.ol" "fn is_admin(u: str) = true.\n");
  rejects "a function with another body in a module" "helpers.ol:1:1"
    ("use \"helpers.ol\".\nfn is_admin(u: str) = u == \"root\".\n" ^ grants);
  rejects "a function with other parameters in a module" "fn is_admin is declared twice"
    ("use \"helpers.ol\".\nfn is_admin(u: str, v: str) = u == v.\n" ^ grants);
  rejects "two functions of one name in one file" "fn is_admin is declared twice"
    ("fn is_admin(u: str) = u == \"root\".\nfn is_admin(u: str) = true.\n" ^ grants);
  (* written differently, but the same *)
  ignore (write "same.ol" "enum r = Yes | No.\nfn is_admin(u: str) =\n   (u ==\n  \"root\").\nfn say(x: option<int>) = match x with\n none => 0 | some(y) => y.\n");
  (match
     compile
       ("use \"same.ol\".\nfn is_admin(u: str) = u == \"root\".\nfn say(x: option<int>) = match x with none => 0 | some(y) => y.\n" ^ grants)
   with
   | _ -> ()
   | exception Ast.Error (_, m) -> fail "the same function in a program and its module: %s" m);
  (* the other declarations of which only one can hold *)
  let two what a b =
    ignore (write "other.ol" b);
    rejects what "is declared twice, and the two differ" ("use \"other.ol\".\n" ^ a)
  in
  let note = "input ev(rid: int, id: int)\nstate note(id: int, who: str)\nkey note(id).\nkeep note.\n" in
  two "two externs of one name" "extern h = \"python3 a.py\".\n" "extern h = \"python3 b.py\".\n";
  two "an output with two ports"
    "extern a = \"a\".\nextern b = \"b\".\noutput o(rid: int, x: int) to a\n" "output o(rid: int, x: int) to b\n";
  two "two types of one name" "type t = int.\n" "type t = str.\n";
  two "two limits" (note ^ "limit note 10.\n") "limit note 1000.\n";
  two "two prefers"
    (note ^ "update note(i, \"x\") :- ev(_, i).\ndelete note(i, _) :- ev(_, i).\nprefer delete note.\n") "prefer update note.\n";
  two "one relation shared with two sets of viewers"
    (note ^ "from client hi(x: int).\nstate v(conn: int, who: str)\nstate w(conn: int, who: str)\nshare note to v by who.\n")
    "share note to w by who.\n";
  two "a relation with other columns" note "state note(id: int, who: int)\n";
  rejects "a function with a built-in's name" "is a built-in function" "fn safe_div(a: int, b: int) = a.\n";
  rejects "a function with a case's name" "already a type or a case" "enum role = Admin(x: str) | User.\nfn Admin(x: str) = x == \"root\".\n";
  (* a file an instance uses is part of its copy: the next instance, and the program,
     neither lose it nor give it their own functions *)
  ignore (write "util.ol" "fn next_of(n: int) = n + 1.\n");
  ignore (write "steps.ol" "use \"util.ol\".\nparam ev(rid: int).\nexport up.\nview up(rid: int, n: int)\nup(rid, next_of(rid)) :- ev(rid).\n");
  let p =
    try
      compile
        "use \"steps.ol\" as a with ev = e1.\nuse \"steps.ol\" as b with ev = e1.\ninput e1(rid: int)\n\
         fn next_of(n: int) = n + 1000.\noutput o(rid: int, x: int, y: int)\no(rid, x, y) :- a.up(rid, x), b.up(rid, y).\n"
    with Ast.Error (pos, m) -> fail "two instances of a module that uses a file: %s: %s" (Ast.show_pos pos) m
  in
  (match C.tick 1000 p.Elab.prog [] [ ("e1", [ z 1 ]) ] with
   | Some (_, out) when List.mem ("o", [ z 1; z 2; z 2 ]) out -> ()
   | Some (_, out) -> fail "each instance should have its own next_of, got %s" (String.concat " " (List.map Zint.show_fact out))
   | None -> fail "tick failed");
  (* a module's value parameter is read with (): bare, it would match any role *)
  ignore (write "guard.ol" "param who(rid: int, role: str).\nparam admin: str = \"admin\".\nexport ok.\nview ok(rid: int)\nok(rid) :- who(rid, admin).\n");
  rejects "a value parameter as a column" "write admin() for its value"
    "use \"guard.ol\" as g with who = asks.\ninput asks(rid: int, role: str)\noutput o(rid: int)\no(rid) :- g.ok(rid).\n";
  print_endline "modules: two declarations of one name that differ are an error; an instance's files are its own";
  print_endline "modules: two instances keep their own state; private names, wrong or missing parameters are compile errors"
