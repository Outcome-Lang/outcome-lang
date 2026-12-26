(* A few lines can stand for more code than a machine holds: types, fns, lets, nots and
   page parts are written out where they are used. Each such program gets an error that
   says so, or compiles without writing it out, and soon. *)

module C = Oc_core

let now = ref ""
let fail fmt = Printf.ksprintf (fun m -> print_endline ("expansion: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let within what f =
  now := what;
  ignore (Unix.alarm 60);
  let r = f () in
  ignore (Unix.alarm 0);
  r

let refused what text needle =
  within what (fun () ->
      match Elab.compile ~file:"l.ol" text with
      | _ -> fail "%s: compiles" what
      | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: the error does not say %S:\n%s" what needle m)

let compiles what text =
  within what (fun () -> try Elab.compile ~file:"l.ol" text with Ast.Error (p, m) -> fail "%s: %s: %s" what (Ast.show_pos p) m)

let http = "input request(rid: int, method: str, path: str)\noutput response(rid: int, status: int, ctype: str, body: str)\n"
let up_to n f = String.concat "" (List.init n (fun i -> f (i + 1)))
let answer body = Printf.sprintf "response(rid, 200, \"text/plain\", %s) :- request(rid, _, p).\n" body
let state t = Printf.sprintf "state x(v: %s)\nnext x(v) :- x(v).\n" t
let times n s = String.concat "" (List.init n (fun _ -> s))

(* let b1 = p ++ p in let b2 = b1 ++ b1 in ... *)
let doubled n = "let b0 = p in " ^ up_to n (fun i -> Printf.sprintf "let b%d = b%d ++ b%d in " i (i - 1) (i - 1)) ^ Printf.sprintf "b%d" n

let () =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> fail "%s: no answer after 60 seconds" !now));
  (* types *)
  let parts = "with the types it names written out" in
  refused "a type of itself" ("type a = list<b>.\ntype b = (b, int).\n" ^ state "a") "contains itself";
  refused "newtypes of each other" ("newtype A = (B, int).\nnewtype B = (A, int).\n" ^ state "A") "the type A contains itself (A -> B -> A)";
  refused "an enum of itself" ("enum t = Leaf | Node(l: t, r: t).\n" ^ state "t") "the type t contains itself";
  refused "types that double" ("type t0 = (int, int).\n" ^ up_to 40 (fun i -> Printf.sprintf "type t%d = (t%d, t%d).\n" i (i - 1) (i - 1)) ^ state "t40") parts;
  refused "newtypes that double" ("newtype N0 = (int, int).\n" ^ up_to 40 (fun i -> Printf.sprintf "newtype N%d = (N%d, N%d).\n" i (i - 1) (i - 1)) ^ state "N40") parts;
  refused "enums that double"
    ("enum t0 = A0(x: int) | B0.\n" ^ up_to 40 (fun i -> Printf.sprintf "enum t%d = A%d(x: t%d, y: t%d) | B%d.\n" i i (i - 1) (i - 1) i) ^ state "t40")
    parts;
  ignore (compiles "types used many times" ("type p = (x: int, y: int).\nenum shape = Dot(at: p) | Line(a: p, b: p) | No.\n" ^ state "(list<shape>, list<shape>, option<shape>)"));
  print_endline "expansion: a type that contains itself, or has too many parts written out, is a compile error";
  (* expressions *)
  let nodes = "expression nodes" in
  refused "fns that call another twice"
    ("fn f0(x: str) = x ++ x.\n" ^ up_to 40 (fun i -> Printf.sprintf "fn f%d(x: str) = f%d(x) ++ f%d(x).\n" i (i - 1) (i - 1)) ^ http ^ answer "f40(p)")
    nodes;
  refused "a result used twice at each level"
    (http ^ answer (times 24 "match int(" ^ "p" ^ times 24 ") with some(n) => show(n) | none => \"\"")) nodes;
  refused "a record changed again and again"
    ("type r = (a: int, b: int).\nfn g(x: int) = let v = (a: x, b: x) in (" ^ times 30 "(" ^ "v" ^ times 30 " with (a: 1))" ^ ").a.\n" ^ http ^ answer "show(g(rid))")
    nodes;
  let long_bound what text =
    let p = compiles what text in
    within what (fun () ->
        if not (List.exists (fun (r, _) -> match Bounds.rule r with _ -> false | exception Bounds.Too_long -> true) p.Elab.rules_at) then
          fail "%s: every rule's bound was written out" what)
  in
  long_bound "lets that double" (http ^ answer (doubled 40));
  long_bound "= names that double"
    (http ^ "response(rid, 200, \"text/plain\", b40) :- request(rid, _, b0)" ^ up_to 40 (fun i -> Printf.sprintf ", b%d = b%d ++ b%d" i (i - 1) (i - 1)) ^ ".\n");
  refused "a property over lets that double"
    (http ^ "view a(rid: int, s: str)\na(rid, p) :- request(rid, _, p).\nalways a(rid, p) => len(" ^ doubled 40 ^ ") >= 0.\n")
    "this property comes to more than";
  refused "a constant that doubles" ("fn big() = let p = \"0123456789\" in " ^ doubled 45 ^ ".\nstate x(v: str)\ninit x(big()).\nnext x(v) :- x(v).\n") "this constant does not evaluate";
  print_endline "expansion: fns, lets and = names that double at each level are an error, or are not written out";
  (* views and pages *)
  let level = "not (a(_), (a(1) || b(1)), (a(2) || b(2)), (a(3) || b(3)), (a(4) || b(4)), " in
  refused "nots of groups inside each other"
    (http ^ "input a(x: int)\ninput b(x: int)\nresponse(rid, 200, \"text/plain\", \"ok\") :- request(rid, _, _), " ^ times 8 level ^ "a(9)" ^ times 8 ")" ^ ".\n")
    "name parts of it as views";
  refused "parts that use another twice"
    ("part x-p0(n: int) { <b>{show(n)}</b> }\n" ^ up_to 30 (fun i -> Printf.sprintf "part x-p%d(n: int) { <x-p%d n={n}/><x-p%d n={n}/> }\n" i (i - 1) (i - 1))
     ^ "page { <div><x-p30 n={1}/></div> }\n")
    "the page uses its parts more than";
  refused "a part number that is no number" (http ^ answer "(p, p).99999999999999999999") "there is no part .99999999999999999999";
  print_endline "expansion: nots of groups and page parts that double at each level are an error"
