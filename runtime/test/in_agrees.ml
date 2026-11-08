(* x in e (Rules.LIn): one solution per element of a list. On random
   texts, the facts a program makes from each line (lines, enumerate, a
   tuple taken apart) are exactly the lines and their numbers; elements of
   a list of ints filter and add up as a direct computation does; and what
   x in e may not do is a compile error. *)

module C = Oc_core

let src =
  {|use "std/text.ol".
input ev(rid: int)
state scanned(path: str, out: str)
output line(rid: int, path: str, k: int, text: str)
output word(rid: int, w: str)
output big(rid: int, n: int)
output total(rid: int, t: int)
line(rid, p, k, x) :- ev(rid), scanned(p, out), (k, x) in enumerate(lines(out)).
word(rid, x) :- ev(rid), scanned(_, out), x in lines(out), x != "".
state nums(ns: list<int>)
big(rid, n) :- ev(rid), nums(ns), n in ns, n > 5.
total(rid, sum(n)) :- ev(rid), nums(ns), (i, n) in enumerate(ns).
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let str s = C.VStr s
let fail fmt = Printf.ksprintf (fun m -> print_endline ("in: " ^ m); exit 1) fmt

(* the lines of s, the way std/text.ol's lines(s) means them *)
let lines s =
  if s = "" then []
  else
    let ls = String.split_on_char '\n' s in
    if String.length s > 0 && s.[String.length s - 1] = '\n' then List.filteri (fun i _ -> i < List.length ls - 1) ls else ls

let rec vlist = function [] -> C.VNil | x :: r -> C.VCons (z x, vlist r)

let () =
  let p = try Elab.compile ~file:"in.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  Random.init 5;
  for round = 1 to 300 do
    let text () = String.init (Random.int 14) (fun _ -> match Random.int 4 with 0 -> '\n' | 1 -> 'a' | 2 -> 'b' | _ -> ' ') in
    let files = List.init (Random.int 3) (fun i -> (Printf.sprintf "f%d" i, text ())) in
    let ns = List.init (Random.int 8) (fun _ -> Random.int 10) in
    let state = C.norm (("nums", [ vlist ns ]) :: List.map (fun (f, t) -> ("scanned", [ str f; str t ])) files) in
    let outs = match C.tick 100_000 p.Elab.prog state [ ("ev", [ z 1 ]) ] with Some (_, o) -> o | None -> fail "tick failed" in
    let got r = List.sort_uniq compare (List.filter_map (fun (r', vs) -> if r' = r then Some (List.tl vs) else None) outs) in
    let want r l =
      let l = List.sort_uniq compare l in
      if got r <> l then
        fail "round %d, %s: got %s, want %s" round r
          (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) (got r)))
          (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) l))
    in
    want "line" (List.concat_map (fun (f, t) -> List.mapi (fun k x -> [ str f; z k; str x ]) (lines t)) files);
    want "word" (List.concat_map (fun (_, t) -> List.filter_map (fun x -> if x = "" then None else Some [ str x ]) (lines t)) files);
    want "big" (List.filter_map (fun n -> if n > 5 then Some [ z n ] else None) ns);
    (* each element counts once, also equal ones: their positions differ *)
    want "total" (if ns = [] then [] else [ [ z (List.fold_left ( + ) 0 ns) ] ])
  done;
  let rejects what src =
    match Elab.compile ~file:"bad.ol" src with
    | _ -> fail "accepted %s" what
    | exception Ast.Error _ -> ()
  in
  rejects "x in e of something that is not a list" "input ev(rid: int)\noutput o(rid: int, x: int)\no(rid, x) :- ev(rid), x in rid.\n";
  rejects "x in e naming a bound variable" "input ev(rid: int)\nstate l(xs: list<int>)\noutput o(rid: int)\no(rid) :- ev(rid), l(xs), rid in xs.\n";
  rejects "a tuple pattern of the wrong size" "input ev(rid: int)\nstate l(xs: list<int>)\noutput o(rid: int, a: int)\no(rid, a) :- ev(rid), l(xs), (a, b) in xs.\n";
  (* recursion through x in e makes values, so it is rejected like x = e + 1 *)
  rejects "recursion through x in e"
    "input ev(rid: int)\nview n(x: int)\nn(0) :- ev(_).\nn(y) :- n(x), y in [x + 1].\n";
  (* keys: a position in enumerate determines its element (Static.same_pos_hyps),
     so two solutions with the same position in the same list have the same
     element; an element of any other list is still unknown *)
  let keyed =
    {|use "std/text.ol".
input tick(rid: int)
state scanned(project: int, out: str)
key scanned().
state repo(id: int, project: int, path: str)
view new_repo(id: int, project: int, path: str)
new_repo(rid * 100 + k, p, x) :- scanned(p, out), (k, x) in enumerate(lines(out)), k >= 0, k < 100, tick(rid), rid > 0, x != "", not repo(rid * 100 + k, _, _).
key new_repo(id).
|}
  in
  (match Elab.compile ~file:"keyed.ol" keyed with
   | _ -> ()
   | exception Ast.Error (pos, m) -> fail "the key of a position in enumerate is not proved: %s: %s" (Ast.show_pos pos) m);
  (* the same, with the parts of a pair element, in two rules *)
  (match
     Elab.compile ~file:"keyed2.ol"
       {|input ev(rid: int)
state rows(xs: list<(str, int)>)
key rows().
output o(rid: int, k: int, name: str, n: int)
o(rid, k, a, b) :- ev(rid), rows(xs), (k, a, b) in enumerate(xs), k < 10.
o(rid, k, a, b) :- ev(rid), rows(xs), (k, a, b) in enumerate(xs), k >= 10.
key o(rid, k).
|}
   with
   | _ -> ()
   | exception Ast.Error (pos, m) -> fail "the key of a position in enumerate (two rules) is not proved: %s: %s" (Ast.show_pos pos) m);
  (* a list of pairs that is not an enumerate may repeat a first part *)
  rejects "a key on the first parts of any list of pairs"
    "input ev(rid: int)
state ps(xs: list<(int, str)>)
key ps().
output o(rid: int, k: int, x: str)
o(rid, k, x) :- ev(rid), ps(xs), (k, x) in xs.
key o(rid, k).
";
  (* the same position in two different lists *)
  rejects "a key on positions in enumerates of different lists"
    "use \"std/text.ol\".
input ev(rid: int)
state scanned(project: int, out: str)
output o(rid: int, k: int, x: str)
o(rid, k, x) :- ev(rid), scanned(_, out), (k, x) in enumerate(lines(out)).
key o(rid, k).
";
  print_endline "in: keys from positions in enumerate are proved; ambiguous ones are not";
  print_endline "in: 300 random states: lines, enumerate and elements of lists give exactly their elements; misuses are compile errors"
