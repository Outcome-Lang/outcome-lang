(* Expressions the property checker does not see into (a fold, an inlined
   function): opaque terms (Props.v, [opaque]). The same expression of equal
   values is equal, across a rule and a property, however the compiler named
   the function's variables in each ([anorm]); and one of known constants is
   computed. What the checker cannot know, how two different expressions
   relate, still fails, and so does a property that is false. *)

let fns =
  {|fn is_space(c: str) = c == " " || c == "\t" || c == "\n".
fn visible(s: str) = fold chars(s) from 0 with (c, n) => if is_space(c) then n else n + 1.
fn squash(s: str) =
  join((fold chars(s) from (nil<str>, false) with (c, acc) =>
          if is_space(c) then (acc.0, true)
          else (c :: (if acc.1 && acc.0 != nil<str> then " " :: acc.0 else acc.0), false)).0).
fn named(s: str) = s != "" && visible(s) > 0.
input ev(rid: int, s: str)
|}

let fail fmt = Printf.ksprintf (fun m -> print_endline ("opaque: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let proved what src =
  match Elab.compile ~file:"opaque.ol" (fns ^ src) with
  | _ -> ()
  | exception Ast.Error (_, m) -> fail "%s: not proved:\n%s" what m

let unproved what src =
  match Elab.compile ~file:"opaque.ol" (fns ^ src) with
  | _ -> fail "%s: proved, but it must not be" what
  | exception Ast.Error (_, m) -> if not (has m "cannot prove") then fail "%s: %s" what m

let () =
  (* a constant is computed: visible("") is 0 *)
  proved "visible(s) > 0 rules out s == \"\""
    {|view v(s: str)
v(s) :- ev(_, s), visible(s) > 0.
always v(s) => s != "".
|};
  (* the same call in the rule and in the property *)
  proved "a condition is the property it states"
    {|view v(s: str)
v(s) :- ev(_, s), s != "", visible(s) > 0.
always v(s) => s != "" && visible(s) > 0.
|};
  proved "a bound call is the property's call"
    {|view v(s: str)
v(s) :- ev(_, s), k = visible(s), k > 0.
always v(s) => visible(s) > 0.
|};
  (* a computed column: the compiler names it, and the call on it is the property's *)
  proved "a call on a computed column"
    {|view v(s: str)
v(squash(s)) :- ev(_, s), named(squash(s)).
view w(s: str)
w(s) :- v(s).
always v(s) => named(s).
always w(s) => s != "".
|};
  (* two different expressions: nothing relates them *)
  unproved "squash(s) != \"\" says nothing of visible"
    {|view v(s: str)
v(squash(s)) :- ev(_, s), squash(s) != "".
always v(s) => visible(s) > 0.
|};
  (* and a false property is still refused *)
  unproved "visible(s) > 0 is not visible(s) > 1"
    {|view v(s: str)
v(s) :- ev(_, s), visible(s) > 0.
always v(s) => visible(s) > 1.
|};
  unproved "visible(s) > 0 is not s == \"x\""
    {|view v(s: str)
v(s) :- ev(_, s), visible(s) > 0.
always v(s) => s == "x".
|};
  print_endline "opaque: a call is equal to itself across rules and properties, computed on constants; unrelated or false properties are refused"
