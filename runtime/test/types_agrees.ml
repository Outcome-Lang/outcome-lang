(* Records, enums, options and int(s): a program that uses them, run on
   states, gives the outputs their meaning says; and the mistakes they are
   meant to catch are compile errors. *)

module C = Oc_core

let src =
  {|enum action = Toggle | Delete | Clear.
input ev(rid: int)
state item(id: int, info: (title: str, done: bool), act: action)
state word(s: str)
output toggled(rid: int, id: int, title: str)
output acts(rid: int, id: int, a: action)
output parsed(rid: int, s: str, n: option<int>)
output num(rid: int, s: str, n: int)
output twice(rid: int, s: str, m: int)
output card(rid: int, c: (id: int, title: str))
fn label(a: action) = if a == Toggle then "toggle" else if a == Delete then "delete" else "clear".
toggled(rid, id, info.title) :- ev(rid), item(id, info, Toggle), info.done.
acts(rid, id, a) :- ev(rid), item(id, _, a), label(a) != "clear".
parsed(rid, s, int(s)) :- ev(rid), word(s).
num(rid, s, n) :- ev(rid), word(s), some(n) = int(s).
twice(rid, s, m) :- ev(rid), word(s), m = match int(s) with none => -1 | some(x) => x * 2.
card(rid, (id: id, title: info.title)) :- ev(rid), item(id, info, _).
always num(rid, s, n) => s == show(n).
view open_act(id: int, a: action)
output open_out(rid: int, id: int, a: action)
open_act(id, a) :- item(id, _, a), a != Clear.
open_out(rid, id, a) :- ev(rid), open_act(id, a).
// true only because an action is one of three cases (an inferred lemma)
always open_out(rid, id, a) => a == Toggle || a == Delete.
|}

let z n = C.VInt (Big_int_Z.big_int_of_int n)
let str s = C.VStr s
let some v = C.VInr v
let none = C.VInl C.VUnit
let fail fmt = Printf.ksprintf (fun m -> print_endline ("types: " ^ m); exit 1) fmt

let () =
  let p = try Elab.compile ~file:"types.ol" src with Ast.Error (pos, m) -> fail "%s: %s" (Ast.show_pos pos) m in
  let item id t d a = ("item", [ z id; C.VPair (str t, C.VBool d); str a ]) in
  let texts = [ "12"; "-3"; "007"; "-0"; "12x"; ""; "x"; "0" ] in
  let state = C.norm ([ item 1 "a" true "Toggle"; item 2 "b" false "Toggle"; item 3 "c" true "Clear"; item 4 "d" true "Delete" ]
                      @ List.map (fun s -> ("word", [ str s ])) texts) in
  let rid = z 5 in
  let outs = match C.tick 1000 p.Elab.prog state [ ("ev", [ rid ]) ] with Some (_, o) -> o | None -> fail "tick failed" in
  let got r = List.sort compare (List.filter_map (fun (r', vs) -> if r' = r then Some (List.tl vs) else None) outs) in
  let want r l = if got r <> List.sort compare l then
      fail "%s: got %s" r (String.concat " " (List.map (fun vs -> Zint.show_fact (r, vs)) (got r))) in
  (* canonical decimal text only *)
  let n_of s = match s with "12" -> Some 12 | "-3" -> Some (-3) | "0" -> Some 0 | _ -> None in
  want "toggled" [ [ z 1; str "a" ] ];
  want "acts" [ [ z 1; str "Toggle" ]; [ z 2; str "Toggle" ]; [ z 4; str "Delete" ] ];
  want "parsed" (List.map (fun s -> [ str s; (match n_of s with Some n -> some (z n) | None -> none) ]) texts);
  want "num" (List.filter_map (fun s -> Option.map (fun n -> [ str s; z n ]) (n_of s)) texts);
  want "twice" (List.map (fun s -> [ str s; z (match n_of s with Some n -> 2 * n | None -> -1) ]) texts);
  want "card" (List.map (fun (i, t) -> [ C.VPair (z i, str t) ]) [ (1, "a"); (2, "b"); (3, "c"); (4, "d") ]);
  print_endline "types: records, enums, options and int(s) compute what they mean";
  (* the mistakes these types catch *)
  let rejects what text needle =
    match Elab.compile ~file:"bad.ol" (src ^ text) with
    | _ -> fail "%s compiles" what
    | exception Ast.Error (_, m) ->
        let has s sub = let n = String.length sub in
          let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in go 0 in
        if not (has m needle) then fail "%s: unexpected message %s" what m
  in
  rejects "a mistyped case in a pattern" "output bad(rid: int)\nbad(rid) :- ev(rid), item(_, _, Toggel).\n"
    "Toggel is not a case of any enum";
  rejects "a mistyped case in an expression" "output bad(rid: int)\nbad(rid) :- ev(rid), item(_, _, a), a == Delet.\n"
    "Delet is not a case of any enum";
  rejects "a case of another type" "output bad(rid: int)\nbad(rid) :- ev(rid), item(_, _, a), a == 3.\n"
    "cannot compare";
  rejects "an enum input" "input inp(rid: int, a: action)\n" "cannot be an enum";
  rejects "an unknown field" "output bad(rid: int, t: str)\nbad(rid, info.name) :- ev(rid), item(_, info, _).\n"
    "has no field name";
  rejects "using an option as a number" "output bad(rid: int, n: int)\nbad(rid, int(s) + 1) :- ev(rid), word(s).\n"
    "expected int";
  print_endline "types: mistyped cases, enum inputs, unknown fields and unchecked options are compile errors"
