(* Outcomes checked at run time ([checked key ...], [checked answers ...])
   are checked against the facts their proved forms are about
   ([Answers.tick_answers]: the tick's facts, views included), not only
   against its outputs: a key of a view, and answers whose source or target
   is a view, must catch a tick that breaks them. (A key or answers target
   of state is checked on the next state, from the step's delta:
   [Carried.key_step], [Carried.answers_rows].) *)

open Oc_core
open Olc

let src =
  {|
input  request(rid: int, method: str, path: str)
output response(rid: int, status: int, ctype: str, body: str)
state  seen(rid: int)

view two(rid: int, n: int)
two(rid, 1) :- request(rid, _, _).
two(rid, 2) :- request(rid, "GET", _).
checked key two(rid).

view posted(rid: int)
posted(rid) :- request(rid, "POST", _).
view got(rid: int)
got(rid) :- request(rid, "GET", _).
response(rid, 200, "text/plain", "ok") :- request(rid, "GET", _).
checked answers posted(rid) by response(rid).
checked answers request(rid) by got(rid) || seen(rid).

next seen(rid) :- request(rid, "PUT", _).
next seen(r) :- seen(r).
|}

let z n = VInt (Zint.z_of_int n)

let () =
  Server.quiet := true;
  let p = Elab.compile ~file:"checked.ol" src in
  if not (List.mem_assoc "two" p.Elab.keys) then failwith "key two(rid) should be left to run time";
  if List.length p.Elab.answers <> 2 then failwith "both answers should be left to run time";
  let run before m =
    (* with the tick fact the platform gives every event (Platform.expand_event):
       the compiler reads [tick(rid)] beside [request(rid, ...)] (Elab.tie_ticks) *)
    let inputs = add_facts [ (Lexer.intern "request", [ z 5; VStr m; VStr "/" ]); (Lexer.intern "tick", [ z 5 ]) ] [] in
    match tick 100_000 p.Elab.prog before inputs with
    | Some (st', out) -> Server.violations p ~before inputs st' out
    | None -> failwith "out of fuel"
  in
  let expect m before want =
    let errs = run before m in
    let has s = List.exists (fun e -> String.length e >= String.length s && String.sub e 0 (String.length s) = s) errs in
    List.iter
      (fun (s, yes) ->
        if has s <> yes then
          failwith (Printf.sprintf "%s: expected %s%s; got: %s" m (if yes then "" else "no ") s (String.concat " | " errs)))
      want
  in
  (* GET: two facts of the view [two] share rid 5 *)
  expect "GET" [] [ ("key two", true); ("posted(", false); ("request(", false) ];
  (* POST: [posted] (a view) is not answered by a response; [request] is
     answered by neither [got] (a view) nor [seen] *)
  expect "POST" [] [ ("key two", false); ("posted(5) is not answered", true); ("request(5, \"POST\", \"/\") is not answered", true) ];
  (* PUT: answered by [seen(5)], made for the next state *)
  expect "PUT" [] [ ("request(", false); ("key two", false); ("posted(", false) ];
  print_endline "checked outcomes: keys and answers of views checked against the tick's facts"
