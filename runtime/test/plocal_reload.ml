(* Plocal remembers [tick_local] for each set of input relations; that is
   only sound for one program ([PLocal.pl_tick_correct] needs loc = true ->
   tick_local of the program it runs). A reload (`ol run --dev`) builds a new
   Plocal.t for the new program: what the old program's ticks remembered must
   not carry over. Program [a] pokes a room locally; [b], with the same
   inputs, also reads the other rooms, so its poke ticks are not local.
   What a Plocal.t takes as [loc] must be [tick_local] of its own program
   (the plan may happen to cover a rule the memo got wrong, so this is
   checked directly too). After
   ticks of [a], [b]'s ticks must still be the full tick. *)

open Oc_core
open Olc

let common =
  {|
input  tick(rid: int)
input  ws_msg(rid: int, conn: int, text: str)
input  ws_arg(rid: int, pos: int, arg: str)
input  ws_close(rid: int, conn: int)
from client poke(room: str).
state note(room: str, n: int)
partition note by room.
init note("a", 1). init note("b", 2).
next note(r, n) :- note(r, n), not poke(_, _, r).
next note(r, 0) :- poke(_, _, r).
|}

(* [b]: a poke also copies the other rooms' notes into the poked one *)
let b_src = common ^ "next note(r, m) :- poke(_, _, r), note(r2, m), r2 != r.\n"

let z n = VInt (Zint.z_of_int n)
let show db = String.concat " " (List.map Zint.show_fact db)

let () =
  let a = Elab.compile ~file:"a.ol" common and b = Elab.compile ~file:"b.ol" b_src in
  if a.Elab.pspec = [] || b.Elab.pspec = [] then failwith "the programs are not partitioned";
  let poke room = [ (Lexer.intern "poke", [ z 1; z 7; VStr room ]) ] in
  if not (tick_local a.Elab.pspec a.Elab.prog (poke "a")) then failwith "a's poke tick should be local";
  if tick_local b.Elab.pspec b.Elab.prog (poke "a") then failwith "b's poke tick should not be local";
  let agree name (p : Elab.program) pl st inputs =
    let fast = Plocal.tick pl st inputs and full = tick 100_000 p.Elab.prog st inputs in
    match (fast, full) with
    | Some (s1, o1), Some (s2, o2) when db_eqb s1 s2 && db_eqb o1 o2 -> s1
    | Some (s1, _), Some (s2, _) -> failwith (Printf.sprintf "%s: Plocal gave %s, the full tick %s" name (show s1) (show s2))
    | _ -> failwith (Printf.sprintf "%s: a tick ran out of fuel" name)
  in
  let st0 (p : Elab.program) = add_facts p.Elab.init [] in
  (* the old program's ticks first, as before a reload *)
  let pla = Plocal.create a (st0 a) in
  let s = agree "a" a pla (st0 a) (poke "a") in
  ignore (agree "a" a pla s (poke "b"));
  (* then the new program's, with the same input relations *)
  let plb = Plocal.create b (st0 b) in
  List.iter
    (fun inputs ->
      if Plocal.is_local plb inputs <> tick_local b.Elab.pspec b.Elab.prog inputs then
        failwith "b after a: Plocal takes the old program's tick_local")
    [ poke "a"; [] ];
  let s = agree "b after a" b plb (st0 b) (poke "a") in
  ignore (agree "b after a" b plb s (poke "b"));
  print_endline "plocal: after a reload, ticks of the new program agree with its full ticks (nothing remembered of the old)"
