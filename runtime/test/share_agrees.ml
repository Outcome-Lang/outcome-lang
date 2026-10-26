(* Server.share_texts (Share.share_all: one diff per relation, routed to
   connections by their scope, proved equal to the definition by
   Share.share_all_correct; this test is an extra check of it and of the
   server's name interning around it) against
   the definition it replaces, each connection's [sync_texts] of its
   [scoped] views of the old and new states (Replica.scoped_correct), on
   random states and connections: the same messages for every connection, in
   the same order. States are mostly sorted (as the server's are); some are
   not, which takes the fallback. Scope relations get facts of other shapes
   too, and connections view zero, one or several lobbies, and change what
   they view. *)

open Oc_core
open Olc

let src =
  {|
state viewer(conn: int, l: str)
state room(conn: int, n: int)
state player(l: str, name: str, score: int)
state note(n: int, text: str)
state cell(x: int)
share cell.
share player to viewer by l.
share note to room by n.
share viewer to viewer by l.
share room.
|}

let z = Zint.z_of_int
let pick a = a.(Random.int (Array.length a))
let lobbies = [| "a"; "b"; "c"; "d" |]
let names = [| "x"; "y"; "z" |]
let nconns = 8

let random_fact () =
  let i = Random.int 100 in
  let r s = Lexer.intern s in
  if i < 25 then (r "viewer", [ VInt (z (1 + Random.int nconns)); VStr (pick lobbies) ])
  else if i < 30 then (r "viewer", [ VInt (z (1 + Random.int nconns)) ])
  else if i < 40 then (r "room", [ VInt (z (1 + Random.int nconns)); VInt (z (Random.int 3)) ])
  else if i < 70 then (r "player", [ VStr (pick lobbies); VStr (pick names); VInt (z (Random.int 3)) ])
  else if i < 85 then (r "note", [ VInt (z (Random.int 3)); VStr (pick names) ])
  else if i < 95 then (r "cell", [ VInt (z (Random.int 5)) ])
  else ("other", [ VInt (z (Random.int 3)) ])

let random_db () = List.init (Random.int 40) (fun _ -> random_fact ())

(* the definition: what Server.install_sharing computed before share_texts *)
let reference st old_st new_st cs =
  let p = st.Server.program in
  let open_rels, scoped_rels = List.partition (fun (r, _) -> not (List.mem_assoc r p.Elab.scopes)) p.Elab.shares in
  let texts = List.concat_map (fun (r, _) -> sync_texts (Lexer.intern r) old_st new_st) open_rels in
  List.map
    (fun c ->
      ( c,
        texts
        @ List.concat_map
            (fun (r, _) -> sync_texts (Lexer.intern r) (Server.view_of st r c old_st) (Server.view_of st r c new_st))
            scoped_rels ))
    cs

let () =
  Random.init 11;
  let p = Elab.compile ~file:"share.ol" src in
  let st = Server.load_state p ~db_path:None ~import:None in
  let share = Server.share_texts st in
  let n = 20_000 and unsorted = ref 0 and msgs = ref 0 in
  for k = 1 to n do
    let old_st = random_db () in
    (* the new state: some facts dropped, some added *)
    let new_st = List.filter (fun _ -> Random.int 4 > 0) old_st @ List.init (Random.int 8) (fun _ -> random_fact ()) in
    let old_st, new_st =
      match Random.int 10 with
      | 0 -> incr unsorted; (old_st, norm new_st)
      | 1 -> incr unsorted; (old_st, new_st)
      | 2 -> (norm old_st, norm old_st)
      | _ -> (norm old_st, norm new_st)
    in
    let cs = List.filter (fun _ -> Random.bool ()) (List.init (nconns + 1) Fun.id) in
    let want = reference st old_st new_st cs and got = share old_st new_st cs in
    msgs := !msgs + List.fold_left (fun a (_, ts) -> a + List.length ts) 0 want;
    if want <> got then begin
      Printf.printf "case %d: share_texts differs from the definition\n" k;
      let show d = String.concat " " (List.map Zint.show_fact d) in
      Printf.printf "old: %s\nnew: %s\n" (show old_st) (show new_st);
      List.iter2
        (fun (c, w) (_, g) ->
          if w <> g then Printf.printf "conn %d:\n  want %s\n  got  %s\n" c (String.concat " | " w) (String.concat " | " g))
        want got;
      exit 1
    end
  done;
  Printf.printf "share: %d random ticks (%d with unsorted states), %d messages, all agree with each connection's scoped sync\n"
    n !unsorted !msgs
