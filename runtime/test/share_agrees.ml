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

(* Server.step_texts (Carried.share_step: each step's messages from its
   delta, the viewers kept both ways from tick to tick) against the same
   definition, on the steps of random ticks of a program that adds and
   removes viewer, shared and scope facts (Cur.tick: the views updated from
   each delta), with states set now and then (Cur.set: sorted, so the views
   are rebuilt, or not sorted, which takes the fallback). Each connection
   is sent the open relations' messages, then those of its entries, in
   order. *)
let step_src =
  {|
input ev(rid: int, k: int, a: int, b: int, s: str, t: str)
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
checked key player(l, name).
checked key viewer(conn).
view unview(c: int, l: str)
unview(c, l) :- ev(_, 1, c, _, l, _).
view gone(c: int)
gone(c) :- ev(_, 7, c, _, _, _).
next viewer(c, l) :- viewer(c, l), not unview(c, l), not gone(c).
next viewer(c, l) :- ev(_, 0, c, _, l, _).
view unplayer(l: str, name: str)
unplayer(l, n) :- ev(_, 3, _, _, l, n).
next player(l, n, x) :- player(l, n, x), not unplayer(l, n).
next player(l, n, x) :- ev(_, 2, x, _, l, n).
view unnote(n: int)
unnote(n) :- ev(_, 5, n, _, _, _).
next note(n, t) :- note(n, t), not unnote(n).
next note(n, t) :- ev(_, 4, n, _, _, t).
next room(c, n) :- room(c, n), not gone(c).
next room(c, n) :- ev(_, 6, c, n, _, _).
view uncell(x: int)
uncell(x) :- ev(_, 9, x, _, _, _).
next cell(x) :- cell(x), not uncell(x).
next cell(x) :- ev(_, 8, x, _, _, _).
|}

let step_phase () =
  Random.init 13;
  let p = Elab.compile ~file:"share_step.ol" step_src in
  let st = Server.load_state p ~db_path:None in
  let texts = Server.step_texts st in
  let ev = Lexer.intern "ev" in
  let n = 20_000 and msgs = ref 0 and sets = ref 0 and unsorted = ref 0 and ticks = ref 0 and broken = ref 0 in
  if List.length p.Elab.keys <> 2 then failwith "share_step: the keys should be checked at run time";
  let cur = ref (Server.new_cur 100_000 p []) in
  for k = 1 to n do
    let sp =
      match Random.int 40 with
      | 0 -> incr sets; incr unsorted; Server.Cur.set !cur (random_db ())
      | 1 | 2 -> incr sets; Server.Cur.set !cur (norm (random_db ()))
      | _ -> (
          let one rid =
            let kind = Random.int 10 in
            ( ev,
              [ VInt (z rid); VInt (z kind); VInt (z (if kind = 4 || kind = 5 then Random.int 3 else if kind >= 8 then Random.int 5 else 1 + Random.int nconns));
                VInt (z (Random.int 3)); VStr (pick lobbies); VStr (pick names) ] )
          in
          let inputs = List.init (1 + Random.int 3) (fun j -> one (10 * k + j)) in
          incr ticks;
          match Server.Cur.tick !cur inputs with Some (sp, _) -> sp | None -> failwith "share_step: out of fuel")
    in
    let old_st = Server.Cur.db (Server.Cur.prev sp) and new_st = Server.Cur.db (Server.Cur.next sp) in
    let cs = List.filter (fun _ -> Random.int 3 > 0) (List.init (nconns + 1) Fun.id) in
    let want = reference st old_st new_st cs in
    let opens, per = texts sp cs in
    let got = List.map (fun c -> (c, opens @ List.concat_map (fun (c', ts) -> if c' = c then ts else []) per)) cs in
    msgs := !msgs + List.fold_left (fun a (_, ts) -> a + List.length ts) 0 want;
    (* keys from the delta (Carried.key_step) against key_check on the new state *)
    let vs = Server.violations_step p [] sp [] and vl = Server.violations p ~before:old_st [] new_st [] in
    if vs <> vl then begin
      Printf.printf "step %d: key checks from the delta differ: [%s] vs [%s]\n" k (String.concat "; " vs) (String.concat "; " vl);
      exit 1
    end;
    if vl <> [] then incr broken;
    if want <> got then begin
      Printf.printf "step %d: share_step differs from the definition\n" k;
      let show d = String.concat " " (List.map Zint.show_fact d) in
      Printf.printf "old: %s\nnew: %s\n" (show old_st) (show new_st);
      List.iter2
        (fun (c, w) (_, g) ->
          if w <> g then Printf.printf "conn %d:\n  want %s\n  got  %s\n" c (String.concat " | " w) (String.concat " | " g))
        want got;
      exit 1
    end;
    (* the next state is sometimes not the step's (a rolled-back tick), and
       mostly not when it breaks a key (as the server rolls those back) *)
    if Random.int 10 > 0 && (vl = [] || Random.int 20 = 0) then cur := Server.Cur.next sp
  done;
  Printf.printf
    "share_step: %d steps (%d ticks, %d states set, %d unsorted, %d breaking a key), %d messages, all agree with each connection's scoped sync and key checks\n"
    n !ticks !sets !unsorted !broken !msgs

(* The browser's copy as a set (Replica.apply_set, ol.js) against the copy
   as a list (Replica.apply_text): after every message the same rows, and the
   set's facts strictly sorted; messages of other relations and malformed
   ones change neither. *)
let copy_phase () =
  let r = Lexer.intern "cell" and ts = [ TInt; TStr ] in
  let rows set = List.map snd (FactSet.elements set) in
  let sorted l = List.sort_uniq compare l in
  let n = 200 and msgs = ref 0 in
  for k = 1 to n do
    let rho = ref [] and set = ref FactSet.empty in
    for _ = 1 to Random.int 400 do
      let vs = [ VInt (z (Random.int 60)); VStr (pick names) ] in
      let text =
        match Random.int 10 with
        | 0 -> encode "+note" vs
        | 1 -> "+cell 1"
        | 2 | 3 | 4 -> encode (del_name r) vs
        | _ -> encode (add_name r) vs
      in
      incr msgs;
      rho := apply_text r ts !rho text;
      set := apply_set r ts !set text;
      let got = rows !set in
      if sorted !rho <> sorted got || List.length got <> List.length (sorted got)
         || FactSet.elements !set <> norm (FactSet.elements !set)
         || List.exists (fun (r', _) -> r' <> r) (FactSet.elements !set) then begin
        Printf.printf "case %d: the copy as a set differs from apply_text after %S\n" k text;
        exit 1
      end
    done
  done;
  Printf.printf "copy: %d random copies, %d messages: apply_set holds apply_text's rows, strictly sorted\n" n !msgs

let () =
  Random.init 11;
  let p = Elab.compile ~file:"share.ol" src in
  let st = Server.load_state p ~db_path:None in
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
    n !unsorted !msgs;
  step_phase ();
  copy_phase ()
