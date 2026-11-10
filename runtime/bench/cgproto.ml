(* UNTRUSTED PROTOTYPE, never used by the server: hand-written OCaml in the
   shape a proved code generator would print for the three suite programs
   (docs/archive/research/codegen.md, milestone 0). It measures the ceiling such a
   generator is proving toward.

   "Generated style" means only what a rule-by-rule generator emits:
   - rows as OCaml tuples with fixed layouts, machine ints (checked: an
     integer outside OCaml's range raises Bail, which falls back to the
     proved interpreter);
   - every relation a sorted, duplicate-free list (or array) of rows;
   - a rule as nested loops in body order; an atom whose first column is
     bound is looked up by binary search in the sorted array;
   - a stratum's output sorted and deduplicated (free when already sorted);
   - aggregates by sorting (key, value) pairs and cutting runs;
   - recursion by semi-naive rounds over sorted lists (G) or, with mutable
     arrays, over a dense visited array (G+mut: what milestone 3 adds);
   - no fusion, no hashing.

   Variants:
   - G0: the state is converted from the fact list on every tick, the next
     state converted back, its delta found with [fresh];
   - G1: the state's native tables carried between ticks (converted once),
     a next relation equal to the old one returned as is (no conversion, no
     delta).

   usage: cgproto DIR *)

open Olc [@@warning "-33"]
module C = Oc_core

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let vint i = C.VInt (Zint.z_of_int i)
let vstr s = C.VStr s
let rid = vint 2_000_000_000
let rel = Lexer.intern
let fuel = 1_000_000
let get path = [ (rel "request", [ rid; vstr "GET"; vstr path ]); (rel "tick", [ rid ]) ]

(* ---------------- the runtime a printer would link (tiny) ---------------- *)

exception Bail

let ck z = if Big_int_Z.is_int_big_int z then Big_int_Z.int_of_big_int z else raise Bail
let zi = Big_int_Z.big_int_of_int

(* checked arithmetic *)
let add a b = let s = a + b in if (a >= 0) = (b >= 0) && (s >= 0) <> (a >= 0) then raise Bail else s

(* strictly sorted already? then as is; else sort and deduplicate *)
let rec sorted cmp = function x :: (y :: _ as t) -> cmp x y < 0 && sorted cmp t | _ -> true
let sort_dedup cmp l = if sorted cmp l then l else List.sort_uniq cmp l

(* first index i in [lo, hi) with key(a.(i)) >= k (keys sorted) *)
let lower (a : 'a array) (key : 'a -> int) (k : int) =
  let lo = ref 0 and hi = ref (Array.length a) in
  while !lo < !hi do
    let m = (!lo + !hi) lsr 1 in
    if key a.(m) < k then lo := m + 1 else hi := m
  done;
  !lo

(* facts of one relation, from a sorted fact list *)
let rows r enc (db : C.db) = List.filter_map (fun ((r' : string), vs) -> if r' == r || String.equal r' r then Some (enc vs) else None) db

(* typed comparisons *)
let ci (a : int) b = compare a b
let cs (a : string) b = String.compare a b
let cb (a : bool) b = compare a b

(* the delta between two sorted fact lists, as the server needs it *)
let delta s s' = (C.fresh s' s, C.fresh s s')

(* ---------------- app.ol ---------------- *)

module Todo = struct
  let enc_todo = function [ C.VInt a; C.VStr b; C.VBool c ] -> (ck a, b, c) | _ -> raise Bail
  let dec_todo (a, b, c) = (rel "todo", [ C.VInt (zi a); C.VStr b; C.VBool c ])
  let enc_req = function [ C.VInt a; C.VStr b; C.VStr c ] -> (ck a, b, c) | _ -> raise Bail
  let enc_form = function [ C.VInt a; C.VStr b; C.VStr c ] -> (ck a, b, c) | _ -> raise Bail
  let c_todo (a1, b1, c1) (a2, b2, c2) = let c = ci a1 a2 in if c <> 0 then c else let c = cs b1 b2 in if c <> 0 then c else cb c1 c2
  let c_is (a1, b1) (a2, b2) = let c = ci a1 a2 in if c <> 0 then c else cs b1 b2
  let c_pair (k1, v1) (k2, v2) = let c = ci k1 k2 in if c <> 0 then c else c_is v1 v2
  let c_resp (a1, b1, c1, d1) (a2, b2, c2, d2) =
    let c = ci a1 a2 in if c <> 0 then c else let c = ci b1 b2 in if c <> 0 then c else
    let c = cs c1 c2 in if c <> 0 then c else cs d1 d2
  let c_redir (a1, b1) (a2, b2) = let c = ci a1 a2 in if c <> 0 then c else cs b1 b2

  (* runs of equal keys in sorted pairs: (key, values in order) *)
  let runs l =
    List.fold_right (fun (k, v) acc -> match acc with (k', vs) :: rest when k = k' -> (k, v :: vs) :: rest | _ -> (k, [ v ]) :: acc) l []

  (* fast: a flattened ++ chain (one String.concat) and an escape done in one
     Bytes pass: expression-level work a later milestone would add *)
  let fast = ref false
  let escape_fast t =
    let n = ref 0 in
    String.iter (fun c -> n := !n + (match c with '<' | '>' -> 4 | '&' -> 5 | '"' -> 6 | '\'' -> 5 | _ -> 1)) t;
    if !n = String.length t then t else begin
      let b = Bytes.create !n in
      let j = ref 0 in
      let put s = Bytes.blit_string s 0 b !j (String.length s); j := !j + String.length s in
      String.iter (fun c -> match c with
          | '<' -> put "&lt;" | '>' -> put "&gt;" | '&' -> put "&amp;" | '"' -> put "&quot;" | '\'' -> put "&#39;"
          | c -> Bytes.unsafe_set b !j c; incr j) t;
      Bytes.unsafe_to_string b end
  let row id t d =
    if !fast then String.concat "" [ "<li id=\"t"; string_of_int id; "\" class=\""; (if d then "done" else "open"); "\">"; escape_fast t; "</li>" ]
    else "<li id=\"t" ^ string_of_int id ^ "\" class=\"" ^ (if d then "done" else "open") ^ "\">" ^ C.escape t ^ "</li>"

  let page rows = "<ul>" ^ String.concat "" (List.fold_right (fun (_, s) acc -> s :: acc) rows []) ^ "</ul>"

  (* one tick on native tables: outputs (as facts) and the next todo table *)
  let tick_native (todo : (int * string * bool) list) (request : (int * string * string) list) (form : (int * string * string) list) =
    (* stratum 0: items(rid, collect (id, row)) :- request(rid, "GET", "/"), todo(id, t, d). *)
    let pairs =
      List.fold_left (fun acc (rid, m, p) ->
          if m = "GET" && p = "/" then List.fold_left (fun acc (id, t, d) -> (rid, (id, row id t d)) :: acc) acc todo else acc)
        [] request
    in
    let items = runs (sort_dedup c_pair (if !fast then List.rev pairs else pairs)) in
    (* stratum 1: redirect(rid, "/") :- request(rid, "POST", _). *)
    let redirect = sort_dedup c_redir (List.fold_left (fun acc (rid, m, _) -> if m = "POST" then (rid, "/") :: acc else acc) [] request) in
    (* stratum 2: two response rules *)
    let items_a = Array.of_list items in
    let r1 = List.fold_left (fun acc (rid, rows) -> (rid, 200, "text/html", page rows) :: acc) [] items in
    let r2 =
      List.fold_left (fun acc (rid, m, p) ->
          if m = "GET" && p = "/" then begin
            let i = lower items_a fst rid in
            if i < Array.length items_a && fst items_a.(i) = rid then acc else (rid, 200, "text/html", page []) :: acc
          end
          else acc)
        r1 request
    in
    let response = sort_dedup c_resp r2 in
    (* next todo(id, t, d) :- todo(id, t, d).  next todo(rid, t, false) :- request(rid, "POST", "/add"), form(rid, "title", t). *)
    let form_a = Array.of_list form in
    let added =
      List.fold_left (fun acc (rid, m, p) ->
          if m = "POST" && p = "/add" then begin
            let acc = ref acc in
            let i = ref (lower form_a (fun (a, _, _) -> a) rid) in
            while !i < Array.length form_a && (let (a, _, _) = form_a.(!i) in a = rid) do
              let (_, k, t) = form_a.(!i) in
              if k = "title" then acc := (rid, t, false) :: !acc;
              incr i
            done;
            !acc
          end
          else acc)
        [] request
    in
    let todo' = if added = [] then todo else sort_dedup c_todo (List.rev_append added todo) in
    let outs =
      List.map (fun (rid, l) -> (rel "redirect", [ C.VInt (zi rid); C.VStr l ])) redirect
      @ List.map (fun (a, b, c, d) -> (rel "response", [ C.VInt (zi a); C.VInt (zi b); C.VStr c; C.VStr d ])) response
    in
    (outs, todo')

  (* G0: everything from the fact lists *)
  let g0 (state : C.db) (inputs : C.db) =
    let db = C.add_facts inputs state in
    let outs, todo' = tick_native (rows "todo" enc_todo db) (rows "request" enc_req db) (rows "form" enc_form db) in
    let s' = List.map dec_todo todo' in
    let adds, dels = delta state s' in
    (s', adds, dels, outs)

  (* G1: the todo table carried *)
  type st = { db : C.db; todo : (int * string * bool) list }
  let load db = { db; todo = rows "todo" enc_todo db }
  let g1 (st : st) (inputs : C.db) =
    let outs, todo' = tick_native st.todo (rows "request" enc_req inputs) (rows "form" enc_form inputs) in
    if todo' == st.todo then (st, [], [], outs)
    else begin
      let s' = List.map dec_todo todo' in
      let adds, dels = delta st.db s' in
      ({ db = s'; todo = todo' }, adds, dels, outs)
    end
end

(* ---------------- reach.ol ---------------- *)

module Reach = struct
  let enc_edge = function [ C.VInt a; C.VInt b ] -> (ck a, ck b) | _ -> raise Bail
  let enc_req = function [ C.VInt a; C.VStr b; C.VStr c ] -> (ck a, b, c) | _ -> raise Bail
  let enc_seg = function [ C.VInt a; C.VInt b; C.VStr c ] -> (ck a, ck b, c) | _ -> raise Bail
  let c_ii (a1, b1) (a2, b2) = let c = ci a1 a2 in if c <> 0 then c else ci b1 b2

  (* sorted merge of two strictly sorted lists, and the elements of a not in b *)
  let rec merge cmp a b = match a, b with
    | [], l | l, [] -> l
    | x :: a', y :: b' -> let c = cmp x y in if c < 0 then x :: merge cmp a' b else if c > 0 then y :: merge cmp a b' else x :: merge cmp a' b'
  let rec minus cmp a b = match a, b with
    | [], _ -> [] | l, [] -> l
    | x :: a', y :: b' -> let c = cmp x y in if c < 0 then x :: minus cmp a' b else if c > 0 then minus cmp a b' else minus cmp a' b'

  let runs l = List.fold_right (fun (k, v) acc -> match acc with (k', vs) :: rest when k = k' -> (k, v :: vs) :: rest | _ -> (k, [ v ]) :: acc) l []

  (* the rules up to the recursive stratum's first round *)
  let first edges_a request segment =
    let segment_a = Array.of_list segment in
    List.fold_left (fun acc (rid, m, _) ->
        if m <> "GET" then acc else begin
          let acc = ref acc in
          let i = ref (lower segment_a (fun (a, _, _) -> a) rid) in
          while !i < Array.length segment_a && (let (a, _, _) = segment_a.(!i) in a = rid) do
            let (_, k, s0) = segment_a.(!i) in
            if k = 0 && s0 = "reach" then begin
              let j = ref (lower segment_a (fun (a, _, _) -> a) rid) in
              while !j < Array.length segment_a && (let (a, _, _) = segment_a.(!j) in a = rid) do
                let (_, k1, s) = segment_a.(!j) in
                if k1 = 1 then Array.iter (fun (x, y) -> if s = string_of_int x then acc := (rid, y) :: !acc) edges_a;
                incr j
              done
            end;
            incr i
          done;
          !acc
        end)
      [] request

  let finish reach =
    (* found(rid, collect n) :- reach(rid, n). *)
    let found = runs reach in
    (* response(...) :- found(rid, ns). *)
    let resp =
      List.map (fun (rid, ns) ->
          let cnt = List.fold_right (fun _ k -> add k 1) ns 0 and sum = List.fold_right (fun n s -> add s n) ns 0 in
          (rid, 200, "text/plain", "reachable=" ^ string_of_int cnt ^ " sum=" ^ string_of_int sum))
        found
    in
    List.map (fun (a, b, c, d) -> (rel "response", [ C.VInt (zi a); C.VInt (zi b); C.VStr c; C.VStr d ])) resp

  (* G: semi-naive rounds over sorted lists *)
  let tick_native edges request segment =
    let edges_a = Array.of_list edges in
    let d0 = sort_dedup c_ii (first edges_a request segment) in
    let rec loop total delta =
      if delta = [] then total
      else begin
        (* reach(rid, z) :- reach(rid, y), edge(y, z).  over the delta *)
        let nw =
          List.fold_left (fun acc (rid, y) ->
              let acc = ref acc in
              let i = ref (lower edges_a fst y) in
              while !i < Array.length edges_a && fst edges_a.(!i) = y do
                acc := (rid, snd edges_a.(!i)) :: !acc;
                incr i
              done;
              !acc)
            [] delta
        in
        let fresh = minus c_ii (sort_dedup c_ii nw) total in
        loop (merge c_ii total fresh) fresh
      end
    in
    finish (loop d0 d0)

  (* G+mut: the same rounds, a dense visited array per request (node ids
     checked small), the delta a list *)
  let tick_mut edges request segment =
    let edges_a = Array.of_list edges in
    let d0 = sort_dedup c_ii (first edges_a request segment) in
    let maxn = Array.fold_left (fun m (x, y) -> max m (max x y)) 0 edges_a in
    if maxn > 1_000_000 then raise Bail;
    let by_rid = runs d0 in
    let reach =
      List.concat_map (fun (rid, ys) ->
          let seen = Bytes.make (maxn + 1) '\000' in
          let total = ref [] in
          List.iter (fun y -> if Bytes.get seen y = '\000' then (Bytes.set seen y '\001'; total := y :: !total)) ys;
          let delta = ref !total in
          while !delta <> [] do
            let d = !delta in
            delta := [];
            List.iter (fun y ->
                let i = ref (lower edges_a fst y) in
                while !i < Array.length edges_a && fst edges_a.(!i) = y do
                  let z = snd edges_a.(!i) in
                  if z >= 0 && z <= maxn && Bytes.get seen z = '\000' then (Bytes.set seen z '\001'; delta := z :: !delta; total := z :: !total);
                  incr i
                done)
              d
          done;
          (* the reach facts of rid, sorted: a scan of the visited array *)
          let out = ref [] in
          for n = maxn downto 0 do if Bytes.get seen n <> '\000' then out := (rid, n) :: !out done;
          ignore total;
          !out)
        by_rid
    in
    finish reach

  let g0 (state : C.db) (inputs : C.db) =
    let db = C.add_facts inputs state in
    let outs = tick_native (rows "edge" enc_edge db) (rows "request" enc_req db) (rows "segment" enc_seg db) in
    (* no next rule: the next state is empty *)
    ([], [], state, outs)

  type st = { db : C.db; edges : (int * int) list }
  let load db = { db; edges = rows "edge" enc_edge db }
  let g1 (st : st) (inputs : C.db) = (st, [], st.db, tick_native st.edges (rows "request" enc_req inputs) (rows "segment" enc_seg inputs))
  let g1m (st : st) (inputs : C.db) = (st, [], st.db, tick_mut st.edges (rows "request" enc_req inputs) (rows "segment" enc_seg inputs))
end

(* ---------------- report.ol ---------------- *)

module Report = struct
  let enc_cust = function [ C.VInt a; C.VStr b ] -> (ck a, b) | _ -> raise Bail
  let enc_order = function [ C.VInt a; C.VInt b; C.VInt c ] -> (ck a, ck b, ck c) | _ -> raise Bail
  let enc_req = function [ C.VInt a; C.VStr b; C.VStr c ] -> (ck a, b, c) | _ -> raise Bail
  let c_ii (a1, b1) (a2, b2) = let c = ci a1 a2 in if c <> 0 then c else ci b1 b2
  let c_is (a1, b1) (a2, b2) = let c = ci a1 a2 in if c <> 0 then c else cs b1 b2
  let c_kii (k1, v1) (k2, v2) = let c = ci k1 k2 in if c <> 0 then c else c_ii v1 v2
  let c_kis (k1, v1) (k2, v2) = let c = ci k1 k2 in if c <> 0 then c else c_is v1 v2
  let runs l = List.fold_right (fun (k, v) acc -> match acc with (k', vs) :: rest when k = k' -> (k, v :: vs) :: rest | _ -> (k, [ v ]) :: acc) l []

  let tick_native customer order request =
    (* spent(c, collect (o, a)) :- request(_, "GET", "/report"), order(o, c, a). *)
    let pairs =
      List.fold_left (fun acc (_, m, p) ->
          if m = "GET" && p = "/report" then List.fold_left (fun acc (o, c, a) -> (c, (o, a)) :: acc) acc order else acc)
        [] request
    in
    let spent = runs (sort_dedup c_kii pairs) in
    (* line(c, name ++ " " ++ show(fold xs ...) ++ "\n") :- spent(c, xs), customer(c, name). *)
    let cust_a = Array.of_list customer in
    let line =
      List.fold_left (fun acc (c, xs) ->
          let acc = ref acc in
          let i = ref (lower cust_a fst c) in
          while !i < Array.length cust_a && fst cust_a.(!i) = c do
            let name = snd cust_a.(!i) in
            let tot = List.fold_right (fun (_, a) t -> add t a) xs 0 in
            acc := (c, name ^ " " ^ string_of_int tot ^ "\n") :: !acc;
            incr i
          done;
          !acc)
        [] spent
    in
    let line = sort_dedup c_is line in
    (* lines(rid, collect (c, t)) :- request(rid, "GET", "/report"), line(c, t). *)
    let pairs2 =
      List.fold_left (fun acc (rid, m, p) -> if m = "GET" && p = "/report" then List.fold_left (fun acc ct -> (rid, ct) :: acc) acc line else acc)
        [] request
    in
    let lines = runs (sort_dedup c_kis pairs2) in
    (* response(rid, 200, "text/plain", join(fold ls ...)) :- lines(rid, ls). *)
    List.map (fun (rid, ls) ->
        (rel "response", [ C.VInt (zi rid); C.VInt (zi 200); C.VStr "text/plain"; C.VStr (String.concat "" (List.fold_right (fun (_, t) acc -> t :: acc) ls [])) ]))
      lines

  let g0 (state : C.db) (inputs : C.db) =
    let db = C.add_facts inputs state in
    ([], [], state, tick_native (rows "customer" enc_cust db) (rows "order" enc_order db) (rows "request" enc_req db))

  type st = { db : C.db; customer : (int * string) list; order : (int * int * int) list }
  let load db = { db; customer = rows "customer" enc_cust db; order = rows "order" enc_order db }
  let g1 (st : st) (inputs : C.db) = (st, [], st.db, tick_native st.customer st.order (rows "request" enc_req inputs))
end

(* ---------------- workloads and timing ---------------- *)

let todos n = List.init n (fun k -> let i = k + 1 in (rel "todo", [ vint i; vstr (Benchlib.title i); C.VBool (i mod 3 = 0) ]))

let reach_edges n =
  List.concat
    (List.init n (fun k ->
         let i = k + 1 in
         (if i < n then [ (rel "edge", [ vint i; vint (i + 1) ]) ] else []) @ [ (rel "edge", [ vint i; vint ((i * 7 mod n) + 1) ]) ]))

let reach_in = get "/reach/1" @ [ (rel "segment", [ rid; vint 0; vstr "reach" ]); (rel "segment", [ rid; vint 1; vstr "1" ]) ]

let report_state c m =
  List.init c (fun k -> (rel "customer", [ vint (k + 1); vstr ("cust" ^ string_of_int (k + 1)) ]))
  @ List.init m (fun k -> let o = k + 1 in (rel "order", [ vint o; vint ((o * 13 mod c) + 1); vint ((o * 37 mod 100) + 1) ]))

let med name f = Benchlib.measure "cgproto" name 0 (fun () -> ignore (Sys.opaque_identity (f ())))

let () =
  Gcconf.apply ();
  let dir = Sys.argv.(1) in
  let only = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  let want n = match only with None -> true | Some o -> o = n in
  let run name file state0 inputs variants =
    let p = Elab.compile (read_file file) in
    let state = C.add_facts state0 [] in
    let cold = C.ist_new fuel p.Elab.prog state in
    let warm_in = [ (rel "request", [ vint 1_999_999_999; vstr "GET"; vstr "/warm" ]); (rel "tick", [ vint 1_999_999_999 ]) ] in
    let i = match C.ist_tick cold warm_in with Some (((i, _), _), _) when C.db_eqb (C.ist_db i) state -> i | _ -> cold in
    let ref_s, ref_a, ref_d, ref_o =
      match C.ist_tick i inputs with Some (((i', a), d), o) -> ((C.ist_db i'), a, d, o) | None -> failwith "fuel" in
    List.iter (fun (vname, f) ->
        let s', a, d, o = f () in
        let ok = C.db_eqb o ref_o && C.db_eqb a ref_a && C.db_eqb d ref_d && C.db_eqb s' ref_s in
        if not ok then begin
          let pr l = String.concat "; " (List.map (fun (r, vs) -> r ^ "(" ^ String.concat "," (List.map Zint.show_value vs) ^ ")") l) in
          Printf.printf "MISMATCH %s %s\nref: %s\ngot: %s\nadds %d/%d dels %d/%d\n%!" name vname (pr ref_o) (pr o)
            (List.length a) (List.length ref_a) (List.length d) (List.length ref_d);
          exit 2
        end)
      variants;
    Printf.printf "--- %s: all variants equal ist_tick (%d outputs)\n%!" name (List.length ref_o);
    med (name ^ " ist_tick (server path)") (fun () -> C.ist_tick i inputs);
    List.iter (fun (vname, f) -> med (name ^ " " ^ vname) f) variants
  in
  if want "todo-get-1000" then begin
    let state = C.add_facts (todos 1000) [] in
    let st = Todo.load state in
    run "todo-get-1000" (dir ^ "/app.ol") (todos 1000) (get "/")
      [ ("G0", fun () -> Todo.g0 state (get "/"));
        ("G1", fun () -> let (_, a, d, o) = Todo.g1 st (get "/") in (state, a, d, o));
        ("G1 (++ flattened, escape in one pass)", fun () -> Todo.fast := true; let (_, a, d, o) = Todo.g1 st (get "/") in Todo.fast := false; (state, a, d, o)) ]
  end;
  if want "todo-post-1000" then begin
    let state = C.add_facts (todos 1000) [] in
    let st = Todo.load state in
    let inp = [ (rel "request", [ rid; vstr "POST"; vstr "/add" ]); (rel "form", [ rid; vstr "title"; vstr "New item" ]); (rel "tick", [ rid ]) ] in
    run "todo-post-1000" (dir ^ "/app.ol") (todos 1000) inp
      [ ("G0", fun () -> Todo.g0 state inp);
        ("G1", fun () -> let (st', a, d, o) = Todo.g1 st inp in (st'.Todo.db, a, d, o)) ]
  end;
  if want "reach-200" then begin
    let state = C.add_facts (reach_edges 200) [] in
    let st = Reach.load state in
    run "reach-200" (dir ^ "/suite/reach.ol") (reach_edges 200) reach_in
      [ ("G0", fun () -> Reach.g0 state reach_in); ("G1", fun () -> let (_, a, d, o) = Reach.g1 st reach_in in ([], a, d, o)); ("G1+mut", fun () -> let (_, a, d, o) = Reach.g1m st reach_in in ([], a, d, o)) ]
  end;
  if want "report-300x1500" then begin
    let state = C.add_facts (report_state 300 1500) [] in
    let st = Report.load state in
    run "report-300x1500" (dir ^ "/suite/report.ol") (report_state 300 1500) (get "/report")
      [ ("G0", fun () -> Report.g0 state (get "/report")); ("G1", fun () -> let (_, a, d, o) = Report.g1 st (get "/report") in ([], a, d, o)) ]
  end
