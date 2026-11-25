(* bench/apps: small requests against growing, retained application state.
   Tests/builds run directly; every timed invocation must go through benchq.
   The native controls deliberately use application-specific indexes. *)
module C = Oc_core
let vi n = C.VInt (Zint.z_of_int n)
let vs s = C.VStr s
let vb b = C.VBool b
let fact r xs = Lexer.intern r, xs
let norm = C.norm
let fuel = 1_000_000
let require why = function Some x -> x | None -> failwith why
let same why a b = if not (C.db_eqb a b) then failwith why
let read_file path =
  let ch = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in ch)
    (fun () -> really_input_string ch (in_channel_length ch))

type action =
  | Inbox of int | Mark of int * bool
  | Sales of int | Price of int * int
  | Adjust of int * int
  | Poll of int * int | Lease of int * bool
  | Access of string * string | Grant of string * string * bool
  | Tally | Close of int * bool | Stats of int | Amount of int * int
  | Page of int | Publish of int | Retract of int | Lookup of int
  | Author of int | Post of int * int

let title p = Printf.sprintf "Post %d" p
let input rid = function
  | Inbox u -> [fact "inbox" [rid; vi u]]
  | Mark (m,b) -> [fact "mark_read" [rid; vi m; vb b]]
  | Sales u -> [fact "sales" [rid; vi u]]
  | Price (o,a) -> [fact "set_price" [rid; vi o; vi a]]
  | Adjust (s,d) -> [fact "adjust" [rid; vi s; vi d]]
  | Poll (q,t) -> [fact "poll" [rid; vi q; vi t]]
  | Lease (j,b) -> [fact "set_lease" [rid; vi j; vb b]]
  | Access (u,d) -> [fact "access" [rid; vs u; vs d]]
  | Grant (g,d,b) -> [fact "set_grant" [rid; vs g; vs d; vb b]]
  | Tally -> [fact "tally" [rid]]
  | Close (o,b) -> [fact "set_closed" [rid; vi o; vb b]]
  | Stats c -> [fact "stats" [rid; vi c]]
  | Amount (o,a) -> [fact "set_amount" [rid; vi o; vi a]]
  | Page g -> [fact "page" [rid; vi g]]
  | Publish p -> [fact "publish" [rid; vi p; vi (10*p); vs (title p)]]
  | Retract p -> [fact "retract" [rid; vi p]]
  | Lookup c -> [fact "lookup" [rid; vi c]]
  | Author u -> [fact "author" [rid; vi u]]
  | Post (p,u) -> [fact "publish" [rid; vi p; vi u; vi (10*p); vs (title p)]]

type native = { act: C.value -> action -> C.db; snapshot: unit -> C.db }
type fixture = { app: string; trace: action array; native: unit -> native }
let ack rid b = [fact "acknowledged" [rid; vb b]]
let selected n = List.sort_uniq compare [0; n / 2; n - 1]
let rows n f = List.init n f

let inbox n changing =
  let size = 32 * n in
  let trace = if changing then
      [Mark (1,true); Inbox 0; Mark (1,false); Inbox 0; Mark (size,true)]
    else List.map (fun u -> Inbox u) (selected n @ [n]) in
  {app="inbox"; trace=Array.of_list trace; native=(fun () ->
    let seen = Array.init size (fun i -> i mod 2 = 0) in
    let bodies = Array.init size (fun i -> Printf.sprintf "Notification %d <review>" i) in
    let act rid = function
      | Inbox u -> if u < 0 || u >= n then [] else
          List.filter_map (fun m -> if seen.(m) then None
            else Some (fact "item" [rid; vi m; vs bodies.(m)]))
            (rows 32 (fun k -> 32*u+k)) |> norm
      | Mark (m,b) -> let ok = m >= 0 && m < size in
          if ok then seen.(m) <- b; ack rid ok
      | _ -> assert false in
    let snapshot () = norm (rows size (fun m ->
        fact "notification" [vi m; vi (m/32); vs bodies.(m)]) @
      List.filter_map (fun m -> if seen.(m) then Some (fact "receipt" [vi m]) else None)
        (rows size Fun.id)) in
    {act; snapshot})}

let amount i = (i mod 7 + 1) * 10
let sales n changing =
  let size = 40 * n in
  let trace = if changing then
      [Price (0,200); Sales 0; Price (0,amount 0); Sales 0;
       Price (0,-1); Price (size,10)]
    else List.map (fun u -> Sales u) (selected n @ [n]) in
  {app="sales"; trace=Array.of_list trace; native=(fun () ->
    let prices = Array.init size amount in
    let totals = Array.init n (fun _ -> Array.make 4 0) in
    Array.iteri (fun i a -> totals.(i/40).(i mod 4) <- totals.(i/40).(i mod 4) + a) prices;
    let act rid = function
      | Sales c -> if c < 0 || c >= n then [] else
          norm (rows 4 (fun s -> fact "total" [rid; vi s; vi totals.(c).(s)]))
      | Price (o,a) -> let ok = o >= 0 && o < size && a >= 0 in
          if ok then begin
            totals.(o/40).(o mod 4) <- totals.(o/40).(o mod 4) + a - prices.(o);
            prices.(o) <- a
          end; ack rid ok
      | _ -> assert false in
    let snapshot () = norm (rows size (fun i ->
      fact "purchase" [vi i; vi (i/40); vi (i mod 4); vi prices.(i)])) in
    {act; snapshot})}

let stock n =
  let size = 40 * n in
  let trace = List.concat_map (fun s ->
    [Adjust (s,-1); Adjust (s,1); Adjust (s,-101); Adjust (s,0)]) (selected size)
    @ [Adjust (size,1)] in
  {app="stock"; trace=Array.of_list trace; native=(fun () ->
    let quantities = Array.make size 100 in
    let act rid = function
      | Adjust (s,d) ->
          let exists = s >= 0 && s < size in
          let ok = exists && quantities.(s) + d >= 0 in
          if ok then quantities.(s) <- quantities.(s) + d;
          [fact "adjusted" [rid; vb ok; vi (if exists then quantities.(s) else -1)]]
      | _ -> assert false in
    let snapshot () = norm (rows size (fun s -> fact "stock" [vi s; vi quantities.(s)])) in
    {act; snapshot})}

let jobs n mode =
  let size = 40 * n in
  let deadlines = Array.init size (fun j -> if j < 32 then 100 else 1_000_000 + j) in
  let shuffled = Sys.getenv_opt "APPBENCH_JOBS_SHUFFLE" = Some "1" in
  if shuffled then begin
    let rng = Random.State.make [|20261125|] in
    for i = size - 1 downto 1 do
      let j = Random.State.int rng (i + 1) in
      let saved = deadlines.(i) in
      deadlines.(i) <- deadlines.(j);
      deadlines.(j) <- saved
    done
  end;
  let due j = deadlines.(j) in
  let trace = match mode with
    | "jobs-claim" -> [Lease (1,true); Poll (1,1000); Lease (1,false); Poll (1,1000); Lease (size,true)]
    | _ ->
      let cutoff = match mode with
        | "jobs-idle" -> 0
        | "jobs-backlog" ->
          (match Sys.getenv_opt "APPBENCH_JOBS_CUTOFF" with
           | Some t -> int_of_string t
           | None -> 1_000_000 + 3 * size / 4 - 1)
        | _ -> 1000 in
      List.map (fun q -> Poll (q, cutoff)) [0;1;2;7;8] in
  {app="jobs"; trace=Array.of_list trace; native=(fun () ->
    let leased = Array.init size (fun j -> j < 32 && j mod 4 = 0) in
    (* Lists sorted by deadline: idle polls stop at the first future job. *)
    let queues = Array.init 8 (fun q ->
      let ids = rows ((size-1-q)/8+1) (fun k -> q+8*k) in
      if shuffled then List.stable_sort (fun a b -> compare (due a) (due b)) ids else ids) in
    let act rid = function
      | Poll (q,t) ->
          let rec gather = function
            | [] -> []
            | j::_ when due j > t -> []
            | j::js -> if leased.(j) then gather js
                else fact "ready" [rid; vi j] :: gather js in
          if q < 0 || q >= 8 then [] else norm (gather queues.(q))
      | Lease (j,b) -> let ok = j >= 0 && j < size in
          if ok then leased.(j) <- b; ack rid ok
      | _ -> assert false in
    let snapshot () = norm (rows size (fun j -> fact "job" [vi j; vi (j mod 8); vi (due j)]) @
      List.filter_map (fun j -> if leased.(j) then Some (fact "lease" [vi j]) else None)
        (rows size Fun.id)) in
    {act; snapshot})}

let group t g = Printf.sprintf "tenant-%d/group-%d" t g
let user t u = Printf.sprintf "tenant-%d/user-%d" t u
let document t = Printf.sprintf "tenant-%d/report" t
let permissions n changing =
  let trace = if changing then
      [Grant (group 0 7,document 0,false); Access (user 0 0,document 0);
       Grant (group 0 7,document 0,true); Access (user 0 0,document 0);
       Access (user 0 1,document 0)]
    else List.map (fun t -> Access (user t 0,document t)) (selected n) @
      [Access (user 0 1,document 0); Access (user 0 0,document n); Access ("missing",document 0)] in
  {app="permissions"; trace=Array.of_list trace; native=(fun () ->
    let members = Hashtbl.create (4*n) and parents = Hashtbl.create (8*n)
    and grants = Hashtbl.create n and denies = Hashtbl.create n in
    for t = 0 to n-1 do
      for u = 0 to 3 do Hashtbl.add members (user t u) (group t 0) done;
      for g = 0 to 7 do Hashtbl.add parents (group t g) (group t (if g=7 then 3 else g+1)) done;
      Hashtbl.add grants (group t 7,document t) ();
      Hashtbl.add denies (user t 1,document t) ()
    done;
    let act rid = function
      | Access (u,d) ->
          let visited = Hashtbl.create 8 in
          let rec walk = function
            | [] -> false
            | g::rest when Hashtbl.mem visited g -> walk rest
            | g::rest -> Hashtbl.add visited g ();
                Hashtbl.mem grants (g,d) || walk (Hashtbl.find_all parents g @ rest) in
          let ok = not (Hashtbl.mem denies (u,d)) && walk (Hashtbl.find_all members u) in
          [fact "decision" [rid; vb ok]]
      | Grant (g,d,b) -> if b then Hashtbl.replace grants (g,d) () else Hashtbl.remove grants (g,d);
          ack rid true
      | _ -> assert false in
    let snapshot () = norm (
      Hashtbl.fold (fun u g xs -> fact "member" [vs u;vs g]::xs) members [] @
      Hashtbl.fold (fun c g xs -> fact "parent" [vs c;vs g]::xs) parents [] @
      Hashtbl.fold (fun (g,d) () xs -> fact "grant" [vs g;vs d]::xs) grants [] @
      Hashtbl.fold (fun (u,d) () xs -> fact "deny" [vs u;vs d]::xs) denies []) in
    {act; snapshot})}

(* The shapes real programs use (2026-11-16): 100N rows each, so scales
   10/100/1000 are 1k/10k/100k rows. *)

(* A global count() and sum() of the open lines; one line opens or closes. *)
let tally n changing =
  let size = 100 * n in
  let trace = if changing then [Close (1,true); Tally; Close (1,false); Tally; Close (size,true)]
    else [Tally; Tally; Tally; Tally] in
  {app="tally"; trace=Array.of_list trace; native=(fun () ->
    let closed = Array.init size (fun i -> i mod 10 = 0) in
    let count = ref 0 and total = ref 0 in
    Array.iteri (fun i c -> if not c then (incr count; total := !total + amount i)) closed;
    let act rid = function
      | Tally -> [fact "counted" [rid; vi !count; vi !total]]
      | Close (o,b) -> let ok = o >= 0 && o < size in
          if ok && closed.(o) <> b then begin
            let d = if b then -1 else 1 in
            count := !count + d; total := !total + d * amount o; closed.(o) <- b
          end; ack rid ok
      | _ -> assert false in
    let snapshot () = norm (rows size (fun i -> fact "line" [vi i; vi (i mod n); vi (amount i)]) @
      List.filter_map (fun i -> if closed.(i) then Some (fact "closed" [vi i]) else None) (rows size Fun.id)) in
    {act; snapshot})}

(* count/sum/min/max per account, kept for every account (N accounts of
   100 lines); one amount changes. *)
let ledger n profile =
  let size = 100 * n in
  let trace = match profile with
    | `Read -> List.map (fun c -> Stats c) (selected n @ [n])
    | `Spread ->
      (* Accumulate distinct group updates long enough to compact their
         overlays, then restore every original amount for the next cycle. *)
      let count = min n 96 in
      let ids = List.init count (fun i -> i * (n - 1) / max 1 (count - 1)) in
      List.map (fun id -> Amount (id,1000)) ids @ [Stats (n-1)] @
      List.map (fun id -> Amount (id,amount id)) ids @ [Stats (n-1)]
    | (`First | `Last) as position ->
      let id = if position = `Last then size - 1 else 0 in
      let account = id mod n in
      [Amount (id,1000); Stats account; Amount (id,amount id); Stats account; Amount (id,-1); Amount (size,10)]
  in
  {app="ledger"; trace=Array.of_list trace; native=(fun () ->
    let prices = Array.init size amount in
    let totals = Array.make n 0 in
    Array.iteri (fun i a -> totals.(i mod n) <- totals.(i mod n) + a) prices;
    let act rid = function
      | Stats c -> if c < 0 || c >= n then [] else begin
          (* min/max from the account's own 100 lines: O(group) *)
          let lo = ref max_int and hi = ref min_int in
          for k = 0 to 99 do let a = prices.(c + k*n) in
            if a < !lo then lo := a; if a > !hi then hi := a done;
          [fact "figures" [rid; vi 100; vi totals.(c); vi !lo; vi !hi]] end
      | Amount (o,a) -> let ok = o >= 0 && o < size && a >= 0 in
          if ok then begin
            totals.(o mod n) <- totals.(o mod n) + a - prices.(o); prices.(o) <- a
          end; ack rid ok
      | _ -> assert false in
    let snapshot () = norm (rows size (fun i -> fact "line" [vi i; vi (i mod n); vi prices.(i)])) in
    {act; snapshot})}

(* Pages of 20 posts, newest first; the newest post comes and goes. *)
module Recent = Map.Make (struct type t = int * int let compare = compare end)
let feed n changing =
  let size = 100 * n in
  let trace = if changing then [Publish size; Page 0; Retract size; Page 0; Retract size; Publish 0]
    else [Page 0; Page 1; Page 2; Page (size / 40); Page (size / 20 - 1); Page (size / 20)] in
  {app="feed"; trace=Array.of_list trace; native=(fun () ->
    (* an ordered index on (-at, pid): a page reads 20g+20 entries *)
    let posts = ref (List.fold_left (fun m p -> Recent.add (-10*p, p) (title p) m) Recent.empty (rows size Fun.id)) in
    let present = Hashtbl.create size in
    for p = 0 to size - 1 do Hashtbl.replace present p () done;
    let act rid = function
      | Page g -> if g < 0 || 20 * g >= Hashtbl.length present then [] else
          Recent.to_seq !posts |> Seq.drop (20*g) |> Seq.take 20
          |> Seq.mapi (fun k ((_,p),s) -> fact "entry" [rid; vi (20*g+k); vi p; vs s])
          |> List.of_seq |> norm
      | Publish p -> let ok = not (Hashtbl.mem present p) in
          if ok then (Hashtbl.replace present p (); posts := Recent.add (-10*p, p) (title p) !posts);
          ack rid ok
      | Retract p -> let ok = Hashtbl.mem present p in
          if ok then (Hashtbl.remove present p; posts := Recent.remove (-10*p, p) !posts);
          ack rid ok
      | _ -> assert false in
    let snapshot () = norm (Recent.fold (fun (t,p) s xs -> fact "post" [vi p; vi (-t); vs s] :: xs) !posts []) in
    {act; snapshot})}

(* The feed's page beside each author's post count and latest post (100
   posts per author, post p by author p mod N); the newest post comes and
   goes. A page and a count are each read right after a write and one
   request later. *)
module ISet = Set.Make (Int)
let blog n changing =
  let size = 100 * n in
  let trace = if changing then
      [Post (size,0); Page 0; Author 0; Retract size; Author 0; Page 0; Retract size; Post (0,0)]
    else [Page 0; Author 0; Page 1; Author (n/2); Page 2; Author (n-1); Page (size / 20); Author n] in
  {app="blog"; trace=Array.of_list trace; native=(fun () ->
    (* an ordered index on (-at, pid) for pages; per author, the set of times *)
    let posts = ref (List.fold_left (fun m p -> Recent.add (-10*p, p) (p mod n, title p) m)
      Recent.empty (rows size Fun.id)) in
    let present = Hashtbl.create size in
    for p = 0 to size - 1 do Hashtbl.replace present p (p mod n, 10*p) done;
    let times = Hashtbl.create n in
    let at u = Option.value ~default:ISet.empty (Hashtbl.find_opt times u) in
    for p = 0 to size - 1 do Hashtbl.replace times (p mod n) (ISet.add (10*p) (at (p mod n))) done;
    let act rid = function
      | Page g -> if g < 0 || 20 * g >= Hashtbl.length present then [] else
          Recent.to_seq !posts |> Seq.drop (20*g) |> Seq.take 20
          |> Seq.mapi (fun k ((_,p),(u,s)) -> fact "entry" [rid; vi (20*g+k); vi p; vi u; vs s])
          |> List.of_seq |> norm
      | Author u -> let ts = at u in if ISet.is_empty ts then [] else
          [fact "posted" [rid; vi (ISet.cardinal ts); vi (ISet.max_elt ts)]]
      | Post (p,u) -> let ok = not (Hashtbl.mem present p) in
          if ok then begin
            Hashtbl.replace present p (u, 10*p); Hashtbl.replace times u (ISet.add (10*p) (at u));
            posts := Recent.add (-10*p, p) (u, title p) !posts
          end; ack rid ok
      | Retract p -> (match Hashtbl.find_opt present p with
          | Some (u, t) ->
              Hashtbl.remove present p; Hashtbl.replace times u (ISet.remove t (at u));
              posts := Recent.remove (-t, p) !posts; ack rid true
          | None -> ack rid false)
      | _ -> assert false in
    let snapshot () = norm (Recent.fold (fun (t,p) (u,s) xs -> fact "post" [vi p; vi u; vi (-t); vs s] :: xs) !posts []) in
    {act; snapshot})}

(* One customer's purchases with product names (10N customers with 10
   purchases each, 100 products), the same join in a good and a bad order. *)
let join n good =
  let customers = 10 * n and size = 100 * n in
  let cid o = o mod customers and pid o = 7 * o mod 100 in
  let name k = Printf.sprintf "Product %d" k in
  {app=(if good then "join_good" else "join_bad");
   trace=Array.of_list (List.map (fun c -> Lookup c) (selected customers @ [customers]));
   native=(fun () ->
    let bought = Array.make customers [] in
    for o = size - 1 downto 0 do bought.(cid o) <- o :: bought.(cid o) done;
    let act rid = function
      | Lookup c -> if c < 0 || c >= customers then [] else
          norm (List.map (fun o -> fact "bought" [rid; vi o; vs (name (pid o))]) bought.(c))
      | _ -> assert false in
    let snapshot () = norm (rows customers (fun c -> fact "customer" [vi c; vi (c mod 4)]) @
      rows size (fun o -> fact "purchase" [vi o; vi (cid o); vi (pid o)]) @
      rows 100 (fun k -> fact "product" [vi k; vs (name k)])) in
    {act; snapshot})}

let profiles = ["inbox-read"; "inbox-change"; "sales-read"; "sales-change";
  "stock-change"; "jobs-idle"; "jobs-ready"; "jobs-backlog"; "jobs-claim"; "acl-read"; "acl-revoke";
  "tally-read"; "tally-change"; "ledger-read"; "ledger-change"; "ledger-change-last"; "ledger-change-spread";
  "feed-read"; "feed-change";
  "join-good"; "join-bad"; "blog-read"; "blog-change"]
let fixture name n = match name with
  | "tally-read" -> tally n false | "tally-change" -> tally n true
  | "ledger-read" -> ledger n `Read | "ledger-change" -> ledger n `First
  | "ledger-change-last" -> ledger n `Last | "ledger-change-spread" -> ledger n `Spread
  | "feed-read" -> feed n false | "feed-change" -> feed n true
  | "blog-read" -> blog n false | "blog-change" -> blog n true
  | "join-good" -> join n true | "join-bad" -> join n false
  | "inbox-read" -> inbox n false | "inbox-change" -> inbox n true
  | "sales-read" -> sales n false | "sales-change" -> sales n true
  | "stock-change" -> stock n
  | "jobs-idle" | "jobs-ready" | "jobs-backlog" | "jobs-claim" -> jobs n name
  | "acl-read" -> permissions n false | "acl-revoke" -> permissions n true
  | _ -> failwith ("unknown profile: " ^ name)

type engine = {
  step: C.value -> action -> C.db -> C.db;
  dump: unit -> C.db;
  delta: unit -> (C.db * C.db) option;
  cache_stats: unit -> int * int * int;
  rec_stats: unit -> int * int;
  drop_indexes: unit -> unit;
}
let no_cache () = 0,0,0
let no_rec () = 0,0
let no_drop () = ()
exception Refused of string
(* OL_WASM_ORDER=0: the skip path on the rule bodies as written (for A/B) *)
let wasm_order = Sys.getenv_opt "OL_WASM_ORDER" <> Some "0"
(* the rules GirOrder.ord_prog puts in another order *)
let reordered p =
  let q = C.ord_prog p in
  let moved a b = List.fold_left2 (fun n (r : C.rule) (r' : C.rule) -> if r.C.body == r'.C.body then n else n + 1) 0 a b in
  moved (List.concat p.C.strata) (List.concat q.C.strata) + moved p.C.next_rules q.C.next_rules
let engine backend p initial f =
  let delta = ref None in
  match backend with
  | "native" -> let n = f.native () in
      {step=(fun rid a _ -> n.act rid a); dump=n.snapshot; delta=(fun () -> None);
       cache_stats=no_cache; rec_stats=no_rec; drop_indexes=no_drop}
  | "ref" -> let state = ref initial in
      {step=(fun _ _ ins -> let s,o = require "reference tick exhausted fuel" (C.tick fuel p !state ins) in
         state:=s; o); dump=(fun () -> !state); delta=(fun () -> None);
       cache_stats=no_cache; rec_stats=no_rec; drop_indexes=no_drop}
  | "incr" -> let state = ref (C.ist_new_secondary (Secondary_config.rows ()) fuel p initial) in
      let tick = if Appincrprof.enabled then Appincrprof.step else C.ist_tick in
      {step=(fun _ _ ins -> let (((s,a),d),o) = require "incremental tick bailed" (tick !state ins) in
         state:=s; delta:=Some (a,d); o);
       dump=(fun () -> (C.ist_db !state)); delta=(fun () -> !delta);
       cache_stats=(fun () -> let cache=(!state).C.ist_secondary in
         List.length cache, List.length (List.filter (fun e -> Option.is_some e.C.se_table) cache), C.secondary_used cache);
       rec_stats=(fun () -> let parts=(!state).C.ist_rec in List.length parts, List.fold_left (fun n (_,q) -> n + q.C.rp_size) 0 parts);
       drop_indexes=(fun () -> state:={!state with C.ist_secondary=[]; C.ist_rec=[]})}
  | "wasm" ->
      if not Gir_hook.enabled then failwith "wasm requires OL_GEN=1";
      if not Wasmrt.available then raise (Refused "Wasmtime unavailable");
      (* OL_WASM_LIB=proved with no fusion (run.sh's wasm-proved): the
         module of GirWasmEntry.wasm_compile, as the server's proved profile *)
      (* gend's code [k] (gendko's when [kk]); with OL_WASM_SYMBOLS=1, that
         code of the renamed program under [k] (Girwasm.prepare_delta_symbols) *)
      let prep_delta kk k = Girwasm.with_extrema p fuel k (fun () -> Girwasm.with_access p fuel k (fun () ->
        if Girwasm.symbols_on then Girwasm.prepare_delta_symbols ~kk p fuel k
        else Girwasm.prepare_carried (C.gendo_prog p) k)) in
      let k, prepared = if Girwasm.theorem_profile then
          (match C.wasm_compile fuel p with
           | Some w -> w.C.wp_code, Girwasm.prepare_carried ~theorem:w p w.C.wp_code
           | None -> raise (Refused "the proved Wasm profile refuses this program"))
        else if Girwasm.skip_on then
          (* OL_WASM_SKIP=1: GirOrder.genwo's code, the server's KW (rule
             bodies in NextOrder.sord_rule's static order, then strata
             skipping and equality indexes on relations the program never
             changes; GirOrder.genwo_tick_spec). OL_WASM_ORDER=0:
             GirIndex.genwx's, on the bodies as written. OL_WASM_IX=0:
             GirSkipW.genw's on the program as written. OL_WASM_IX=all:
             indexes on every flat state relation (GirOrder.genwo_by true,
             or GirIndex.genwx_by true with OL_WASM_ORDER=0). *)
          (match Sys.getenv_opt "OL_WASM_IX" with
           (* OL_WASM_DELTA=1 (run.sh's wasm-delta, wasm-delta-fused):
              GirDeltaOrder.gendo's code (GirDelta.gendx after reordering next
              rules to read this tick's inputs first), delta states as a base and two
              overlays; with OL_WASM_IX=0 GirDelta.gend's *)
           | _ when Girwasm.delta_on && Sys.getenv_opt "OL_WASM_IX" = Some "0" ->
             (match C.gend fuel p with
              | Some k -> k, Girwasm.prepare_carried p k
              | None -> raise (Refused "gend does not cover this program"))
           | _ when Girwasm.delta_on ->
             (* the server's priority (server.ml's gen_mode, Girwasm.prepare_server):
                unless OL_WASM_AGG=0, GirDeltaAgg.genda's code (gendo's for the
                program without its served count and sum aggregates, their fold
                heads kept in carried stores) when it serves an aggregate; else,
                unless OL_WASM_PAGE=0, GirDeltaPage.gendko's (gendo's with kept
                ordered lists for pages) when it covers the program; else gendo's *)
             if Sys.getenv_opt "OL_WASM_PAGE_DIAG" = Some "1" then
               Printf.printf "APPBENCH_PAGES %d\n%!" (C.gendko_pages p);
             let served = if Girwasm.agg_on then List.length (C.saggs p) else 0 in
             Printf.printf "APPBENCH_AGG served=%d\n%!" served;
             (* with OL_WASM_PAGE=0, GirDeltaAgg.genda (stores on gendo's code) *)
             (match (if served > 0 then (if Girwasm.page_on then C.gendak fuel p else C.genda fuel p) else None) with
              | Some k -> Printf.printf "APPBENCH_DELTA code=%s\n%!" (if Girwasm.page_on then "gendak" else "genda");
                  k, Girwasm.with_extrema p fuel k (fun () -> Girwasm.prepare_carried
                    ?sts:(if Girwasm.page_on then C.gendak_sts fuel p else C.genda_sts p) (C.genda_prog p) k)
              | None ->
              match (if Girwasm.page_on then C.gendko fuel p else None) with
              | Some k -> Printf.printf "APPBENCH_DELTA code=gendko\n%!";
                  k, prep_delta true k
              | None ->
              match C.gendo fuel p with
              | Some k -> Printf.printf "APPBENCH_DELTA code=gendo\n%!";
                  k, prep_delta false k
              | None -> raise (Refused "gendo does not cover this program"))
           | _ when Girwasm.symbols_on ->
             (* OL_WASM_SYMBOLS=1: the renamed program's module under the
                program's own genwo code (genwx's with OL_WASM_ORDER=0;
                Girwasm.prepare_symbols) *)
             (match (if wasm_order then C.genwo fuel p else C.genwx fuel p) with
              | Some k -> k, Girwasm.prepare_symbols ~order:wasm_order p fuel
              | None -> raise (Refused "genwo does not cover this program"))
           | Some "0" ->
             (match C.genw fuel p with
              | Some k -> k, Girwasm.prepare_carried p k
              | None -> raise (Refused "genw does not cover this program"))
           | ix -> let all = ix = Some "all" in
             (* the skip path's module (#295, Girwasm.prepare_skip): the
                proved composition's when it compiles the program, else
                the code at OL_WASM_LIB's library; OL_WASM_IX=all has no
                composition (indexes on relations the program changes) *)
             let prepare order q k =
               if all then (Girwasm.skip_module := "fallback: OL_WASM_IX=all: no composition"; Girwasm.prepare_carried q k)
               else Girwasm.prepare_skip ~order fuel p q k in
             let r = if wasm_order then begin
               Printf.printf "APPBENCH_ORDER reordered_rules=%d\n%!" (reordered p);
               match C.genwo_by all fuel p with
               | Some k -> Girwasm.proved_cover_diag fuel p k; k, prepare true (C.ix_prog_by all (C.ord_prog p)) k
               | None -> raise (Refused "genwo does not cover this program")
             end else
               match C.genwx_by all fuel p with
               | Some k -> Girwasm.proved_cover_diag ~order:false fuel p k; k, prepare false (C.ix_prog_by all p) k
               | None -> raise (Refused "genwx does not cover this program") in
             Printf.printf "APPBENCH_SKIP_MODULE %s\n%!" !Girwasm.skip_module;
             r)
        else match C.genh_checked fuel p with
          | Some k -> k, Girwasm.prepare_carried p k
          | None -> raise (Refused "genh_checked does not cover this program") in
      (match prepared with Ok (_, _, Some (Girwasm.Extrema _), _) ->
         let stores = List.filter (fun a -> match C.sa_fk a with
           | C.FMin _ | C.FMax _ -> true | _ -> false) (C.extreme_stores p) in
         Printf.printf "APPBENCH_EXTREMA served=%d\n%!" (List.length stores)
       | Ok (_, _, Some (Girwasm.Access (_,stores)), _) ->
         List.iter (fun s -> Printf.printf "APPBENCH_INDEX relation=%s columns=%s\n%!"
           s.C.access_src (String.concat "," (List.map string_of_int s.C.access_order))) stores
       | _ -> ());
      (match Result.bind prepared (fun x -> Girwasm.register_prepared x) with
       | Ok () -> () | Error e -> raise (Refused e));
      List.iter (fun (kind,code) ->
        if Gir_hook.find kind (Obj.repr code) = None then failwith "missing Wasm hook")
        [Gir_hook.Load,k.C.gk_load; Gir_hook.Step,k.C.gk_step; Gir_hook.Dump,k.C.gk_dump];
      let tabs = ref (require "Wasm load bailed" (C.genc_load k initial)) in
      if Gir_hook.carried (List.map Obj.repr !tabs) <> Gir_hook.Native_tabs then
        failwith "Wasm load returned reference tables";
      {step=(fun _ _ ins -> let (((t,a),d),o) = require "Wasm tick bailed (no fallback)" (C.genc_tick k !tabs ins) in
         tabs:=t; delta:=Some (a,d); o);
       dump=(fun () -> require "Wasm dump bailed" (C.genc_dump k !tabs)); delta=(fun () -> !delta);
       cache_stats=no_cache; rec_stats=no_rec; drop_indexes=no_drop}
  | _ -> failwith "backend must be native|ref|incr|wasm"

let measure ticks cycle =
  let reps = ref 1 in
  let sample count =
    let start = Unix.gettimeofday () in
    for _ = 1 to count do cycle () done;
    Unix.gettimeofday () -. start in
  let rec calibrate () =
    let elapsed = sample !reps in
    if elapsed < 0.02 && !reps < 1 lsl 20 then (reps := !reps * 2; calibrate ())
    else elapsed in
  let elapsed = calibrate () in
  let count = if elapsed /. float !reps > 0.5 then 3 else 11 in
  let samples = Array.init count (fun _ -> sample !reps *. 1e6 /. float (!reps * ticks)) in
  Array.sort compare samples;
  samples.(count/2), samples.(0), !reps, count

let with_rid rid out = List.map (fun (r,xs) -> match xs with
  | _::tail -> r,rid::tail | [] -> failwith "output without request ID") out

let run backend name n check_only =
  let f = fixture name n in
  let oracle = f.native () in
  let initial = oracle.snapshot () in
  Elab.proving := false;
  let source = Option.value ~default:("bench/apps/"^f.app^".ol") (Sys.getenv_opt "APPBENCH_SOURCE") in
  (match Sys.getenv_opt "APPBENCH_SOURCE", Appincrprof.enabled with
   | None,false -> ()
   | _ -> Printf.printf "APPBENCH_DIAGNOSTIC source=%S incremental_profile=%b reuse_recursive_index=%b\n%!"
       source Appincrprof.enabled Appincrprof.reuse_indexes);
  let p = (Elab.compile ~file:source (read_file source)).Elab.prog in
  (* OL_WASM_IX_DIAG=1: the equality indexes GirIndex.ix_prog adds *)
  if Sys.getenv_opt "OL_WASM_IX_DIAG" = Some "1" then
    List.iter (fun (d : C.reldecl) -> if String.length d.C.rname > 0 && d.C.rname.[0] = '!' then
      Printf.printf "APPBENCH_INDEX %s\n%!" d.C.rname)
      (C.ix_prog_by (Sys.getenv_opt "OL_WASM_IX" = Some "all") (if wasm_order then C.ord_prog p else p)).C.decls;
  let b = engine backend p initial f in
  let diagnostics = not check_only && Sys.getenv_opt "APPBENCH_CACHE_DIAGNOSTICS" = Some "1" in
  let cold_count = ref 0 in
  let step rid a ins =
    if diagnostics && !cold_count < 32 then begin
      incr cold_count;
      let before = Unix.gettimeofday () in
      let out = b.step rid a ins in
      let us = (Unix.gettimeofday () -. before) *. 1e6 in
      let entries,indexes,indexed_rows = b.cache_stats () in
      let parts,part_rows = b.rec_stats () in
      Printf.printf "APPBENCH_COLD tick=%d us=%.3f entries=%d indexes=%d indexed_rows=%d recursive_parts=%d recursive_rows=%d\n%!"
        !cold_count us entries indexes indexed_rows parts part_rows;
      out
    end else b.step rid a ins in
  let state = ref initial and sequence = ref 0 in
  let expected = Array.make (Array.length f.trace) [] in
  let next_id () = incr sequence; vi (2_000_000_000 + !sequence) in
  (* Two complete cycles check restoration, negative paths, and stale caches.
     Validate every intermediate state and both delta directions, not just the
     final state. Dumping is deliberately outside the timed loop. *)
  for cycle = 1 to 2 do
    Array.iteri (fun i a ->
      let rid = next_id () in
      let ins = input rid a in
      let want = oracle.act rid a in
      let s,o = require "reference preflight exhausted fuel" (C.tick fuel p !state ins) in
      let where = Printf.sprintf "%s cycle=%d step=%d" name cycle i in
      same (where ^ ": native/reference output") want o;
      same (where ^ ": native/reference state") (oracle.snapshot ()) s;
      let got = step rid a ins in
      same (where ^ ": backend output") got want;
      same (where ^ ": backend state") (b.dump ()) s;
      (match b.delta () with
       | None -> ()
       | Some (adds,dels) ->
           same (where ^ ": additions") adds (C.fresh s !state);
           same (where ^ ": deletions") dels (C.fresh !state s));
      state:=s; expected.(i)<-want) f.trace;
    same (name ^ ": trace did not restore seed") !state initial
  done;
  let cycle () = Array.iteri (fun i a ->
    let rid = next_id () in
    let ins = input rid a in
    let got = step rid a ins in
    same (name ^ ": timed/warm output") got (with_rid rid expected.(i))) f.trace in
  (* Dumps may flush module caches; warm again after validation. *)
  cycle ();
  if diagnostics then while !cold_count < 32 do cycle () done;
  Appincrprof.reset ();
  (match Sys.getenv_opt "APPBENCH_LOOP_SECONDS" with
   | Some seconds when not check_only ->
       let deadline = Unix.gettimeofday () +. float_of_string seconds in
       while Unix.gettimeofday () < deadline do cycle () done
   | _ -> ());
  let median,minimum,reps,samples = if check_only then (0.,0.,0,0)
    else measure (Array.length f.trace) cycle in
  (* APPBENCH_TICK_US=1: after the batches, each trace position timed on its
     own (median of 11 cycles, 3 when a cycle takes over 0.5s), to tell a
     one-row-change tick from the reads around it. Outputs still checked. *)
  if not check_only && Sys.getenv_opt "APPBENCH_TICK_US" = Some "1" then begin
    let len = Array.length f.trace in
    let count = if median *. float len > 500_000. then 3 else 11 in
    let times = Array.make_matrix len count 0. in
    for c = 0 to count - 1 do
      Array.iteri (fun i a ->
        let rid = next_id () in
        let ins = input rid a in
        let start = Unix.gettimeofday () in
        let got = step rid a ins in
        times.(i).(c) <- (Unix.gettimeofday () -. start) *. 1e6;
        same (name ^ ": per-tick output") got (with_rid rid expected.(i))) f.trace
    done;
    let middle a = let a = Array.copy a in Array.sort compare a; a.(Array.length a / 2) in
    Printf.printf "APPBENCH_TICKS backend=%s profile=%s scale=%d samples=%d us=%s\n%!" backend name n count
      (String.concat "," (Array.to_list (Array.map (fun a -> Printf.sprintf "%.3f" (middle a)) times)))
  end;
  same (name ^ ": final state drift") (b.dump ()) initial;
  if backend="wasm" && !Girwasm.traps <> 0 then failwith "Wasm trapped";
  Printf.printf "APPBENCH backend=%s profile=%s scale=%d facts=%d ticks=%d status=%s median_us=%.3f min_us=%.3f reps=%d samples=%d checked_ticks=%d\n%!"
    backend name n (List.length initial) (Array.length f.trace)
    (if check_only then "checked" else "ok") median minimum reps samples !sequence;
  Appincrprof.report ();
  if diagnostics then begin
    let entries,indexes,indexed_rows = b.cache_stats () in
    let parts,part_rows = b.rec_stats () in
    Gc.full_major ();
    let before = (Gc.stat ()).Gc.live_words * (Sys.word_size / 8) in
    b.drop_indexes ();
    Gc.full_major ();
    let after = (Gc.stat ()).Gc.live_words * (Sys.word_size / 8) in
    (* Keep the evaluator alive across both collections. Payload rows should
       remain reachable; only the secondary cache has been removed. *)
    ignore (Sys.opaque_identity (b.cache_stats ()));
    Printf.printf "APPBENCH_CACHE entries=%d indexes=%d indexed_rows=%d recursive_parts=%d recursive_rows=%d live_bytes=%d without_cache_bytes=%d cache_bytes=%d\n%!"
      entries indexes indexed_rows parts part_rows before after (before-after)
  end

(* Untimed invalidation checks for the production recursive-index memo.
   Queries observe the old state during a mutation tick, as normal OL does. *)
let check_index_cache () =
  Elab.proving := false;
  let p = (Elab.compile {|
input ask(rid: int, root: str)
input insert(child: str, parent: str)
input erase(child: str, parent: str)
state edge(child: str, parent: str) { key child, parent. }
view reachable(rid: int, node: str)
reachable(r, x) :- ask(r, x).
reachable(r, y) :- reachable(r, x), edge(x, y).
output found(rid: int, node: str)
found(r, x) :- reachable(r, x).
next edge(x, y) :- edge(x, y), not erase(x, y).
next edge(x, y) :- insert(x, y).
|}).Elab.prog in
  let seed = norm (List.init 40 (fun t -> fact "edge" [vs (group t 0); vs (group t 1)]) @
    [fact "edge" [vs (group 0 1); vs (group 0 2)]; fact "edge" [vs (group 0 2); vs (group 0 1)]]) in
  let edge op a b = fact op [vs (group 0 a);vs (group 0 b)] in
  let commands = [
    []; [edge "insert" 2 3]; []; [edge "erase" 0 1]; [];
    [edge "insert" 0 1]; []; [edge "insert" 0 1]; [];
    [edge "erase" 2 3; edge "insert" 2 4]; [];
    List.map (fun (_,xs) -> fact "erase" xs) seed @ [edge "erase" 2 4]; [];
    List.map (fun (_,xs) -> fact "insert" xs) seed; []] in
  let ref_state = ref seed and state = ref (C.ist_new fuel p seed) and count = ref 0 in
  Appincrprof.reset ();
  for _ = 1 to 4 do
    List.iter (fun mutations ->
      incr count;
      let inputs = norm (fact "ask" [vi !count;vs (group 0 0)] :: mutations) in
      let next,want = require "cache check reference" (C.tick fuel p !ref_state inputs) in
      let (((s,a),d),out) = require "cache check production" (C.ist_tick !state inputs) in
      same "cache check output after graph edit" out want;
      same "cache check state after graph edit" (C.ist_db s) next;
      same "cache check additions" a (C.fresh next !ref_state);
      same "cache check deletions" d (C.fresh !ref_state next);
      ref_state:=next; state:=s) commands
  done;
  (* The edge relation is retained as a part ([RecIndex]); the older
     whole-list memo stays empty when every recursive stratum takes that path. *)
  if (!state).C.ist_rec = [] then failwith "cache check did not retain a production recursive part";
  Printf.printf "INDEX_CACHE_CHECK ticks=%d passed (inserts, deletions, duplicate insert, same-size replacement, cycles, empty graph, restore)\n%!" !count

let () =
  if Array.length Sys.argv = 2 && Sys.argv.(1)="--list" then
    List.iter print_endline profiles
  else if Array.length Sys.argv = 2 && Sys.argv.(1)="--check-index-cache" then
    check_index_cache ()
  else begin
    if Array.length Sys.argv < 4 || Array.length Sys.argv > 5 then begin
      prerr_endline "usage: appbench native|ref|incr|wasm PROFILE SCALE [--check] (run from repo root)";
      exit 2
    end;
    let backend = Sys.argv.(1) and name = Sys.argv.(2) in
    try
      let n = int_of_string Sys.argv.(3) in
      if n < 1 || n > 100_000 then failwith "scale must be 1..100000";
      let check_only = Array.length Sys.argv=5 in
      if check_only && Sys.argv.(4) <> "--check" then failwith "expected --check";
      run backend name n check_only
    with
    | Refused why ->
        Printf.printf "APPBENCH backend=%s profile=%s scale=%s status=refused reason=%S\n%!" backend name Sys.argv.(3) why;
        exit 3
    | e ->
        Printf.eprintf "APPBENCH backend=%s profile=%s scale=%s status=error reason=%S\n%!"
          backend name Sys.argv.(3) (Printexc.to_string e);
        exit 1
  end
