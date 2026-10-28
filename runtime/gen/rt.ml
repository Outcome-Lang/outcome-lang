(* The runtime of printed GIR programs (TRUSTED; listed in
   research_notes/codegen.md). Each function computes what the primitive
   it prints for computes in [Gir.prim_sem], on the native values the
   printer uses (OCaml [int] for GIR integers, which stay within OCaml's
   63-bit range: every integer result outside it raises [Bail]), or raises
   [Bail] where [prim_sem] is [None]. runtime/test/gir_rt_agrees.ml checks
   them against the extracted [prim_sem]. *)

exception Bail

(* Bounded caches of pure definitions. The printer enables these only for the
   immutable carried-state path; inputs and outputs must never be mutated.
   Equality is exact (no hashes), and a raised Bail never populates a cell. *)
open Girmemo
type memo_cell = (Obj.t array, Obj.t) Girmemo.memo_entry
let memo_alloc_profile = Sys.getenv_opt "GIR_MEMO_PROFILE_ALLOC" = Some "1"
let memo_profile = Sys.getenv_opt "GIR_MEMO_PROFILE" = Some "1" || memo_alloc_profile
let memo_profile_after = match Sys.getenv_opt "GIR_MEMO_PROFILE_AFTER" with
  | Some n -> int_of_string n | None -> 0
let memo_tick = ref 0
type memo_stat = { mutable hits : int; mutable misses : int; mutable reused : int;
  mutable compare_s : float; mutable compute_s : float; mutable reuse_s : float;
  mutable allocated_bytes : float }
let memo_stats : (int, memo_stat) Hashtbl.t = Hashtbl.create 32
let memo_same a b = a == b || a = b
let memo_same_inputs a b =
  let n = Array.length a in
  n = Array.length b && Girindexreuse.same_array Array.unsafe_get memo_same n a b
let memo_same_slots columns globals inputs =
  let n = Array.length columns in
  n = Array.length inputs &&
  Girindexreuse.same_selected Array.unsafe_get Array.unsafe_get memo_same n inputs globals columns
let memo_same_physical_slots columns globals inputs =
  let n = Array.length columns in
  n = Array.length inputs &&
  Girindexreuse.same_selected Array.unsafe_get Array.unsafe_get (==) n inputs globals columns
let memo_capture_slots columns globals =
  let n = Array.length columns in
  let inputs = Array.make n (Obj.repr ()) in
  for i = 0 to n - 1 do inputs.(i) <- globals.(columns.(i)) done;
  inputs
let memo_plain cells index inputs compute =
  let previous = cells.(index) in
  let next = Girmemo.memo_update memo_same_inputs memo_same inputs previous
    Obj.repr compute in
  (* The pure extracted transition completes before the cache is written.
     A raised computation leaves the previous entry intact. *)
  if next != previous then cells.(index) <- next;
  match next with Some cell -> Obj.obj cell.result | None -> assert false
let memo_slots_plain cells index columns globals compute =
  let previous = cells.(index) in
  let next = Girmemo.memo_projected memo_same_slots memo_same columns globals previous
    memo_capture_slots Obj.repr compute in
  if next != previous then cells.(index) <- next;
  match next with Some cell -> Obj.obj cell.result | None -> assert false
let memo_profiled_with same_key capture context cells index query compute =
  if memo_profile && index = 0 then incr memo_tick;
  let profiling = memo_profile && !memo_tick > memo_profile_after in
  let allocated = if profiling && memo_alloc_profile then Gc.allocated_bytes () else 0. in
  let started = if profiling then Girclock.now () else 0. in
  let previous = cells.(index) in
  let hit = ref false and reused = ref false in
  let compared = ref started and computed = ref started in
  let same_inputs context query inputs =
    hit := same_key context query inputs;
    if profiling then begin compared := Girclock.now (); computed := !compared end;
    !hit in
  let same_result a b = reused := memo_same a b; !reused in
  let compute () =
    let boxed = Obj.repr (compute ()) in
    if profiling then computed := Girclock.now ();
    boxed in
  let next = Girmemo.memo_projected same_inputs same_result context query previous capture Fun.id compute in
  if next != previous then cells.(index) <- next;
  let result = match next with Some cell -> cell.result | None -> assert false in
  if profiling then begin
    let finished = Girclock.now () in
    let allocated = if memo_alloc_profile then Gc.allocated_bytes () -. allocated else 0. in
    let stat = match Hashtbl.find_opt memo_stats index with
      | Some stat -> stat
      | None -> let stat = { hits=0; misses=0; reused=0; compare_s=0.; compute_s=0.; reuse_s=0.; allocated_bytes=0. } in
          Hashtbl.add memo_stats index stat; stat in
    if !hit then stat.hits <- stat.hits + 1 else stat.misses <- stat.misses + 1;
    if !reused then stat.reused <- stat.reused + 1;
    stat.compare_s <- stat.compare_s +. !compared -. started;
    stat.compute_s <- stat.compute_s +. !computed -. !compared;
    stat.reuse_s <- stat.reuse_s +. finished -. !computed;
    stat.allocated_bytes <- stat.allocated_bytes +. allocated
  end;
  Obj.obj result
let memo_direct_key () query inputs = memo_same_inputs query inputs
let memo_direct_capture () query = query
let memo_profiled cells index inputs compute =
  memo_profiled_with memo_direct_key memo_direct_capture () cells index inputs compute
let memo_slots_profiled cells index columns globals compute =
  memo_profiled_with memo_same_slots memo_capture_slots columns cells index globals compute
let memo = if memo_profile then memo_profiled else memo_plain
type memo_bank = (Obj.t array, Obj.t) Girmemo.memo_bank
let empty_bank = { recent = None; previous = None }
let memo_variants_direct cells index inputs compute =
  let old = cells.(index) in
  let next = Girmemo.memo_bank_update memo_direct_key memo_same () inputs old
    memo_direct_capture Obj.repr compute in
  if next != old then cells.(index) <- next;
  match next.recent with Some cell -> Obj.obj cell.result | None -> assert false
let memo_variants_plain cells index columns globals compute =
  let old = cells.(index) in
  let next = Girmemo.memo_bank_refresh memo_same_slots memo_same memo_same_physical_slots columns globals old
    memo_capture_slots Obj.repr compute in
  if next != old then cells.(index) <- next;
  match next.recent with Some cell -> Obj.obj cell.result | None -> assert false
let memo_variants_profiled cells index columns globals compute =
  if memo_profile && index = 0 then incr memo_tick;
  let profiling = memo_profile && !memo_tick > memo_profile_after in
  let allocated = if profiling && memo_alloc_profile then Gc.allocated_bytes () else 0. in
  let started = if profiling then Girclock.now () else 0. in
  let old = cells.(index) in
  let hit = ref false and reused = ref false in
  let compared = ref started and computed = ref started in
  let same_key columns globals inputs =
    let same = memo_same_slots columns globals inputs in
    if same then hit := true;
    if profiling then begin compared := Girclock.now (); computed := !compared end;
    same in
  let same_result a b = reused := memo_same a b; !reused in
  let compute () =
    let boxed = Obj.repr (compute ()) in
    if profiling then computed := Girclock.now ();
    boxed in
  let next = Girmemo.memo_bank_refresh same_key same_result memo_same_physical_slots columns globals old
    memo_capture_slots Fun.id compute in
  if next != old then cells.(index) <- next;
  let result = match next.recent with Some cell -> cell.result | None -> assert false in
  if profiling then begin
    let finished = Girclock.now () in
    let allocated = if memo_alloc_profile then Gc.allocated_bytes () -. allocated else 0. in
    let stat = match Hashtbl.find_opt memo_stats index with
      | Some stat -> stat
      | None -> let stat = { hits=0; misses=0; reused=0; compare_s=0.; compute_s=0.; reuse_s=0.; allocated_bytes=0. } in
          Hashtbl.add memo_stats index stat; stat in
    if !hit then stat.hits <- stat.hits + 1 else stat.misses <- stat.misses + 1;
    if !reused then stat.reused <- stat.reused + 1;
    stat.compare_s <- stat.compare_s +. !compared -. started;
    stat.compute_s <- stat.compute_s +. !computed -. !compared;
    stat.reuse_s <- stat.reuse_s +. finished -. !computed;
    stat.allocated_bytes <- stat.allocated_bytes +. allocated
  end;
  Obj.obj result
let memo_slots = if memo_profile then memo_variants_profiled else memo_variants_plain
let () = if memo_profile then at_exit (fun () ->
  let total = Hashtbl.fold (fun _ s sum -> sum +. s.compare_s +. s.compute_s +. s.reuse_s) memo_stats 0. in
  Printf.eprintf "memo profile: %.1f ms after call %d\n" (total *. 1000.) memo_profile_after;
  Hashtbl.fold (fun i s xs -> (s.compare_s +. s.compute_s +. s.reuse_s, i, s) :: xs) memo_stats []
  |> List.sort (fun (a,_,_) (b,_,_) -> Float.compare b a)
  |> List.iteri (fun rank (total, i, s) -> if rank < 40 then
      Printf.eprintf "memo definition %d: %.1f ms total, %.1f inputs, %.1f compute, %.1f reuse; %d hits/%d misses/%d equal results\n"
        i (total *. 1000.) (s.compare_s *. 1000.) (s.compute_s *. 1000.) (s.reuse_s *. 1000.) s.hits s.misses s.reused);
  if memo_alloc_profile then begin
    let total = Hashtbl.fold (fun _ s sum -> sum +. s.allocated_bytes) memo_stats 0. in
    Printf.eprintf "memo allocation profile: %.3f MiB after call %d\n" (total /. 1048576.) memo_profile_after;
    Hashtbl.fold (fun i s xs -> (s.allocated_bytes, i, s) :: xs) memo_stats []
    |> List.sort (fun (a,_,_) (b,_,_) -> Float.compare b a)
    |> List.iteri (fun rank (bytes, i, s) -> if rank < 40 then
      Printf.eprintf "memo allocation definition %d: %.3f MiB; %d hits/%d misses/%d equal results\n"
        i (bytes /. 1048576.) s.hits s.misses s.reused)
  end)

let z = Big_int_Z.big_int_of_int
let ofz x = if Big_int_Z.is_int_big_int x then Big_int_Z.int_of_big_int x else raise Bail

(* integers: [Z] operations, [Bail] when the result does not fit *)
let[@inline] add (a : int) b = let s = a + b in if (a >= 0) = (b >= 0) && (s >= 0) <> (a >= 0) then raise Bail else s
let[@inline] sub (a : int) b = let s = a - b in if (a >= 0) <> (b >= 0) && (s >= 0) <> (a >= 0) then raise Bail else s
let[@inline] mul (a : int) b =
  if a = 0 || b = 0 then 0
  else if (a = min_int && b = -1) || (b = min_int && a = -1) then raise Bail
  else let p = a * b in if p / b <> a then raise Bail else p
let[@inline] neg (a : int) = if a = min_int then raise Bail else - a
(* Z.div rounds down, and x / 0 = 0 *)
let[@inline] div (a : int) b =
  if b = 0 then 0
  else if a = min_int && b = -1 then raise Bail
  else let q = a / b in if a mod b <> 0 && (a < 0) <> (b < 0) then q - 1 else q
(* Z.modulo has the divisor's sign, and x mod 0 = x *)
let[@inline] md (a : int) b =
  if b = 0 then a else if b = -1 then 0
  else let r = a mod b in if r <> 0 && (r < 0) <> (b < 0) then r + b else r
let[@inline] lt (a : int) b = a < b
let[@inline] le (a : int) b = a <= b
let[@inline] sign (c : int) = if c < 0 then -1 else if c > 0 then 1 else 0

(* strings, through the core's own realizations where it has one *)
let parse_int s = ofz (Oc_core.parse_int s)

(* [Oc_core.escape] ([esc_char] on every character) in two passes: the
   result's length, then the characters written once; a string with nothing
   to escape is its own result *)
let escape (s : string) : string =
  let n = String.length s in
  let extra = ref 0 in
  for i = 0 to n - 1 do
    match String.unsafe_get s i with
    | '<' | '>' -> extra := !extra + 3
    | '&' | '\'' -> extra := !extra + 4
    | '"' -> extra := !extra + 5
    | _ -> ()
  done;
  if !extra = 0 then s
  else begin
    let b = Bytes.create (n + !extra) in
    let j = ref 0 in
    let put t = Bytes.blit_string t 0 b !j (String.length t); j := !j + String.length t in
    for i = 0 to n - 1 do
      match String.unsafe_get s i with
      | '<' -> put "&lt;"
      | '>' -> put "&gt;"
      | '&' -> put "&amp;"
      | '"' -> put "&quot;"
      | '\'' -> put "&#39;"
      | c -> Bytes.unsafe_set b !j c; incr j
    done;
    Bytes.unsafe_to_string b
  end
let chars s = List.init (String.length s) (fun i -> String.make 1 s.[i])
let from_byte n = Oc_core.str_of_byte (z n)
let prefix s1 s2 = let l1 = String.length s1 and l2 = String.length s2 in l1 <= l2 && String.sub s2 0 l1 = s1
let slice s (i, n) = Oc_core.str_slice s (z i) (z n)
let slice_chars s (i, n) = Oc_core.str_slice_chars s (z i) (z n)
let byte s i = ofz (Oc_core.str_byte s (z i))
let find s (sub, from) = ofz (Oc_core.str_find s sub (z from))
let split s sep = Oc_core.str_splits s sep
let repeat s n = Oc_core.str_repeat s (z n)

(* arrays, never mutated *)
let[@inline] get (a : 'a array) i = if i < 0 || i >= Array.length a then raise Bail else Array.unsafe_get a i

(* tables ([Gir.GA]): vectors whose first [len] slots of [data] are the
   table's rows. Only carried tables grow (vec_insert, at a commit); every
   other table is built once (vec_of_list) and never changed. *)
type 'a vec = { mutable data : 'a array; mutable len : int; mutable stamp : unit ref }

let vec_of_list (l : 'a list) : 'a vec = let a = Array.of_list l in { data = a; len = Array.length a; stamp = ref () }
let[@inline] vlen (v : 'a vec) = v.len
let[@inline] vget (v : 'a vec) i = if i < 0 || i >= v.len then raise Bail else Array.unsafe_get v.data i

(* One cache per generated table slot and column. Lookup uses physical identity rather
   than hashing table contents. A fresh unit reference invalidates an in-place
   mutation; stamps remain structurally equal, preserving pure memo equality. *)
type range_cache = { mutable cached_vector : Obj.t; mutable cached_stamp : unit ref;
  mutable cached_column : int; mutable cached_keys : Obj.t array;
  mutable cached_index : (Obj.t, int array) Hashtbl.t }
let make_range_cache () = { cached_vector = Obj.repr (); cached_stamp = ref ();
  cached_column = -1; cached_keys = [||]; cached_index = Hashtbl.create 0 }
let fold_index cache (v : 'a vec) column project key lo hi initial body =
  if hi <= lo then initial else begin
    if lo < 0 || hi > v.len then raise Bail;
    if hi - lo <= 16 then begin
      let result = ref initial in
      for i = hi - 1 downto lo do
        if project (Array.unsafe_get v.data i) = key then result := body i !result
      done;
      !result
    end else begin
    let index = if cache.cached_vector == Obj.repr v &&
        cache.cached_stamp == v.stamp && cache.cached_column = column then cache.cached_index
      else begin
          let unchanged = cache.cached_column = column &&
            Array.length cache.cached_keys = v.len &&
            Girindexreuse.same_keys memo_same v.len
              (Array.unsafe_get cache.cached_keys)
              (fun i -> Obj.repr (project (Array.unsafe_get v.data i))) in
          let index = if unchanged then cache.cached_index else begin
          let positions = Hashtbl.create (min v.len 1024) in
          let keys = Array.make v.len (Obj.repr ()) in
          for i = v.len - 1 downto 0 do
            let k = Obj.repr (project (Array.unsafe_get v.data i)) in
            Array.unsafe_set keys i k;
            let old = match Hashtbl.find_opt positions k with Some xs -> xs | None -> [] in
            Hashtbl.replace positions k (i :: old)
          done;
          let index = Hashtbl.create (Hashtbl.length positions) in
          Hashtbl.iter (fun k xs -> Hashtbl.add index k (Array.of_list xs)) positions;
          cache.cached_keys <- keys;
          index end in
          cache.cached_vector <- Obj.repr v;
          cache.cached_stamp <- v.stamp;
          cache.cached_column <- column;
          cache.cached_index <- index;
          index end in
    match Hashtbl.find_opt index (Obj.repr key) with
    | None -> initial
    | Some positions ->
        let lower x =
          let rec go a b = if a >= b then a else
            let mid = (a + b) lsr 1 in
            if positions.(mid) < x then go (mid + 1) b else go a mid in
          go 0 (Array.length positions) in
        let first = lower lo and last = lower hi in
        let result = ref initial in
        for i = last - 1 downto first do result := body positions.(i) !result done;
        !result
    end
  end

(* [Gir.gbs] from 0 to the length (at most 64 halvings, then [Bail]), for
   [Gir.PBsearch] and [Gir.PRBsearch]: the printer gives [below] *)
let[@inline] bsearch (below : 'a -> bool) (v : 'a vec) : int =
  let rec go fuel lo hi =
    if fuel = 0 then raise Bail
    else if lo < hi then begin
      let m = (lo + hi) lsr 1 in
      if below (Array.unsafe_get v.data m) then go (fuel - 1) (m + 1) hi else go (fuel - 1) lo m
    end
    else lo
  in
  go 64 0 v.len

let vto_list (v : 'a vec) : 'a list =
  let rec go i acc = if i < 0 then acc else go (i - 1) (Array.unsafe_get v.data i :: acc) in
  go (v.len - 1) []

(* [Gir.PInsRows]: rows [ins], strictly sorted and none of them in [v], merged
   into [v] in place ([Gir.gmerge]); anything else bails before [v] changes.
   Membership is by binary search, which is [Gir.gmem] on a strictly sorted
   table (carried tables are). The merge runs from the back, so rows that go
   after the last one (new keys, usually) cost no moves. *)
let vec_insert (cmp : 'a -> 'a -> int) (v : 'a vec) (ins : 'a list) : 'a vec =
  let rec sorted_ok = function x :: (y :: _ as t) -> cmp x y < 0 && sorted_ok t | _ -> true in
  let mem x =
    let rec go lo hi =
      if lo >= hi then false
      else
        let mid = (lo + hi) lsr 1 in
        let c = cmp (Array.unsafe_get v.data mid) x in
        if c = 0 then true else if c < 0 then go (mid + 1) hi else go lo mid
    in
    go 0 v.len
  in
  if not (sorted_ok ins) || List.exists mem ins then raise Bail;
  match ins with
  | [] -> v
  | x0 :: _ ->
      v.stamp <- ref ();
      let k = List.length ins and n = v.len in
      if n + k > Array.length v.data then begin
        let d = Array.make (max (n + k) (2 * Array.length v.data)) x0 in
        Array.blit v.data 0 d 0 n;
        v.data <- d
      end;
      let rec go i j = function
        | [] -> ()
        | x :: rest as l ->
            if i >= 0 && cmp (Array.unsafe_get v.data i) x > 0 then begin
              Array.unsafe_set v.data j (Array.unsafe_get v.data i);
              go (i - 1) (j - 1) l
            end
            else begin
              Array.unsafe_set v.data j x;
              go i (j - 1) rest
            end
      in
      go (n - 1) (n + k - 1) (List.rev ins);
      v.len <- n + k;
      v

(* the strictly sorted, duplicate-free list of the elements ([Gir.sort_dedup]):
   as is when already strictly sorted *)
let rec sorted cmp = function x :: (y :: _ as t) -> cmp x y < 0 && sorted cmp t | _ -> true
let sort_dedup cmp l = if sorted cmp l then l else List.sort_uniq cmp l

(* [Gir.gmerge] and [Gir.gminus], word for word *)
let rec merge cmp a b =
  match a, b with
  | [], b -> b
  | _, [] -> a
  | x :: a', y :: b' -> let c = cmp x y in if c < 0 then x :: merge cmp a' b else if c = 0 then x :: merge cmp a' b' else y :: merge cmp a b'
let rec minus cmp a b =
  match a, b with
  | [], _ -> []
  | _, [] -> a
  | x :: a', y :: b' -> let c = cmp x y in if c < 0 then x :: minus cmp a' b else if c = 0 then minus cmp a' b' else minus cmp a b'

(* comparisons of lists and sums, as [value_cmp] orders them *)
let rec list_cmp c a b =
  match a, b with
  | [], [] -> 0 | [], _ -> -1 | _, [] -> 1
  | x :: a', y :: b' -> let k = c x y in if k <> 0 then k else list_cmp c a' b'
let either_cmp ca cb a b =
  match a, b with
  | Either.Left x, Either.Left y -> ca x y
  | Either.Right x, Either.Right y -> cb x y
  | Either.Left _, Either.Right _ -> -1
  | Either.Right _, Either.Left _ -> 1

(* boxed values and native ones ([Gir.enc_ty], [Gir.dec_ty]) *)
let int_of_v = function Oc_core.VInt n -> ofz n | _ -> raise Bail
let v_of_int n = Oc_core.VInt (z n)
let rec list_of f = function Oc_core.VNil -> [] | Oc_core.VCons (h, t) -> let x = f h in x :: list_of f t | _ -> raise Bail
let rec list_to f = function [] -> Oc_core.VNil | h :: t -> Oc_core.VCons (f h, list_to f t)
