(* Worker domains for parallel ticks (OCaml 5).

   [run pool n f] calls [f 0], ..., [f (n - 1)] on the pool's domains and the
   calling one, and returns when all have finished. The calls must not touch
   shared mutable state: the server only runs the verified core's [step] in
   them (pure functions of immutable values) and writes each result to its own
   slot of an array. Everything else (sockets, SQLite, the connection table,
   logging) stays on the main domain.

   This file is copied to pool.ml when the compiler has domains (see dune);
   pool_ocaml4.ml is the serial fallback for OCaml 4. *)

type job = { f : int -> unit; n : int; next : int Atomic.t; left : int Atomic.t }

type t = {
  m : Mutex.t;
  work : Condition.t; (* a new job *)
  finished : Condition.t; (* the job's last call returned *)
  mutable job : job option;
  gen : int Atomic.t; (* counts jobs *)
  size : int; (* domains working on a job, the caller included *)
}

let available = true

(* Takes calls of [j] until there are none left; whoever finishes the last one
   wakes the caller. *)
let work_on t j =
  let rec go () =
    let i = Atomic.fetch_and_add j.next 1 in
    if i < j.n then begin
      (try j.f i with _ -> ());
      if Atomic.fetch_and_add j.left (-1) = 1 then begin
        Mutex.lock t.m;
        Condition.broadcast t.finished;
        Mutex.unlock t.m
      end;
      go ()
    end
  in
  go ()

let worker t () =
  (* the GC settings are per domain: each worker takes the main domain's *)
  Gcconf.apply ();
  let seen = ref 0 in
  while true do
    Mutex.lock t.m;
    while Atomic.get t.gen = !seen do Condition.wait t.work t.m done;
    seen := Atomic.get t.gen;
    let j = t.job in
    Mutex.unlock t.m;
    match j with Some j -> work_on t j | None -> ()
  done

let create size =
  let size = max 1 size in
  let t =
    { m = Mutex.create (); work = Condition.create (); finished = Condition.create (); job = None; gen = Atomic.make 0; size }
  in
  for _ = 2 to size do ignore (Domain.spawn (worker t)) done;
  t

let size t = t.size

let recommended () = Domain.recommended_domain_count ()

let run t n f =
  if n <= 1 || t.size = 1 then for i = 0 to n - 1 do f i done
  else begin
    let j = { f; n; next = Atomic.make 0; left = Atomic.make n } in
    Mutex.lock t.m;
    t.job <- Some j;
    Atomic.incr t.gen;
    Condition.broadcast t.work;
    Mutex.unlock t.m;
    work_on t j;
    Mutex.lock t.m;
    while Atomic.get j.left > 0 do Condition.wait t.finished t.m done;
    t.job <- None;
    Mutex.unlock t.m
  end
