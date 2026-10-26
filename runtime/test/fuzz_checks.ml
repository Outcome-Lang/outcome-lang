(* ol fuzz (src/fuzz.ml) on a small desktop app: Start runs a job (a
   command); a job goes when its command ends, or on Cancel. Its monitor,
   stuck_job, says no job is left once the app has been left alone. In the
   buggy version only a command that succeeds ends its job: the fuzzer must
   find that a failing one (or a restart, which loses the command) leaves
   its job forever, and shrink it to a few events. The fixed version (any
   end, and a restart, end the job) must survive every run, with the full
   tick checked against the incremental one on each. *)

module C = Oc_core
module Fuzz = Olc.Fuzz

let fail fmt = Printf.ksprintf (fun m -> print_endline ("fuzz checks: " ^ m); exit 1) fmt

let app ~fixed =
  {|desktop "jobs" page "jobs.html".
use "std/desktop.ol".

state job(id: int, since: int)
key job(id).

view clock(ms: int)
clock(ms) :- now(_, ms).
key clock().

view start(id: int)
start(rid) :- click(rid, "start", _), not job(rid, _).
key start().

add job(j, ms) :- start(j), clock(ms).
exec(rid, j, "make", "") :- start(j), tick(rid).
|}
  ^ (if fixed then
       {|delete job(j, _) :- exec_done(_, j, _, _), job(j, _).
delete job(j, _) :- boot(_), job(j, _).
|}
     else {|delete job(j, _) :- exec_done(_, j, 0, _), job(j, _).
|})
  ^ {|delete job(j, _) :- click(_, "cancel", j), job(j, _).
keep job.

view stuck_job(id: int)
stuck_job(j) :- job(j, _).

page {
  <main>
    <button #start[0]>Start</button>
    {for job(j, _)}<button #cancel[j]>Cancel</button>{/for}
  </main>
}
|}

let compile ~fixed =
  try Elab.compile ~file:"jobs.ol" (app ~fixed)
  with Ast.Error (p, m) -> fail "the example does not compile: %s: %s" (Ast.where "jobs.ol" p) m

let cfg = { Fuzz.default_cfg with Fuzz.runs = 10; ticks = 60; quiet = 4; quiet_ms = 2000; checks = 2; shrink_secs = 30.; cross = true }

let () =
  let st = Fuzz.main cfg ~file:"jobs.ol (buggy)" (compile ~fixed:false) in
  (match List.assoc_opt (Fuzz.Stuck "stuck_job") st.Fuzz.shrunk with
   | None -> fail "the stuck job was not found"
   | Some seq ->
       (* the start, a click on Start, and perhaps the failing answer or a restart *)
       if List.length seq > 4 then fail "the stuck job's sequence was shrunk to %d events, not 4 or fewer" (List.length seq);
       if not (List.exists (fun (e : Fuzz.ev) -> List.exists (fun (n, _) -> n = "click") e.Fuzz.facts) seq) then
         fail "the shrunk sequence has no click on Start");
  let st = Fuzz.main { cfg with Fuzz.runs = 20 } ~file:"jobs.ol (fixed)" (compile ~fixed:true) in
  if st.Fuzz.hits <> [] then fail "the fixed app was reported stuck";
  if st.Fuzz.seqs <> 20 then fail "%d sequences ran, not 20" st.Fuzz.seqs;
  print_endline "fuzz checks: ok"
