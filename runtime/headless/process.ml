(* Bounded OS process port; select pumps all children without worker runtimes. *)
open Common
type child = {pid:int;input:Unix.file_descr;output:Unix.file_descr;
              mutable closed_in:bool;mutable eof:bool;mutable exit:int option;
              mutable timed_out:bool;mutable deadline:float;capture:Buffer.t;
              mutable truncated:bool; mutable consume:(string -> unit)}
type t = {jobs:(int,child) Hashtbl.t; mutable serial:int}
let create () = {jobs=Hashtbl.create 4;serial=0}
let exit_code = function Unix.WEXITED n -> n | Unix.WSIGNALED n | Unix.WSTOPPED n -> 128+n
let close_input c = if not c.closed_in then (c.closed_in<-true;try Unix.close c.input with _->())
let reap c = if c.exit=None then
  (try let pid,status=Unix.waitpid [Unix.WNOHANG] c.pid in if pid<>0 then c.exit<-Some(exit_code status)
   with Unix.Unix_error(Unix.ECHILD,_,_)->c.exit<-Some 255)
let stop c =
  if c.exit=None then begin
    (try Unix.kill (-c.pid) Sys.sigkill with Unix.Unix_error(Unix.ESRCH,_,_)->());
    (* A just-forked child may not have called setsid yet. *)
    (try Unix.kill c.pid Sys.sigkill with Unix.Unix_error(Unix.ESRCH,_,_)->())
  end;
  close_input c;
  if c.exit=None then (try let _,st=Unix.waitpid [] c.pid in c.exit<-Some(exit_code st) with _->());
  if not c.eof then (c.eof<-true;try Unix.close c.output with _->())
let spawn ?stderr_path ~cwd ~timeout argv =
  check (Array.length argv>0) "empty command";
  let ri,wi=Unix.pipe ~cloexec:true () and ro,wo=Unix.pipe ~cloexec:true () in
  match Unix.fork () with
  | 0 ->
      (try
         ignore(Unix.setsid()); Unix.chdir cwd;
         Unix.dup2 ri Unix.stdin;Unix.dup2 wo Unix.stdout;
         let null=match stderr_path with None->Unix.openfile "/dev/null" [Unix.O_WRONLY] 0
           | Some path->Unix.openfile path [Unix.O_WRONLY;Unix.O_CREAT;Unix.O_TRUNC] 0o600 in Unix.dup2 null Unix.stderr;
         List.iter(fun fd->try Unix.close fd with _->()) [ri;wi;ro;wo;null];
         Unix.execvp argv.(0) argv
       with _->Unix._exit 127)
  | pid ->
      Unix.close ri;Unix.close wo;Unix.set_nonblock ro;Unix.set_nonblock wi;
      {pid;input=wi;output=ro;closed_in=false;eof=false;exit=None;timed_out=false;
       deadline=Unix.gettimeofday()+.timeout;capture=Buffer.create 1024;truncated=false;consume=(fun _->())}
let pump children delay =
  let children=List.fold_left(fun seen c->if List.exists(fun x->x==c) seen then seen else c::seen) [] children in
  let now=Unix.gettimeofday() in
  List.iter(fun c->reap c;if (not c.eof || c.exit=None) && now>=c.deadline then (c.timed_out<-true;stop c)) children;
  let live=List.filter(fun c->not c.eof) children in
  let timeout=List.fold_left(fun wait c->min wait (max 0. (c.deadline-.Unix.gettimeofday()))) delay live in
  let ready,_,_=Unix.select (List.map(fun c->c.output) live) [] [] timeout in
  List.iter(fun c->if List.mem c.output ready then (
    let b=Bytes.create 4096 in
    match Unix.read c.output b 0 4096 with
    | 0 -> c.eof<-true;Unix.close c.output;reap c
    | n -> c.consume (Bytes.sub_string b 0 n)
    | exception Unix.Unix_error((Unix.EAGAIN|Unix.EWOULDBLOCK|Unix.EINTR),_,_) -> ())) live
let children t = Hashtbl.fold(fun _ c a->c::a) t.jobs []
let service t = pump (children t) 0.
let write t c text =
  let b=Bytes.unsafe_of_string text in
  let rec loop off =
    if off<Bytes.length b then (
      pump (c::children t) 0.;
      check (not c.eof && not c.timed_out) "child closed input";
      try let n=Unix.write c.input b off (Bytes.length b-off) in loop(off+n)
      with Unix.Unix_error((Unix.EAGAIN|Unix.EWOULDBLOCK),_,_) ->
        ignore(Unix.select [] [c.input] [] 0.02);loop off)
  in loop 0
let wait t c =
  while not c.eof || c.exit=None do pump (c::children t) 0.05 done;
  if c.exit=None then (let _,s=Unix.waitpid [] c.pid in c.exit<-Some(exit_code s))
let response c =
  obj["exit",(match c.exit with None->`Null | Some n->num n);
      "output",str(utf8_lossy(Buffer.contents c.capture));"truncated",bool c.truncated;"timeout",bool c.timed_out]
let launch_argv t ~cwd ~timeout ~background argv =
  check (timeout>0 && timeout<=300 && Array.length argv>0 && Array.length argv<=256 &&
    Array.fold_left(fun n s->n+String.length s)0 argv<=131072) "process bounds";
  service t;check (Hashtbl.length t.jobs<4) "four jobs retained; collect first";
  let c=spawn ~cwd ~timeout:(float timeout) argv in
  close_input c;
  c.consume <- (fun s->let n=min (String.length s) (32768-Buffer.length c.capture) in
    Buffer.add_substring c.capture s 0 n;if n<String.length s then c.truncated<-true);
  t.serial<-t.serial+1;let id=t.serial in Hashtbl.add t.jobs id c;
  if background then obj["job",num id;"status",str "running"]
  else (wait t c;Hashtbl.remove t.jobs id;response c)
let launch t ~cwd ~timeout ~background command =
  check(String.length command<=16384 && command<>"") "command bounds";
  launch_argv t ~cwd ~timeout ~background [|"/bin/sh";"-c";"exec 2>&1\n" ^ command|]
let collect t id =
  service t;
  let c=match Hashtbl.find_opt t.jobs id with Some c->c|None->invalid_arg "unknown job" in
  let fields=match response c with `Assoc xs->xs|_->assert false in
  let done_=c.eof && c.exit<>None in if done_ then Hashtbl.remove t.jobs id;
  obj (("job",num id)::("status",str(if done_ then "done" else "running"))::fields)
let close t = Hashtbl.iter(fun _ c->stop c) t.jobs;Hashtbl.clear t.jobs
