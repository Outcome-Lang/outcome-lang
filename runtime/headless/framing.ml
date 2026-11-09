(* Bounded JSONL framing shared by the CLI protocol adapters. *)
open Common
type t={partial:Buffer.t;ready:(json*int) Queue.t;mutable queued_bytes:int}
let create()={partial=Buffer.create 4096;ready=Queue.create();queued_bytes=0}
let feed t s =
  String.iter(fun c->
    if c='\n' then (
      let raw=Buffer.contents t.partial in Buffer.clear t.partial;
      if String.trim raw<>"" then (
        check(Queue.length t.ready<128 && t.queued_bytes+String.length raw<=2097152) "backend event queue limit";
        let value=parse raw in Queue.add (value,String.length raw) t.ready;t.queued_bytes<-t.queued_bytes+String.length raw))
    else (check(Buffer.length t.partial<1048576) "backend JSON line exceeds 1 MiB";Buffer.add_char t.partial c)) s
let take t = if Queue.is_empty t.ready then None else (
  let value,size=Queue.take t.ready in t.queued_bytes<-t.queued_bytes-size;Some value)
let bridge path =
  let fd=Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
  protect(fun()->
    Unix.connect fd(Unix.ADDR_UNIX path);
    let bytes=Bytes.create 8192 in
    let rec write_all target off len=if len>0 then let n=Unix.write target bytes off len in write_all target(off+n)(len-n) in
    let rec loop()=
      let ready,_,_=Unix.select [Unix.stdin;fd] [] [] (-1.) in
      List.iter(fun source->
        let n=Unix.read source bytes 0 8192 in if n=0 then raise End_of_file;
        write_all (if source=fd then Unix.stdout else fd) 0 n) ready;loop() in
    try loop() with End_of_file->())
    (fun()->Unix.close fd)
