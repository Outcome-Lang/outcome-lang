(* Generic native effects for bounded headless OL programs.
   This module does not know application sessions, tools or model providers. *)
open Common
module D=Sqlite3.Data
type stream={mutable child:Process.child option;mutable listener:Unix.file_descr option;
  mutable socket:Unix.file_descr option;mutable socket_path:string option;mode:string;buffer:Buffer.t;frames:string Queue.t;
  mutable bytes:int;mutable ended:bool;mutable temporary_file:string option}
type t={roots:(string*string)list;dbs:(string,Sqlite3.db)Hashtbl.t;
  streams:(string,stream)Hashtbl.t;locks:(string,Unix.file_descr)Hashtbl.t;
  buffers:(string,Buffer.t)Hashtbl.t;jobs:Process.t;mutable temporary:string list}
let create roots={roots;dbs=Hashtbl.create 4;streams=Hashtbl.create 4;locks=Hashtbl.create 4;
  buffers=Hashtbl.create 4;jobs=Process.create();temporary=[]}
let s j k=text(get k j)
let n j k fallback=optional k fallback integer j
let b j k fallback=optional k fallback boolean j
let bounded hi j k fallback=let v=n j k fallback in check(v>=0 && v<=hi)("invalid "^k);v
let path t raw =
  check(not(String.contains raw '\000')) "NUL in path";
  let name,relative=match String.index_opt raw ':' with
    | Some i->String.sub raw 0 i,String.sub raw(i+1)(String.length raw-i-1)
    | None->invalid_arg "path requires a mounted capability name" in
  let root=match List.assoc_opt name t.roots with Some p->p|None->invalid_arg "unknown path capability" in
  check(relative="" || Filename.is_relative relative) "absolute capability path";
  List.fold_left(fun parent part->
    check(part<> ".." && not(String.contains part '\\')) "invalid path component";
    let p=if part="" || part="." then parent else Filename.concat parent part in
    if exists p then check((Unix.lstat p).Unix.st_kind<>Unix.S_LNK) "symlink capability path refused";p)
    root (String.split_on_char '/' relative)
let stream t id=match Hashtbl.find_opt t.streams id with Some s->s|None->invalid_arg "unknown stream"
let children t=Hashtbl.fold(fun _ s a->match s.child with Some c->c::a|None->a)t.streams(Process.children t.jobs)
let stop s=
  Option.iter Process.stop s.child;
  List.iter(Option.iter(fun fd->try Unix.close fd with _->()))[s.socket;s.listener];
  Option.iter(fun p->try Unix.unlink p with _->())s.socket_path;
  s.socket_path<-None;
  Option.iter(fun p->try Unix.unlink p with _->())s.temporary_file;
  s.ended<-true
let rec remove_owned path =
  if exists path then
    if (Unix.lstat path).Unix.st_kind=Unix.S_DIR then
      (entries path(fun name->remove_owned(Filename.concat path name));Unix.rmdir path)
    else Unix.unlink path
let close t=
  Hashtbl.iter(fun _ s->stop s)t.streams;Process.close t.jobs;
  Hashtbl.iter(fun _ db->ignore(Sqlite3.db_close db))t.dbs;
  Hashtbl.iter(fun _ fd->Unix.close fd)t.locks;
  Hashtbl.clear t.streams;Hashtbl.clear t.dbs;Hashtbl.clear t.locks;
  List.iter(fun p->try remove_owned p with _->())t.temporary;t.temporary<-[]
let enqueue s value=
  check(Queue.length s.frames<128 && s.bytes+String.length value<=2097152) "stream queue limit";
  s.bytes<-s.bytes+String.length value;Queue.add value s.frames
let feed s bytes=
  Buffer.add_string s.buffer bytes;check(Buffer.length s.buffer<=1048576) "stream frame limit";
  let rec parse()=
    let data=Buffer.contents s.buffer in
    let frame=if s.mode="lsp" then
      let re=Str.regexp_string "\r\n\r\n" in
      match Str.search_forward re data 0 with
      | off->
          check(off<=4096) "header limit";
          let header=String.sub data 0 off in
          let lengths=List.filter_map(fun line->
            let line=String.trim line in
            if String.starts_with ~prefix:"content-length:"(String.lowercase_ascii line)
            then Some(int_of_string(String.trim(String.sub line 15(String.length line-15))))else None)
            (String.split_on_char '\n' header) in
          let size=match lengths with [n]->n|_->invalid_arg "ambiguous content length" in
          check(size>=0 && size<=1048576) "frame length limit";
          if String.length data<off+4+size then None else Some(off+4,size,off+4+size)
      | exception Not_found->check(String.length data<=4096) "header limit";None
    else match String.index_opt data '\n' with None->None|Some off->Some(0,off,off+1) in
    match frame with None->()|Some(off,size,used)->
      let raw=String.sub data off size in
      Buffer.clear s.buffer;Buffer.add_substring s.buffer data used(String.length data-used);
      if String.trim raw<>"" then enqueue s raw;parse()
  in parse()
let pump t=
  Process.pump(children t)0.01;
  Hashtbl.iter(fun _ s->
    (match s.listener,s.socket with Some fd,None->
      (try let client,_=Unix.accept ~cloexec:true fd in Unix.set_nonblock client;s.socket<-Some client
       with Unix.Unix_error((Unix.EAGAIN|Unix.EWOULDBLOCK),_,_)->())|_->());
    match s.socket with None->()|Some fd->
      let readable,_,_=Unix.select[fd][][]0. in
      if readable<>[] then (
        let bytes=Bytes.create 4096 in let size=Unix.read fd bytes 0 4096 in
        if size=0 then (Unix.close fd;s.socket<-None;s.ended<-true)
        else feed s(Bytes.sub_string bytes 0 size)))t.streams
let write_stream t s data=
  let body=if s.mode="lsp" then "Content-Length: "^string_of_int(String.length data)^"\r\n\r\n"^data else data^"\n" in
  match s.child,s.socket with
  | Some child,_->Process.write t.jobs child body
  | _,Some fd->
      let bytes=Bytes.of_string body and until=Unix.gettimeofday()+.30. in
      let rec write off=if off<Bytes.length bytes then
        try let size=Unix.write fd bytes off(Bytes.length bytes-off)in write(off+size)
        with Unix.Unix_error((Unix.EAGAIN|Unix.EWOULDBLOCK),_,_)->
          check(Unix.gettimeofday()<until) "stream write timeout";pump t;write off
      in write 0
  | _->invalid_arg "stream not connected"
let fresh_stream mode={child=None;listener=None;socket=None;socket_path=None;mode;buffer=Buffer.create 4096;
  frames=Queue.create();bytes=0;ended=false;temporary_file=None}
let next_stream t ids timeout =
  let deadline=Unix.gettimeofday()+.float timeout in
  List.iter(fun id->Option.iter(fun c->c.Process.deadline<-deadline)(stream t id).child)ids;
  let rec loop()=
    match List.find_opt(fun id->not(Queue.is_empty(stream t id).frames))ids with
    | Some id->
        let st=stream t id in let raw=Queue.take st.frames in st.bytes<-st.bytes-String.length raw;
        obj["source",str id;"value",(if st.mode="text" then str raw else Json_fields.parse raw)]
    | None->
        let dead=List.find_opt(fun id->let s=stream t id in s.ended ||
          match s.child with Some c->c.eof || c.timed_out|None->false)ids in
        check(dead=None)("stream ended before a frame: "^Option.value dead ~default:"");
        check(Unix.gettimeofday()<deadline) "stream deadline";pump t;loop()
  in loop()
let db t id=match Hashtbl.find_opt t.dbs id with Some d->d|None->invalid_arg "unknown database"
let rc=function Sqlite3.Rc.OK|Sqlite3.Rc.DONE->()|v->failwith(Sqlite3.Rc.to_string v)
let sql_value=function `Null->D.NULL|`Int n->D.INT(Int64.of_int n)|`Bool b->D.INT(if b then 1L else 0L)
  | `String s->D.TEXT s|_->invalid_arg "SQL parameter type"
let json_value=function D.NULL-> `Null|D.INT n->num(Int64.to_int n)|D.TEXT s|D.BLOB s->str(utf8_lossy s)
  |D.FLOAT n-> `Float n|D.NONE-> `Null
(* Reject SQLite statements that can escape mounted path capabilities or
   override DB resource PRAGMAs (ATTACH, DETACH, PRAGMA, VACUUM, LOAD_EXTENSION).
   Skips SQL comments, string literals, and quoted identifiers properly. *)
let check_safe_sql sql =
  let n = String.length sql in
  let is_id c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' in
  let rec skip_line i = if i >= n then n else if sql.[i] = '\n' then i + 1 else skip_line (i + 1) in
  let rec skip_block i =
    if i + 1 >= n then n
    else if sql.[i] = '*' && sql.[i + 1] = '/' then i + 2
    else skip_block (i + 1)
  in
  let rec skip_quoted q i =
    if i >= n then n
    else if sql.[i] = q then (if i + 1 < n && sql.[i + 1] = q then skip_quoted q (i + 2) else i + 1)
    else skip_quoted q (i + 1)
  in
  let rec skip_bracket i = if i >= n then n else if sql.[i] = ']' then i + 1 else skip_bracket (i + 1) in
  let rec go i =
    if i >= n then ()
    else
      match sql.[i] with
      | '-' when i + 1 < n && sql.[i + 1] = '-' -> go (skip_line (i + 2))
      | '/' when i + 1 < n && sql.[i + 1] = '*' -> go (skip_block (i + 2))
      | '\'' -> go (skip_quoted '\'' (i + 1))
      | '"' -> go (skip_quoted '"' (i + 1))
      | '`' -> go (skip_quoted '`' (i + 1))
      | '[' -> go (skip_bracket (i + 1))
      | c when is_id c ->
          let j = ref (i + 1) in
          while !j < n && is_id sql.[!j] do incr j done;
          let kw = String.uppercase_ascii (String.sub sql i (!j - i)) in
          (match kw with
           | "ATTACH" | "DETACH" | "PRAGMA" | "VACUUM" | "LOAD_EXTENSION" ->
               invalid_arg ("disallowed SQL keyword: " ^ kw)
           | _ -> ());
          go !j
      | _ -> go (i + 1)
  in
  go 0

let query ?(allow_internal = false) db spec =
  let sql = s spec "sql" in
  if not allow_internal then check_safe_sql sql;
  let statement=Sqlite3.prepare db sql in
  protect(fun()->
    rc(Sqlite3.bind_values statement(List.map sql_value(optional "bindings" [] list spec)));
    let maxrows=bounded 4096 spec "max_rows" 1024 and maxbytes=bounded 1048576 spec "max_bytes" 262144 in
    let rows=ref[] and count=ref 0 and bytes=ref 0 in
    let rec go()=match Sqlite3.step statement with
    | Sqlite3.Rc.ROW->
        let json_columns=List.map integer(optional "json_columns" [] list spec)in
        let row=arr(Array.to_list(Array.mapi(fun index v->let value=json_value v in
          if List.mem index json_columns then Json_fields.parse(text value)else value)(Sqlite3.row_data statement)))in
        incr count;bytes:= !bytes+String.length(json row);
        check(!count<=maxrows && !bytes<=maxbytes) "database result budget";
        rows:=row::!rows;go()
    | Sqlite3.Rc.DONE->()
    | status->rc status in go();
    obj["rows",arr(List.rev !rows);"last_id",num(Int64.to_int(Sqlite3.last_insert_rowid db));"changes",num(Sqlite3.changes db)])
    (fun()->ignore(Sqlite3.finalize statement))
(* Linear-time glob matcher (star and ? only; no regex backtracking ReDoS,
   and literal characters like '+' match literally). *)
let glob pattern =
  ignore(cap 1024 pattern);
  let plen = String.length pattern in
  fun text ->
    let tlen = String.length text in
    let pi = ref 0 and ti = ref 0 and star = ref (-1) and match_t = ref 0 in
    let ok = ref true in
    while !ti < tlen && !ok do
      if !pi < plen && (pattern.[!pi] = '?' || pattern.[!pi] = text.[!ti]) then begin
        incr pi; incr ti
      end else if !pi < plen && pattern.[!pi] = '*' then begin
        star := !pi;
        match_t := !ti;
        incr pi
      end else if !star <> -1 then begin
        pi := !star + 1;
        incr match_t;
        ti := !match_t
      end else ok := false
    done;
    while !pi < plen && pattern.[!pi] = '*' do incr pi done;
    !ok && !pi = plen
let file_list t arg =
  let root=path t(s arg "path") and matches=glob(optional "glob" "*" text arg)
  and excluded=List.map text(optional "exclude" [] list arg) in
  let maxrows=bounded 4096 arg "limit" 1024 and maxdepth=bounded 64 arg "depth" 32 in
  let found=ref[] and count=ref 0 and visited=ref 0 in
  let rec walk base rel depth=if depth<=maxdepth && !count<maxrows && !visited<100000 then
    entries base(fun name->if !count<maxrows && !visited<100000 then (
      incr visited;let p=Filename.concat base name and r=if rel="" then name else rel^"/"^name in
      let stat=Unix.lstat p in match stat.Unix.st_kind with
      | Unix.S_DIR when not(List.mem name excluded)->walk p r(depth+1)
      | Unix.S_REG when matches r->incr count;found:=obj["path",str r;"size",num stat.Unix.st_size]::!found
      |_->()))in walk root "" 0;arr(List.rev !found)
let atomic_write path data =
  ignore(cap 1048576 data);mkdir(Filename.dirname path);
  let temporary=Filename.temp_file ~temp_dir:(Filename.dirname path) ".ol-write-" "" in
  protect(fun()->write_file temporary data;
    if exists path then Unix.chmod temporary((Unix.stat path).Unix.st_perm land 0o777);
    Unix.rename temporary path)
    (fun()->if exists temporary then Unix.unlink temporary)
let digest path=if exists path then str(sha(read_file path))else `Null
let expect path arg=match arg with
  | `Assoc fields when List.mem_assoc "expected" fields->check(digest path=get "expected" arg)"file changed since snapshot"
  | _->()
let blob_put t arg value =
  let root=path t(s arg "directory")in mkdir root;
  let hash=sha value in let target=Filename.concat root hash in
  if not(exists target)then(
    let size=ref 0 and count=ref 0 in entries root(fun name->
      incr count;check(!count<=100000)"blob count limit";
      let stat=Unix.lstat(Filename.concat root name)in
      check(stat.Unix.st_kind=Unix.S_REG)"invalid blob directory";size:= !size+stat.Unix.st_size);
    check(!size+String.length value<=bounded 268435456 arg "quota" 268435456)"blob byte quota";
    atomic_write target value);
  obj["sha256",str hash;"size",num(String.length value)]
let file_search t arg =
  let needle=cap 1024(s arg "text")in check(needle<>"")"empty search";
  let re=Str.regexp_string needle and found=ref[]and count=ref 0 in
  let root=s arg "path"in
  (try List.iter(fun row->
    if integer(get "size" row)<=1048576 then(
      let relative=text(get "path" row)in
      let ch=open_in_bin(path t(root^(if String.ends_with ~suffix:":" root then ""else "/")^relative))in
      protect(fun()->try for line=1 to 10000 do
        let buffer=Buffer.create 256 in
        let rec read()=match input_char ch with
          | '\n'->Buffer.contents buffer
          | c->if Buffer.length buffer>=32768 then raise End_of_file;Buffer.add_char buffer c;read()
          | exception End_of_file->if Buffer.length buffer=0 then raise End_of_file else Buffer.contents buffer in
        let value=read()in
        (try ignore(Str.search_forward re value 0);
          found:=obj["path",str relative;"line",num line;"text",str(utf8_lossy(truncate 512 value))]::!found;
          incr count;if !count>=100 then raise Exit
         with Not_found->())
      done with End_of_file->())(fun()->close_in_noerr ch)))
    (list(file_list t arg))with Exit->());arr(List.rev !found)
let perform t operation arg =
  match operation with
  | "system.info"->obj["executable",str Sys.executable_name;"arguments",arr(Array.to_list(Array.map str Sys.argv));"pid",num(Unix.getpid());
      "interactive",bool(Unix.isatty Unix.stdin);"mounts",obj(List.map(fun(k,v)->k,str v)t.roots)]
  | "temp.directory"->
      check(List.length t.temporary<8)"temporary directory limit";
      let capability=s arg "root"in let directory=path t(capability^":")in
      let rec make_dir tries =
        if tries <= 0 then failwith "could not create temporary directory";
        let name = Printf.sprintf "ol-host-%d-%06x" (Unix.getpid ()) (Random.bits () land 0xffffff) in
        let candidate = Filename.concat directory name in
        try Unix.mkdir candidate 0o700; candidate
        with Unix.Unix_error (Unix.EEXIST, _, _) -> make_dir (tries - 1)
      in
      let temporary = make_dir 32 in
      t.temporary<-temporary::t.temporary;
      obj["path",str(capability^":"^Filename.basename temporary);"native",str temporary]
  | "temp.remove"->let p=path t(s arg "path")in check(List.mem p t.temporary)"not an owned temporary directory";
      remove_owned p;t.temporary<-List.filter((<>)p)t.temporary;obj[]
  | "buffer.append"->
      let id=s arg "id"and value=s arg "text"in
      let buffer=match Hashtbl.find_opt t.buffers id with Some b->b|None->
        check(Hashtbl.length t.buffers<8) "buffer handle limit";let b=Buffer.create 1024 in Hashtbl.add t.buffers id b;b in
      check(Buffer.length buffer+String.length value<=bounded 1048576 arg "limit" 131072) "buffer byte limit";
      Buffer.add_string buffer value;obj[]
  | "buffer.take"->
      let id=s arg "id"in let value=match Hashtbl.find_opt t.buffers id with None->""|Some b->Buffer.contents b in
      Hashtbl.remove t.buffers id;obj["text",str value]
  | "environment"->
      let allowed =
        match Sys.getenv_opt "OL_HOST_ENV_ALLOW" with
        | Some s when s <> "" -> Some (String.split_on_char ',' s)
        | _ -> None
      in
      obj(List.map(fun name->
        let key=text name in
        let permitted = match allowed with Some xs -> List.mem key xs | None -> false in
        key, str (if permitted then env key "" else ""))
        (list(get "names" arg)))
  | "hash.sha256"->obj["sha256",str(sha(s arg "text"))]
  | "json.decode"->Json_fields.parse(s arg "text")
  | "json.read"->Json_fields.select(optional "pointer" "" text arg)(Json_fields.parse(read_file ~limit:(bounded 1048576 arg "limit" 1048576)(path t(s arg "path"))))
  | "console.write"->safe_output(s arg "text");obj[]
  | "console.read"->
      safe_output(optional "prompt" "" text arg);
      let limit=bounded 32768 arg "limit" 32768 and buffer=Buffer.create 128 and one=Bytes.create 1 in
      let rec read()=
        pump t;let ready,_,_=Unix.select[Unix.stdin][][]0.02 in
        if ready=[] then read() else
        let count=Unix.read Unix.stdin one 0 1 in
        if count=0 then obj["eof",bool true;"text",str(Buffer.contents buffer)] else
        let c=Bytes.get one 0 in if c='\n' then obj["eof",bool false;"text",str(Buffer.contents buffer)]else(
          check(Buffer.length buffer<limit) "console input limit";if c<>'\r' then Buffer.add_char buffer c;read())
      in read()
  | "file.read"->
      let p=path t(s arg "path") in let size=bounded 1048576 arg "limit" 32768 and offset=n arg "offset" 0 in
      check(offset>=0) "negative offset";
      let fd=Unix.openfile p[Unix.O_RDONLY;Unix.O_CLOEXEC]0 in
      protect(fun()->ignore(Unix.LargeFile.lseek fd(Int64.of_int offset)Unix.SEEK_SET);
        let bytes=Bytes.create size in let used=Unix.read fd bytes 0 size in
        obj["text",str(utf8_lossy(Bytes.sub_string bytes 0 used));"size",num(Unix.fstat fd).Unix.st_size;
          "offset",num offset;"next",num(offset+used)])(fun()->Unix.close fd)
  | "file.write"->let p=path t(s arg "path")in expect p arg;atomic_write p(s arg "text");obj[]
  | "file.remove"->let p=path t(s arg "path")in expect p arg;Unix.unlink p;obj[]
  | "file.digest"->obj["sha256",digest(path t(s arg "path"))]
  | "blob.put"->blob_put t arg(cap 1048576(s arg "text"))
  | "blob.capture"->let p=path t(s arg "path")in
      if not(exists p)&&b arg "allow_missing" false then obj["sha256",`Null;"size",num 0]
      else blob_put t arg(read_file p)
  | "blob.restore"->
      let target=path t(s arg "path")in expect target arg;
      (match get "sha256" arg with
      | `Null->Unix.unlink target
      | `String hash->
          check(String.length hash=64 && String.for_all(fun c->c>='0'&&c<='9'||c>='a'&&c<='f')hash)"invalid blob digest";
          let value=read_file(Filename.concat(path t(s arg "directory"))hash)in
          check(sha value=hash)"blob integrity failure";atomic_write target value
      | _->invalid_arg "blob digest type");obj[]
  | "file.mkdir"->mkdir(path t(s arg "path"));obj[]
  | "file.stat"->let p=path t(s arg "path")in if not(exists p)then obj["exists",bool false]else
      let st=Unix.lstat p in obj["exists",bool true;"size",num st.Unix.st_size;"directory",bool(st.Unix.st_kind=Unix.S_DIR)]
  | "file.list"->file_list t arg
  | "file.search"->file_search t arg
  | "http.request"->
      let limit=bounded 1048576 arg "limit" 32768 in
      let buffer=Buffer.create(min limit 4096)and truncated=ref false in
      let headers=List.map(function `List[k;v]->text k,text v|_->invalid_arg "HTTP header pair")
        (optional "headers" [] list arg)in
      let status=try Http.request t.jobs ~url:(s arg "url")
        ?body:(match get "body" arg with `Null->None|v->Some(text v)) ~headers
        ~redirects:(b arg "redirects" false) ~limit:1048576 ~timeout:(bounded 300 arg "timeout" 30)
        (fun chunk->let n=min(String.length chunk)(limit-Buffer.length buffer)in
          Buffer.add_substring buffer chunk 0 n;
          if n<String.length chunk then (check(b arg "truncate" false)"HTTP result limit";truncated:=true;raise Exit))
        with Exit->0 in
      obj["status",num status;"body",str(utf8_lossy(Buffer.contents buffer));"truncated",bool !truncated]
  | "http.start"->
      let id=s arg "id"and url=s arg "url"in Http.endpoint url;
      check(not(Hashtbl.mem t.streams id)&&Hashtbl.length t.streams<8)"stream handle limit";
      let timeout=bounded 300 arg "timeout" 120 in
      let st=fresh_stream "text"in
      let body=cap 1048576(s arg "body")in
      let temporary=Filename.temp_file "ol-http-" ".body"in
      st.temporary_file<-Some temporary;
      (try
        write_file temporary body;
        let child=Process.spawn ~cwd:"/tmp" ~timeout:(float timeout)[|"curl";"--config";"-"|]in
        st.child<-Some child;child.consume<-feed st;
        let headers=List.map(function `List[k;v]->let k=text k and v=text v in Http.check_header (k, v); "header = "^Http.quoted(k^": "^v)|_->invalid_arg"HTTP header pair")
          (optional "headers" [] list arg)in
        let config=["silent";"show-error";"no-buffer";"globoff";"fail-with-body";"proto = \"=http,https\"";
          "connect-timeout = 10";"max-time = "^string_of_int timeout;"url = "^Http.quoted url;
          "request = \"POST\"";"data-binary = "^Http.quoted("@"^temporary)]@headers in
        Process.write t.jobs child(String.concat "\n"config^"\n");Process.close_input child;
        Hashtbl.add t.streams id st;obj[]
       with e->stop st;raise e)
  | "lock.acquire"->
      let p=path t(s arg "path")in mkdir(Filename.dirname p);check(Hashtbl.length t.locks<16) "lock count";
      check(not(Hashtbl.mem t.locks p))"lock already held";
      let fd=Unix.openfile p[Unix.O_WRONLY;Unix.O_CREAT;Unix.O_CLOEXEC]0o600 in
      (try Unix.lockf fd Unix.F_TLOCK 0;Hashtbl.add t.locks p fd;obj[]
       with ex->Unix.close fd;raise ex)
  | "lock.release"->let p=path t(s arg "path")in let fd=Hashtbl.find t.locks p in
      Unix.close fd;Hashtbl.remove t.locks p;obj[]
  | "db.open"->
      let id=s arg "id"and p=path t(s arg "path")in
      check(not(Hashtbl.mem t.dbs id)&&Hashtbl.length t.dbs<8) "database handle limit";mkdir(Filename.dirname p);
      let connection=Sqlite3.db_open p in
      (try rc(Sqlite3.exec connection "PRAGMA journal_mode=DELETE; PRAGMA synchronous=FULL; PRAGMA cache_size=-512; PRAGMA mmap_size=0; PRAGMA temp_store=FILE; PRAGMA max_page_count=65536;");
        Hashtbl.add t.dbs id connection;obj[]
       with e->ignore(Sqlite3.db_close connection);raise e)
  | "db.close"->let id=s arg "id"in ignore(Sqlite3.db_close(db t id));Hashtbl.remove t.dbs id;obj[]
  | "db.script"->let sql=s arg "sql"in check_safe_sql sql;rc(Sqlite3.exec(db t(s arg "id"))sql);obj[]
  | "db.query"->query(db t(s arg "id"))arg
  | "db.batch"->
      let connection=db t(s arg "id")and commands=list(get "commands" arg)in
      check(List.length commands<=32) "transaction statement limit";
      rc(Sqlite3.exec connection "BEGIN IMMEDIATE");
      (try let result=List.fold_left(fun _ command->query connection command)(obj[])commands in
        rc(Sqlite3.exec connection "COMMIT");result
       with e->ignore(Sqlite3.exec connection "ROLLBACK");raise e)
  | "db.backup"->
      let destination=path t(s arg "path")in check(not(exists destination)) "backup target exists";mkdir(Filename.dirname destination);
      ignore(query ~allow_internal:true (db t(s arg "id"))(obj["sql",str "VACUUM INTO ?";"bindings",arr[str destination]]));obj[]
  | "process.start"->
      let id=s arg "id"and argv=Array.of_list(List.map text(list(get "argv" arg)))in
      check(not(Hashtbl.mem t.streams id)&&Hashtbl.length t.streams<8) "stream handle limit";
      check(Array.length argv>0&&Array.length argv<=128) "argument count";
      let mode=optional "framing" "jsonl" text arg in check(List.mem mode["jsonl";"lsp";"text"]) "unknown framing";
      let st=fresh_stream mode in
      let child=Process.spawn ~cwd:(path t(s arg "cwd")) ~timeout:(float(bounded 3600 arg "timeout" 300))argv in
      child.consume<-feed st;st.child<-Some child;Hashtbl.add t.streams id st;obj["pid",num child.pid]
  | "socket.listen"->
      let id=s arg "id"and p=path t(s arg "path")in
      check(not(Hashtbl.mem t.streams id)&&Hashtbl.length t.streams<8) "stream handle limit";
      let fd=Unix.socket ~cloexec:true Unix.PF_UNIX Unix.SOCK_STREAM 0 in
      (try Unix.bind fd(Unix.ADDR_UNIX p);
        (if not Sys.win32 then try Unix.chmod p 0o600 with Unix.Unix_error _ -> ());
        Unix.listen fd 1;Unix.set_nonblock fd;
        let st=fresh_stream(optional "framing" "jsonl" text arg)in
        st.listener<-Some fd;st.socket_path<-Some p;Hashtbl.add t.streams id st;
        obj["path",str p]
       with e->Unix.close fd;(try Unix.unlink p with _->());raise e)
  | "stream.write"->write_stream t(stream t(s arg "id"))(s arg "text");obj[]
  | "stream.finish"->
      let id=s arg "id"in let st=stream t id in
      let c=match st.child with Some c->c|None->invalid_arg"not a process stream"in
      Process.close_input c;Process.wait t.jobs c;
      check(not c.timed_out&&c.exit=Some 0)"stream process failed";
      let remaining=Queue.fold(fun xs value->str value::xs)[]st.frames in
      stop st;Hashtbl.remove t.streams id;
      obj["remaining",arr(List.rev remaining);"partial",str(Buffer.contents st.buffer)]
  | "stream.next"->
      let ids=List.map text(list(get "ids" arg)) in check(ids<>[]&&List.length ids<=8) "stream selection limit";
      next_stream t ids(bounded 3600 arg "timeout" 300)
  | "stream.close"->let id=s arg "id"in Option.iter stop(Hashtbl.find_opt t.streams id);Hashtbl.remove t.streams id;obj[]
  | "process.run"->Process.launch_argv t.jobs ~cwd:(path t(s arg "cwd")) ~timeout:(bounded 300 arg "timeout" 60)
      ~background:(b arg "background" false) (Array.of_list(List.map text(list(get "argv" arg))))
  | "process.exec"->Process.launch t.jobs ~cwd:(path t(s arg "cwd")) ~timeout:(bounded 300 arg "timeout" 60)
      ~background:(b arg "background" false)(s arg "command")
  | "process.collect"->Process.collect t.jobs(n arg "id" 0)
  | _->invalid_arg("unknown runtime operation: "^operation)
