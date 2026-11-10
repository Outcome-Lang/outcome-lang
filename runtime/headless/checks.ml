open Olhost
open Common
let count=ref 0
let test name f=incr count;try f()with e->failwith(name^": "^Printexc.to_string e)
let rejects f=match f()with _->failwith"unexpected acceptance"|exception Invalid_argument _|exception Failure _|exception Sqlite3.Error _->()
let ()=
  let directory=Filename.temp_file"ol-headless-check-" ""in Unix.unlink directory;Unix.mkdir directory 0o700;
  let ports=Ports.create["test",directory]in
  let call name fields=Ports.perform ports name(obj fields)in
  protect(fun()->
    test"duplicate JSON keys"(fun()->rejects(fun()->Json_fields.parse"{\"x\":1,\"x\":2}"));
    test"JSON pointer escaping"(fun()->assert(Json_fields.select"/a~1b/~0key"(Json_fields.parse"{\"a/b\":{\"~key\":7}}")=num 7));
    test"JSON depth cap"(fun()->rejects(fun()->Json_fields.parse(String.make 40 '['^"0"^String.make 40 ']')));
    test"path traversal"(fun()->rejects(fun()->call"file.read"["path",str"test:../outside"]));
    test"symlink refusal"(fun()->Unix.symlink"/tmp"(Filename.concat directory"link");
      rejects(fun()->call"file.read"["path",str"test:link/anything"]));
    test"atomic write and CAS"(fun()->
      ignore(call"file.write"["path",str"test:a.txt";"text",str"original";"expected",`Null]);
      rejects(fun()->call"file.write"["path",str"test:a.txt";"text",str"wrong";"expected",`Null]);
      assert(text(get"text"(call"file.read"["path",str"test:a.txt"]))="original"));
    test"snapshot integrity and conflict"(fun()->
      let snapshot=call"blob.capture"["directory",str"test:blobs";"path",str"test:a.txt"]in
      ignore(call"file.write"["path",str"test:a.txt";"text",str"external"]);
      rejects(fun()->call"blob.restore"["directory",str"test:blobs";"path",str"test:a.txt";"sha256",get"sha256"snapshot;"expected",get"sha256"snapshot]);
      ignore(call"blob.restore"["directory",str"test:blobs";"path",str"test:a.txt";"sha256",get"sha256"snapshot;"expected",str(sha"external")]);
      assert(text(get"text"(call"file.read"["path",str"test:a.txt"]))="original"));
    test"transaction rollback"(fun()->
      ignore(call"db.open"["id",str"db";"path",str"test:db.sqlite"]);
      ignore(call"db.script"["id",str"db";"sql",str"CREATE TABLE items(n INTEGER)"]);
      rejects(fun()->call"db.batch"["id",str"db";"commands",arr[
        obj["sql",str"INSERT INTO items VALUES(1)"];obj["sql",str"INSERT INTO missing VALUES(1)"]]]);
      assert(get"rows"(call"db.query"["id",str"db";"sql",str"SELECT COUNT(*) FROM items"])=arr[arr[num 0]]));
    test"database result cap"(fun()->
      rejects(fun()->call"db.query"["id",str"db";"sql",str"SELECT 1 UNION ALL SELECT 2";"max_rows",num 1]));
    test"bounded process output"(fun()->
      let r=call"process.exec"["cwd",str"test:";"command",str"printf hello";"timeout",num 5]in
      assert(get"exit"r=num 0&&get"output"r=str"hello"));
    test"generic JSONL stream"(fun()->
      ignore(call"process.start"["id",str"rpc";"cwd",str"test:";"argv",arr[str"/bin/sh";str"-c";str"printf '{\"value\":7}\\n'"]; "timeout",num 5]);
      let r=call"stream.next"["ids",arr[str"rpc"];"timeout",num 5]in
      assert(get"value"(get"value"r)=num 7);ignore(call"stream.close"["id",str"rpc"]));
    test"argv process preserves literal arguments"(fun()->
      let value="space ' quote $(never-execute)"in
      let r=call"process.run"["cwd",str"test:";"argv",arr[str"/usr/bin/printf";str"%s";str value];"timeout",num 5]in
      assert(get"exit"r=num 0&&get"output"r=str value));
    test"JSON file limit"(fun()->
      ignore(call"file.write"["path",str"test:limit.json";"text",str"{\"value\":12345}"]);
      rejects(fun()->call"json.read"["path",str"test:limit.json";"limit",num 8]));
    test"OS lock releases without deleting the inode"(fun()->
      ignore(call"lock.acquire"["path",str"test:active.lock"]);
      rejects(fun()->call"lock.acquire"["path",str"test:active.lock"]);
      let locked=Filename.concat directory"active.lock"in
      let child ()=match Unix.fork()with
        |0->let fd=Unix.openfile locked[Unix.O_WRONLY]0 in
          (try Unix.lockf fd Unix.F_TLOCK 0;Unix._exit 0 with _->Unix._exit 1)
        |pid->snd(Unix.waitpid[]pid)in
      assert(child()=Unix.WEXITED 1);
      ignore(call"lock.release"["path",str"test:active.lock"]);
      assert(Sys.file_exists locked&&child()=Unix.WEXITED 0));
    test"fragmented LSP frame"(fun()->
      let st=Ports.fresh_stream"lsp"in
      List.iter(Ports.feed st)["Content-Len";"gth: 7\r\n\r";"\n{\"n\":";"1}"];
      assert(Queue.take st.frames="{\"n\":1}"&&Buffer.length st.buffer=0));
    test"ambiguous LSP content length rejected"(fun()->
      let st=Ports.fresh_stream"lsp"in
      rejects(fun()->Ports.feed st"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}"));
    test"stream close is idempotent"(fun()->ignore(call"stream.close"["id",str"closed"]));
    test"owned temporary cleanup"(fun()->
      let r=call"temp.directory"["root",str"test"]in
      let p=text(get"path"r)in ignore(call"file.write"["path",str(p^"/owned");"text",str"x"]);
      ignore(call"temp.remove"["path",str p]);assert(not(Sys.file_exists(text(get"native"r)))));
    Printf.printf"headless: %d generic port checks passed\n%!" !count)
    (fun()->Ports.close ports;Ports.remove_owned directory)

