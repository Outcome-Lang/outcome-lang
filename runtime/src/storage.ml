(* Durable storage for program state, in SQLite.

   Each [state] relation is a table with one column per declared column and a
   primary key over all of them, so a table holds exactly the relation's set
   of facts. After each tick only the difference between the old and new
   state is written, before the response goes out: in a transaction of its
   own, or with the other ticks of its batch in one (group commit, below).

   This is part of the trusted platform: the verified core only ever sees the
   facts that are loaded here and hands back the next state to store. *)

open Oc_core

type rel_store = {
  name : string;
  cols : (string * Ast.sty) list;
  insert : Sqlite3.stmt;
  delete : Sqlite3.stmt;
}

type t = {
  db : Sqlite3.db;
  path : string;
  rels : rel_store list;
  rel_map : (string, rel_store) Hashtbl.t;
  meta_set_stmt : Sqlite3.stmt;
  meta_get_stmt : Sqlite3.stmt;
  mutable known : string option; (* the last tick id the database has, as far as this server knows ([begin_write]) *)
  mutable reserved : int; (* ids up to here are never given out after a restart ([reserve]) *)
  mutable reserve_at : float; (* not before then, after a failure *)
  unlock : unit -> unit;
}

exception Error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Error s)) fmt

let quote s = "\"" ^ String.concat "\"\"" (String.split_on_char '"' s) ^ "\""

let check db rc what =
  match rc with
  | Sqlite3.Rc.OK | Sqlite3.Rc.DONE | Sqlite3.Rc.ROW -> ()
  | rc -> fail "sqlite: %s failed: %s (%s)" what (Sqlite3.Rc.to_string rc) (Sqlite3.errmsg db)

let exec db sql = check db (Sqlite3.exec db sql) sql

(* the binding's own exceptions (a file that is no database, a value too
   long to bind) as [Error] *)
let guard path f =
  try f () with
  | Sqlite3.Error m | Sqlite3.InternalError m | Sqlite3.SqliteError m | Sqlite3.DataTypeError m -> fail "%s: sqlite: %s" path m
  | Sqlite3.RangeError (i, n) -> fail "%s: sqlite: column %d of %d" path i n

(* ---------- values <-> columns ---------- *)

let sql_type = function Ast.TyInt | Ast.TyBool -> "INTEGER" | _ -> "TEXT"

(* Compound values (unit, pairs, sums, lists) are stored as text in a small
   length-prefixed encoding. *)
let rec encode b = function
  | VUnit -> Buffer.add_char b 'u'
  | VBool x -> Buffer.add_char b (if x then 't' else 'f')
  | VInt z -> Buffer.add_string b ("i" ^ Big_int_Z.string_of_big_int z ^ ";")
  | VStr s -> Buffer.add_string b (Printf.sprintf "s%d:" (String.length s)); Buffer.add_string b s
  | VPair (x, y) -> Buffer.add_char b 'p'; encode b x; encode b y
  | VInl x -> Buffer.add_char b 'l'; encode b x
  | VInr x -> Buffer.add_char b 'r'; encode b x
  | VNil -> Buffer.add_char b 'n'
  | VCons (x, y) -> Buffer.add_char b 'c'; encode b x; encode b y

let decode (s : string) : value =
  let len = String.length s in
  let pos = ref 0 in
  let upto c =
    match String.index_from_opt s !pos c with
    | None -> fail "corrupt stored value (missing delimiter)"
    | Some j ->
        let x = String.sub s !pos (j - !pos) in
        pos := j + 1;
        x
  in
  let rec go depth =
    if depth > 256 then fail "corrupt stored value (nesting too deep)";
    if !pos >= len then fail "corrupt stored value (unexpected end)";
    let c = s.[!pos] in
    incr pos;
    match c with
    | 'u' -> VUnit
    | 't' -> VBool true
    | 'f' -> VBool false
    | 'i' -> (try VInt (Big_int_Z.big_int_of_string (upto ';')) with _ -> fail "corrupt stored integer")
    | 's' ->
        let n = match int_of_string_opt (upto ':') with Some n when n >= 0 && n <= len - !pos -> n | _ -> fail "corrupt stored string length" in
        let x = String.sub s !pos n in
        pos := !pos + n;
        VStr x
    | 'p' -> let x = go (depth + 1) in let y = go (depth + 1) in VPair (x, y)
    | 'l' -> VInl (go (depth + 1))
    | 'r' -> VInr (go (depth + 1))
    | 'n' -> VNil
    | 'c' -> let x = go (depth + 1) in let y = go (depth + 1) in VCons (x, y)
    | _ -> fail "corrupt stored value %S" s
  in
  let v = go 0 in
  if !pos <> len then fail "corrupt stored value (trailing bytes)";
  v

let to_data (ty : Ast.sty) (v : value) : Sqlite3.Data.t =
  match (ty, v) with
  | Ast.TyInt, VInt z when Big_int_Z.is_int_big_int z -> Sqlite3.Data.INT (Int64.of_int (Big_int_Z.int_of_big_int z))
  (* beyond a machine int: exact, as tagged text (bare digits would become a lossy REAL) *)
  | Ast.TyInt, VInt z -> Sqlite3.Data.TEXT ("z" ^ Big_int_Z.string_of_big_int z)
  | Ast.TyBool, VBool b -> Sqlite3.Data.INT (if b then 1L else 0L)
  | (Ast.TyStr | Ast.TyEnum _ | Ast.TyHtml), VStr s -> Sqlite3.Data.TEXT s
  | _ ->
      let b = Buffer.create 32 in
      encode b v;
      Sqlite3.Data.TEXT (Buffer.contents b)

let of_data (ty : Ast.sty) (d : Sqlite3.Data.t) : value =
  match (ty, d) with
  | Ast.TyInt, Sqlite3.Data.INT n -> VInt (Big_int_Z.big_int_of_string (Int64.to_string n))
  | Ast.TyInt, Sqlite3.Data.TEXT s when String.length s > 1 && s.[0] = 'z' ->
      VInt (Big_int_Z.big_int_of_string (String.sub s 1 (String.length s - 1)))
  | Ast.TyBool, Sqlite3.Data.INT n -> VBool (n <> 0L)
  | (Ast.TyStr | Ast.TyEnum _ | Ast.TyHtml), Sqlite3.Data.TEXT s -> VStr s
  | _, Sqlite3.Data.TEXT s -> decode s
  | _ -> fail "unexpected stored value %s" (Sqlite3.Data.to_string_debug d)

(* ---------- opening ---------- *)

let state_rels (p : Elab.program) =
  List.filter_map
    (fun (name, (ri : Elab.rel_info)) ->
      if ri.Elab.role = Ast.RState && not (List.mem name p.Elab.transients) then Some (name, ri.Elab.cols) else None)
    p.Elab.rels

(* How a column is stored: a newtype or refinement as its base type, an enum
   with values as structured text (TyUnit stands for "not a plain value"). *)
let rec store_ty (p : Elab.program) (t : Ast.sty) =
  match t with
  | Ast.TyEnum n when List.mem_assoc n p.Elab.nominal_tys -> store_ty p (List.assoc n p.Elab.nominal_tys)
  | Ast.TyEnum n when List.mem_assoc n p.Elab.union_tys -> Ast.TyUnit
  | t -> t

let store_cols p cols = List.map (fun (c, t) -> (c, store_ty p t)) cols

(* the enums a schema lists, with the cases (and values) of enums with values *)
let schema_enums (p : Elab.program) =
  p.Elab.enums
  @ List.map
      (fun (n, cs) ->
        ( n,
          List.map
            (fun (x, fs) ->
              if fs = [] then x else x ^ "(" ^ String.concat "," (List.map (fun (f, t) -> f ^ ":" ^ Ast.show_sty t) fs) ^ ")")
            cs ))
      p.Elab.union_tys
  @ List.map (fun (n, b) -> (n, [ "=" ^ Ast.show_sty b ])) p.Elab.nominal_tys

(* The relations a new schema adds to an old one, if it only adds: every stored
   relation is still there, declared exactly as before. *)
let additions old_schema new_schema =
  let defs str =
    List.filter_map
      (fun d -> match String.index_opt d '(' with Some i -> Some (String.sub d 0 i, d) | None -> None)
      (String.split_on_char ';' str)
  in
  let old = defs old_schema and now = defs new_schema in
  if List.for_all (fun (n, d) -> List.assoc_opt n now = Some d) old then
    Some (List.filter_map (fun (n, _) -> if List.mem_assoc n old then None else Some n) now)
  else None

(* A column's type as the schema records it: an enum with its cases, so a
   database written when the enum had other cases is not read as this one. *)
let rec schema_ty (enums : (string * string list) list) (t : Ast.sty) =
  match t with
  | Ast.TyEnum n -> n ^ "{" ^ String.concat "|" (Option.value ~default:[] (List.assoc_opt n enums)) ^ "}"
  | Ast.TyList t -> "list<" ^ schema_ty enums t ^ ">"
  | Ast.TyOpt t -> "option<" ^ schema_ty enums t ^ ">"
  | Ast.TyPair (a, b) -> "(" ^ schema_ty enums a ^ ", " ^ schema_ty enums b ^ ")"
  | Ast.TyRec fs -> "(" ^ String.concat ", " (List.map (fun (f, t) -> f ^ ": " ^ schema_ty enums t) fs) ^ ")"
  | t -> Ast.show_sty t

let schema_of ?(enums = []) rels =
  String.concat ";"
    (List.map (fun (n, cols) ->
         n ^ "(" ^ String.concat "," (List.map (fun (c, t) -> c ^ ":" ^ schema_ty enums t) cols) ^ ")")
       rels)

let defs_of str =
  List.filter_map
    (fun d -> match String.index_opt d '(' with Some i -> Some (String.sub d 0 i, d) | None -> None)
    (String.split_on_char ';' str)

(* every row of a query; an error in the middle is an error, not the end *)
let rows db st what f =
  let rec go () =
    match Sqlite3.step st with
    | Sqlite3.Rc.ROW -> f (); go ()
    | Sqlite3.Rc.DONE -> ()
    | rc -> check db rc what
  in
  Fun.protect ~finally:(fun () -> ignore (Sqlite3.finalize st)) go

let query_one db sql args =
  let st = Sqlite3.prepare db sql in
  List.iteri (fun i a -> check db (Sqlite3.bind st (i + 1) (Sqlite3.Data.TEXT a)) "bind") args;
  let r = ref None in
  rows db st sql (fun () -> if !r = None then r := Some (Sqlite3.column st 0));
  !r

let has_table db name = query_one db "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = ?" [ name ] <> None

let meta_get db key =
  match query_one db "SELECT value FROM ol_meta WHERE key = ?" [ key ] with Some (Sqlite3.Data.TEXT v) -> Some v | _ -> None

let meta_int db key =
  match meta_get db key with
  | None -> None
  | Some v -> ( match int_of_string_opt v with Some n -> Some n | None -> fail "ol_meta has %s = %S, which is no number" key v)

(* the last tick id given out, as far as the database knows *)
let last_id db = max (Option.value ~default:0 (meta_int db "last_rid")) (Option.value ~default:0 (meta_int db "rid_reserved"))

let meta_set db key value =
  let st = Sqlite3.prepare db "INSERT OR REPLACE INTO ol_meta(key, value) VALUES (?, ?)" in
  check db (Sqlite3.bind st 1 (Sqlite3.Data.TEXT key)) "bind";
  check db (Sqlite3.bind st 2 (Sqlite3.Data.TEXT value)) "bind";
  check db (Sqlite3.step st) "meta write";
  ignore (Sqlite3.finalize st)

let run_stmt db st (args : Sqlite3.Data.t list) what =
  ignore (Sqlite3.reset st);
  List.iteri (fun i a -> check db (Sqlite3.bind st (i + 1) a) "bind") args;
  check db (Sqlite3.step st) what

let args_of cols (vs : value list) = List.map2 (fun (_, t) v -> to_data t v) cols vs

(* Journal mode (OL_SQLITE_MODE):
   - wal (default): WAL with full sync. Durable: a commit is synced to the
     -wal file before anything the tick sends goes out, one fsync per commit
     (the rollback journal needs several). The database is three files
     (.sqlite, -wal, -shm): back it up with sqlite3's .backup, not by copying
     the .sqlite file alone, and it cannot be opened read-only.
   - delete: rollback journal with full sync; every commit lands in the
     database file itself. For network or read-only filesystems, or when
     another machine (e.g. the Windows side of a Docker Desktop bind mount)
     opens the database while the server runs: WAL's -shm index is shared
     memory and is not coherent across such boundaries.
   - walnormal: WAL with synchronous=NORMAL. A process crash loses nothing,
     but a power or OS crash can lose the last acknowledged commits, so it
     breaks "nothing is sent before it is stored"; opt-in only. *)
let sqlite_mode = Option.value ~default:"wal" (Sys.getenv_opt "OL_SQLITE_MODE")

(* how long a write waits for another program's (a backup's, sqlite3's) *)
let busy_ms = match Option.bind (Sys.getenv_opt "OL_SQLITE_BUSY_MS") int_of_string_opt with Some n when n >= 0 -> n | _ -> 5000

let wait_if_busy db = exec db (Printf.sprintf "PRAGMA busy_timeout=%d" busy_ms)

let set_mode db =
  wait_if_busy db;
  match sqlite_mode with
  | "delete" -> exec db "PRAGMA journal_mode=DELETE"; exec db "PRAGMA synchronous=FULL"
  | "wal" -> exec db "PRAGMA journal_mode=WAL"; exec db "PRAGMA synchronous=FULL"
  | "walnormal" -> exec db "PRAGMA journal_mode=WAL"; exec db "PRAGMA synchronous=NORMAL"
  | m -> fail "OL_SQLITE_MODE=%s: expected wal, delete or walnormal" m

(* ---------- one server per database ----------

   A server keeps the whole state in memory and stores what each tick
   changes: two on one database would each write over the other's, knowing
   nothing of it. So a server holds an operating system lock on PATH.lock
   while it runs, which is gone when the process is, however it ended (the
   file stays, and means nothing by itself). It is not a lock on the
   database file: sqlite3 reads and backs that up while the server runs, and
   closing a second descriptor of it would drop SQLite's own locks. Where
   the lock cannot be had (a file system without locks, a directory that
   cannot be written) the server says so and goes on; [begin_write] still
   notices another writer. A process may open one database more than once. *)
let locks : (string, int ref * Unix.file_descr option) Hashtbl.t = Hashtbl.create 4

let lock path : unit -> unit =
  if path = ":memory:" || Sys.getenv_opt "OL_DB_LOCK" = Some "off" then ignore
  else begin
    let real =
      try Unix.realpath path
      with Unix.Unix_error _ -> (
        try Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path) with Unix.Unix_error _ -> path)
    in
    let holders, fd =
      match Hashtbl.find_opt locks real with
      | Some l -> l
      | None ->
          let file = real ^ ".lock" in
          let without e =
            Printf.printf "warning: no lock on %s (%s): another server on the same database would not be stopped\n%!" file
              (Unix.error_message e);
            None
          in
          let fd =
            match Unix.openfile file [ Unix.O_RDWR; Unix.O_CREAT; Unix.O_CLOEXEC ] 0o600 with
            | exception Unix.Unix_error (e, _, _) -> without e
            | fd -> (
                match Unix.lockf fd Unix.F_TLOCK 0 with
                | () -> Some fd
                | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EACCES | Unix.EWOULDBLOCK), _, _) ->
                    Unix.close fd;
                    fail
                      "%s is in use by another server (it holds %s). Two servers on one database would write over each other's state: stop that one first, or give this one a database of its own"
                      path file
                | exception Unix.Unix_error (e, _, _) -> Unix.close fd; without e)
          in
          let l = (ref 0, fd) in
          Hashtbl.replace locks real l;
          l
    in
    incr holders;
    let held = ref true in
    fun () ->
      if !held then begin
        held := false;
        decr holders;
        if !holders = 0 then begin
          Hashtbl.remove locks real;
          Option.iter (fun fd -> try Unix.close fd with Unix.Unix_error _ -> ()) fd
        end
      end
  end

(* ---------- reading ----------

   A table that cannot be read whole, or whose values are not what the
   schema says, stops the start: a server that ran on part of its state
   would answer from it, and store what follows from it. Nothing here
   changes a damaged database. OL_DB_ACCEPT_LOSS=1 starts on what can be
   read. *)
let accept_loss () = Sys.getenv_opt "OL_DB_ACCEPT_LOSS" = Some "1"

let damaged path table what =
  if accept_loss () then
    Printf.printf "warning: %s: the table %s %s; going on without what is lost (OL_DB_ACCEPT_LOSS=1)\n%!" path table what
  else
    fail
      "%s: the table %s %s. The server does not start with part of its state, and has changed nothing. To recover:\n\
      \  - restore a backup of the database, or\n\
      \  - read what can be read into a new file, and start on that: sqlite3 %s .recover | sqlite3 recovered.sqlite\n\
      \  - or start on this one without the facts that are lost: OL_DB_ACCEPT_LOSS=1"
      path table what (Filename.quote path)

(* the facts of [table], as facts of [rel] *)
let read_table path db table rel cols =
  let acc = ref [] and n = ref 0 and bad = ref 0 and why = ref "" in
  let read st =
    let rec go () =
      match Sqlite3.step st with
      | Sqlite3.Rc.ROW ->
          (match List.mapi (fun i (_, t) -> of_data t (Sqlite3.column st i)) cols with
           | vs -> incr n; acc := (rel, vs) :: !acc
           | exception (Error m | Failure m | Invalid_argument m) -> incr bad; why := m);
          go ()
      | Sqlite3.Rc.DONE -> ()
      | (Sqlite3.Rc.BUSY | Sqlite3.Rc.LOCKED) as rc -> check db rc ("reading the table " ^ table ^ " of " ^ path)
      | rc ->
          damaged path table
            (Printf.sprintf "cannot be read whole (%s: %s; %d facts came before that)" (Sqlite3.Rc.to_string rc) (Sqlite3.errmsg db) !n)
    in
    go ()
  in
  (match
     Sqlite3.prepare db
       (Printf.sprintf "SELECT %s FROM %s" (String.concat ", " (List.map (fun (c, _) -> quote c) cols)) (quote table))
   with
   | exception Sqlite3.Error m -> damaged path table ("cannot be read (" ^ m ^ ")")
   | st -> Fun.protect ~finally:(fun () -> ignore (Sqlite3.finalize st)) (fun () -> read st));
  if !bad > 0 then
    damaged path table (Printf.sprintf "has %d fact%s that cannot be read (%s)" !bad (if !bad = 1 then "" else "s") !why);
  !acc

let create_table (n, cols) =
  Printf.sprintf "CREATE TABLE IF NOT EXISTS %s (%s, PRIMARY KEY (%s)) WITHOUT ROWID" (quote n)
    (String.concat ", " (List.map (fun (c, t) -> quote c ^ " " ^ sql_type t ^ " NOT NULL") cols))
    (String.concat ", " (List.map (fun (c, _) -> quote c) cols))

(* A table is named as its relation, and SQLite reads names in any case:
   two relations on one table, or one on this module's own, would mix. *)
let check_names path rels =
  let low (n, _) = String.lowercase_ascii n in
  List.iteri
    (fun i ((n, _) as r) ->
      if low r = "ol_meta" || String.starts_with ~prefix:"sqlite_" (low r) then
        fail "%s: a state relation cannot be stored under the name %s, which the database uses itself: rename it" path n;
      List.iteri
        (fun j ((m, _) as r') ->
          if j > i && low r = low r' then
            fail "%s: the state relations %s and %s differ only in case, and SQLite would keep both in one table: rename one" path n m)
        rels)
    rels

let transaction db f =
  exec db "BEGIN IMMEDIATE";
  match f (); exec db "COMMIT" with
  | () -> ()
  | exception e -> ignore (Sqlite3.exec db "ROLLBACK"); raise e

(* Opens (or creates) the database. Returns the store, the stored state, the
   last request id, and whether the database is new: it was just created, or
   a server that created it ended before it had stored the initial state. *)
let rec open_db ?(migrate = false) (path : string) (p : Elab.program) : t * db * int * bool =
  check_names path (state_rels p);
  let unlock = lock path in
  try guard path (fun () -> open_locked ~migrate path p unlock) with e -> unlock (); raise e

and open_locked ~migrate path p unlock =
  (* a new file is this user's from the start, not once it has been made *)
  if path <> ":memory:" && not Sys.win32 then
    (match Unix.openfile path [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_EXCL; Unix.O_CLOEXEC ] 0o600 with
     | fd -> Unix.close fd
     | exception Unix.Unix_error _ -> ());
  let db = Sqlite3.db_open path in
  match open_with ~migrate path p unlock db with
  | r -> r
  | exception e -> ignore (Sqlite3.db_close db); raise e

(* It reads everything before it writes anything, so that what stops the
   start leaves the file as it was. *)
and open_with ~migrate path p unlock db =
  wait_if_busy db;
  let rels = state_rels p in
  let schema = schema_of ~enums:(schema_enums p) rels in
  let rels = List.map (fun (n, cols) -> (n, store_cols p cols)) rels in
  let count n =
    match query_one db (Printf.sprintf "SELECT count(*) FROM %s" (quote n)) [] with
    | Some d -> Sqlite3.Data.to_string_coerce d
    | None -> "?"
  in
  let has_meta, stored =
    match
      guard path (fun () ->
          let m = has_table db "ol_meta" in
          (m, if m then meta_get db "schema" else None))
    with
    | r -> r
    | exception Error m -> fail "%s (if the file is damaged, restore a backup of it; nothing in it was changed)" m
  in
  let old = match stored with Some s -> defs_of s | None -> [] and now = defs_of schema in
  let changed = List.filter (fun (n, d) -> List.assoc_opt n now <> Some d) old in
  let dropped =
    match stored with
    | None ->
        List.iter
          (fun (n, _) ->
            if has_table db n && count n <> "0" then
              fail "%s has a table %s with facts, but no record of the schema they were stored under (ol_meta): it was not made by ol, or is damaged. Restore a backup, or use a new database file" path n)
          rels;
        []
    | Some s when s = schema -> []
    | Some _ when migrate ->
        (* dev mode: keep the tables whose relation is unchanged; drop the
           others (their facts are lost, and said so) *)
        List.iter (fun (n, _) -> Printf.printf "dev: %s changed (%s facts dropped)\n%!" n (if has_table db n then count n else "no")) changed;
        List.map fst changed
    | Some s -> (
        match additions s schema with
        | Some added ->
            (* only new relations: their tables start empty, and nothing stored is touched *)
            Printf.printf "%s: new relations %s (empty)\n%!" path (String.concat ", " added);
            []
        | None ->
            fail "%s stores state for a different schema:\n  stored:  %s\n  program: %s\n(to migrate it, declare an input that reads each changed table in its old shape, input old_t(...) from stored t, and next rules that make the new state from it: docs/language.md, Migrations; or use a new database file, or ol run --dev, which drops changed relations)"
              path s schema)
  in
  let missing = List.filter (fun (n, _) -> not (has_table db n)) rels in
  List.iter (fun (n, _) -> if List.assoc_opt n old <> None && not (List.mem n dropped) then damaged path n "is missing") missing;
  let known = if has_meta then meta_get db "last_rid" else None in
  let last = if has_meta then last_id db else 0 in
  let reserved = if has_meta then Option.value ~default:0 (meta_int db "rid_reserved") else 0 in
  let initialised = known <> None || (has_meta && meta_get db "initialised" <> None) in
  let facts =
    List.concat_map
      (fun (n, cols) -> if List.mem n dropped || List.mem_assoc n missing then [] else read_table path db n n cols)
      rels
  in
  set_mode db;
  if stored <> Some schema || missing <> [] then
    (* all at once, so that a crash leaves the database as it was *)
    transaction db (fun () ->
        exec db "CREATE TABLE IF NOT EXISTS ol_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)";
        List.iter (fun n -> exec db (Printf.sprintf "DROP TABLE IF EXISTS %s" (quote n))) dropped;
        List.iter (fun r -> exec db (create_table r)) rels;
        meta_set db "schema" schema);
  let stores =
    List.map
      (fun (n, cols) ->
        let qs = String.concat ", " (List.map (fun _ -> "?") cols) in
        let where = String.concat " AND " (List.map (fun (c, _) -> quote c ^ " = ?") cols) in
        {
          name = n;
          cols;
          insert = Sqlite3.prepare db (Printf.sprintf "INSERT OR IGNORE INTO %s VALUES (%s)" (quote n) qs);
          delete = Sqlite3.prepare db (Printf.sprintf "DELETE FROM %s WHERE %s" (quote n) where);
        })
      rels
  in
  let rel_map = Hashtbl.create (max 16 (List.length stores * 2)) in
  List.iter (fun r -> Hashtbl.replace rel_map r.name r) stores;
  let meta_set_stmt = Sqlite3.prepare db "INSERT OR REPLACE INTO ol_meta(key, value) VALUES (?, ?)" in
  let meta_get_stmt = Sqlite3.prepare db "SELECT value FROM ol_meta WHERE key = ?" in
  let transient_init = List.filter (fun (r, _) -> List.mem r p.Elab.transients) p.Elab.init in
  let is_new = (not initialised) && facts = [] in
  let loaded = if is_new then facts else norm (facts @ transient_init) in
  ( { db; path; rels = stores; rel_map; meta_set_stmt; meta_get_stmt; known; reserved; reserve_at = 0.; unlock },
    loaded, last, is_new )

(* ---------- migrating ----------

   A database written for another shape of the program's state is migrated
   when the program says how: [input old_todo(...) from stored todo] reads
   the stored table [todo] in its old shape (Elab.program.stored), and the
   program's next rules make the new state from it. [migration] reads, and
   changes nothing: the state relations whose shape did not change, and the
   old facts of the changed ones as facts of those inputs. The server runs one
   tick on them (Server.migrate); [commit] then writes the new state and the
   new schema in one transaction, so a crash leaves the old database as it
   was. Nothing is migrated without a declaration for it: a stored table whose
   shape changed and that no input reads is refused, as before. *)

type migration = {
  kept : db; (* the stored facts of the relations whose shape did not change *)
  old : db; (* the stored facts of the others, as facts of the inputs that read them *)
  changed : string list; (* the tables read in their old shape *)
  last_rid : int; (* the stored last tick id *)
  commit : db -> int -> unit; (* writes the new state, schema and last tick id *)
}

let rec migration (path : string) (p : Elab.program) : migration option =
  if p.Elab.stored = [] || not (Sys.file_exists path) then None
  else guard path (fun () -> migration_of path p)

and migration_of path p =
    let db = Sqlite3.db_open path in
    let closed = ref false in
    let close () = if not !closed then (closed := true; ignore (Sqlite3.db_close db)) in
    Fun.protect ~finally:close @@ fun () ->
    wait_if_busy db;
    match if has_table db "ol_meta" then meta_get db "schema" else None with
    | None -> close (); None
    | Some s ->
        let rels = state_rels p in
        let schema = schema_of ~enums:(schema_enums p) rels in
        let rels = List.map (fun (n, cols) -> (n, store_cols p cols)) rels in
        if s = schema || additions s schema <> None then (close (); None)
        else begin
          let old = defs_of s and now = defs_of schema in
          let changed = List.filter (fun (n, d) -> List.assoc_opt n now <> Some d) old in
          let input_of_shape table stored_def =
            let matching =
              List.find_opt
                (fun (inp, t) ->
                  t = table
                  &&
                  let cols = match List.assoc_opt inp p.Elab.rels with Some ri -> ri.Elab.cols | None -> [] in
                  schema_of ~enums:(schema_enums p) [ (table, cols) ] = stored_def)
                p.Elab.stored
            in
            match matching with
            | Some x -> Some x
            | None -> List.find_opt (fun (_, t) -> t = table) p.Elab.stored
          in
          let cols_of r = match List.assoc_opt r p.Elab.rels with Some ri -> store_cols p ri.Elab.cols | None -> [] in
          (* each changed table is read by an input of exactly its old shape;
             multiple historical shapes for the same stored table are supported *)
          let resolved =
            List.map
              (fun (n, d) ->
                match input_of_shape n d with
                | None ->
                    close ();
                    fail
                      "%s stores %s, which the program %s; to migrate it, declare an input that reads it in that shape, as in\n  input old_%s(...) from stored %s\nand next rules that make the new state from it"
                      path d (if List.mem_assoc n now then "now declares as " ^ List.assoc n now else "no longer has") n n
                | Some (inp, _) ->
                    let want =
                      schema_of ~enums:(schema_enums p)
                        [ (n, match List.assoc_opt inp p.Elab.rels with Some ri -> ri.Elab.cols | None -> []) ]
                    in
                    if want <> d then begin
                      close ();
                      fail "%s stores %s, but the input %s reads it as %s: declare it with exactly the stored columns" path d inp want
                    end;
                    (n, inp))
              changed
          in
          let read table rel cols = read_table path db table rel cols in
          let kept =
            List.concat_map (fun (n, cols) -> if List.mem_assoc n changed || not (List.mem_assoc n old) then [] else read n n cols) rels
          in
          let olds =
            List.concat_map
              (fun (n, inp) -> read n inp (cols_of inp))
              resolved
          in
          let last_rid = last_id db in
          let prev_migrations = Option.value ~default:0 (meta_int db "migration_count") in
          close ();
          let commit (state : db) (last_rid : int) =
            guard path @@ fun () ->
            let db = Sqlite3.db_open path in
            Fun.protect ~finally:(fun () -> ignore (Sqlite3.db_close db)) @@ fun () ->
            set_mode db;
            transaction db (fun () ->
                List.iter (fun (n, _) -> exec db (Printf.sprintf "DROP TABLE IF EXISTS %s" (quote n))) changed;
                List.iter
                  (fun (n, cols) ->
                    exec db (create_table (n, cols));
                    exec db (Printf.sprintf "DELETE FROM %s" (quote n));
                    let ins =
                      Sqlite3.prepare db
                        (Printf.sprintf "INSERT OR IGNORE INTO %s VALUES (%s)" (quote n)
                           (String.concat ", " (List.map (fun _ -> "?") cols)))
                    in
                    List.iter (fun (r, vs) -> if r = n then run_stmt db ins (args_of cols vs) "insert") state;
                    ignore (Sqlite3.finalize ins))
                  rels;
                meta_set db "prev_schema" s;
                meta_set db "migration_count" (string_of_int (prev_migrations + 1));
                meta_set db "schema" schema;
                meta_set db "last_rid" (string_of_int last_rid))
          in
          Some { kept; old = olds; changed = List.map fst changed; last_rid; commit }
        end

(* ---------- writing ---------- *)

(* Facts in [a] but not [b], and in [b] but not [a]; both strictly sorted. *)
let diff (a : db) (b : db) : db * db =
  let rec go a b dels adds =
    match (a, b) with
    | [], [] -> (List.rev dels, List.rev adds)
    | x :: a', [] -> go a' [] (x :: dels) adds
    | [], y :: b' -> go [] b' dels (y :: adds)
    | x :: a', y :: b' -> (
        match fact_cmp x y with
        | Eq -> go a' b' dels adds
        | Lt -> go a' b (x :: dels) adds
        | Gt -> go a b' dels (y :: adds))
  in
  go a b [] []

(* Group commit: the ticks of a batch are written in one transaction
   ([begin_group] ... [end_group]), so they share one synced commit. Each
   tick's writes are a savepoint of their own, so a tick whose writes fail
   is undone alone, as it would be in a transaction of its own. Nothing a
   tick does is sent before [end_group] returns (Server.drain). *)
let in_group = ref false
let group_txn_open = ref false

(* Called with the changes of each synced commit (one tick's, or a whole
   group's: deleted and inserted facts, in order) and the last tick id, once
   it is synced and before anything its ticks send goes out (for tests and
   benchmarks that watch commits). *)
let on_commit : ((db * db) list -> int -> unit) ref = ref (fun _ _ -> ())

(* the changes of the group so far, newest first, and its last tick id *)
let group_changes : (db * db) list ref = ref []
let group_rid = ref 0

(* why the group cannot be stored any more, once it cannot: its other writes
   fail at once, instead of each waiting for the same locked database *)
let group_failed : string option ref = ref None

let meta_set_cached (s : t) key value =
  run_stmt s.db s.meta_set_stmt [ Sqlite3.Data.TEXT key; Sqlite3.Data.TEXT value ] "meta write"

(* Opens the transaction of a commit. What is stored must still be what this
   server stored last: if another has written since (where the lock could
   not be had), nothing of this one's is written over it. *)
let begin_write (s : t) =
  exec s.db "BEGIN IMMEDIATE";
  let st = s.meta_get_stmt in
  match
    ignore (Sqlite3.reset st);
    check s.db (Sqlite3.bind st 1 (Sqlite3.Data.TEXT "last_rid")) "bind";
    let rc = Sqlite3.step st in
    check s.db rc "meta read";
    let now = match rc with Sqlite3.Rc.ROW -> (match Sqlite3.column st 0 with Sqlite3.Data.TEXT v -> Some v | _ -> None) | _ -> None in
    ignore (Sqlite3.reset st);
    let show = Option.value ~default:"none" in
    if now <> s.known then
      fail "%s was changed by another server (its last tick is %s, and this server's %s). Nothing more is stored from here: stop one of them, and restart this one to load what is stored"
        s.path (show now) (show s.known)
  with
  | () -> ()
  | exception e -> ignore (Sqlite3.exec s.db "ROLLBACK"); raise e

let commit_write (s : t) rid =
  meta_set_cached s "last_rid" (string_of_int rid);
  exec s.db "COMMIT";
  s.known <- Some (string_of_int rid)

(* Ticks that change nothing store nothing, so a restarted server would give
   their ids out again. So ids are set aside in blocks, one small write for
   each, and a restart goes on after the block. The next block is asked for
   when half of one is left: not while a group's transaction is open, which
   could still be rolled back, and the block with it. *)
let block = 8192

let reserve (s : t) rid =
  if rid + (block / 2) > s.reserved && (not !group_txn_open) && Unix.gettimeofday () >= s.reserve_at then begin
    let upto = rid + block in
    match guard s.path (fun () -> meta_set_cached s "rid_reserved" (string_of_int upto)) with
    | () -> s.reserved <- upto
    | exception Error e ->
        s.reserve_at <- Unix.gettimeofday () +. 10.;
        Printf.printf "warning: tick ids could not be set aside: %s\n%!" e
  end

(* Lazy group commit: opening a SQLite write transaction is deferred until the
   first non-empty delta, so 100% read-only batches pay zero SQLite overhead. *)
let begin_group (_s : t) =
  group_changes := [];
  group_txn_open := false;
  group_failed := None;
  in_group := true

(* Raises [Error] if the commit fails; the whole group is then rolled back. *)
let end_group (s : t) =
  let was_open = !group_txn_open and broken = !group_failed in
  in_group := false;
  group_txn_open := false;
  group_failed := None;
  let changes = List.rev !group_changes in
  group_changes := [];
  if was_open then begin
    (try
       Option.iter (fun why -> raise (Error why)) broken;
       guard s.path (fun () -> if changes <> [] then commit_write s !group_rid else exec s.db "COMMIT")
     with e -> ignore (Sqlite3.exec s.db "ROLLBACK"); raise e);
    if changes <> [] then !on_commit changes !group_rid
  end

(* Writes a state change given as the facts removed and added (the server
   passes a step's delta, proved to be the difference of its two states:
   Carried.step_ok; it is [diff old new] for the sorted states ticks make). *)
let write_delta (s : t) ~(dels : db) ~(adds : db) ~(last_rid : int) : int * int =
  (* Transient state relations are kept in memory only and have no SQLite table. *)
  let dels = List.filter (fun (n, _) -> Hashtbl.mem s.rel_map n) dels in
  let adds = List.filter (fun (n, _) -> Hashtbl.mem s.rel_map n) adds in
  if dels = [] && adds = [] then (0, 0) else
  let find n = Hashtbl.find s.rel_map n in
  let changes () =
    List.iter (fun (n, vs) -> let r = find n in run_stmt s.db r.delete (args_of r.cols vs) "delete") dels;
    List.iter (fun (n, vs) -> let r = find n in run_stmt s.db r.insert (args_of r.cols vs) "insert") adds
  in
  guard s.path (fun () ->
    if !in_group then begin
      Option.iter (fun why -> raise (Error why)) !group_failed;
      if not !group_txn_open then begin
        (try begin_write s with Error why as e -> group_failed := Some why; raise e);
        group_txn_open := true
      end;
      exec s.db "SAVEPOINT tick";
      match changes (); exec s.db "RELEASE tick" with
      | () -> group_changes := (dels, adds) :: !group_changes; group_rid := last_rid
      | exception e ->
          (* some errors (a full disk) end the whole transaction: then the
             ticks before this one are gone too, and none may follow *)
          if Sqlite3.exec s.db "ROLLBACK TO tick; RELEASE tick" <> Sqlite3.Rc.OK then
            group_failed := Some (match e with Error why -> why | e -> Printexc.to_string e);
          raise e
    end
    else begin
      begin_write s;
      (try changes (); commit_write s last_rid with e -> ignore (Sqlite3.exec s.db "ROLLBACK"); raise e);
      !on_commit [ (dels, adds) ] last_rid
    end);
  (List.length dels, List.length adds)

let write (s : t) ~(old_state : db) ~(new_state : db) ~(last_rid : int) : int * int =
  let dels, adds = diff old_state new_state in
  write_delta s ~dels ~adds ~last_rid

let close (s : t) =
  ignore (Sqlite3.finalize s.meta_set_stmt);
  ignore (Sqlite3.finalize s.meta_get_stmt);
  List.iter (fun r -> ignore (Sqlite3.finalize r.insert); ignore (Sqlite3.finalize r.delete)) s.rels;
  if sqlite_mode <> "delete" then
    (try ignore (Sqlite3.exec s.db "PRAGMA wal_checkpoint(TRUNCATE)") with _ -> ());
  ignore (Sqlite3.db_close s.db);
  s.unlock ()

(* Stores a whole state into a new database (initial facts, or an import),
   and that it has one: until then the database counts as new. *)
let write_all (s : t) (state : db) ~last_rid =
  let persisted = List.filter (fun (n, _) -> Hashtbl.mem s.rel_map n) state in
  guard s.path (fun () ->
      begin_write s;
      try
        List.iter (fun (n, vs) -> let r = Hashtbl.find s.rel_map n in run_stmt s.db r.insert (args_of r.cols vs) "insert") persisted;
        meta_set_cached s "initialised" "1";
        commit_write s last_rid
      with e -> ignore (Sqlite3.exec s.db "ROLLBACK"); raise e);
  if persisted <> [] then !on_commit [ ([], persisted) ] last_rid
