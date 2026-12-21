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
  by_cols : (int list, Sqlite3.stmt) Hashtbl.t; (* [fetch]'s statements, by the columns given *)
}

type t = {
  db : Sqlite3.db;
  rels : rel_store list;
  rel_map : (string, rel_store) Hashtbl.t;
  meta_set_stmt : Sqlite3.stmt;
}

exception Error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Error s)) fmt

let quote s = "\"" ^ String.concat "\"\"" (String.split_on_char '"' s) ^ "\""

let check db rc what =
  match rc with
  | Sqlite3.Rc.OK | Sqlite3.Rc.DONE | Sqlite3.Rc.ROW -> ()
  | rc -> fail "sqlite: %s failed: %s (%s)" what (Sqlite3.Rc.to_string rc) (Sqlite3.errmsg db)

let exec db sql = check db (Sqlite3.exec db sql) sql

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
    (fun (name, (ri : Elab.rel_info)) -> if ri.Elab.role = Ast.RState then Some (name, ri.Elab.cols) else None)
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

let meta_get db key =
  let st = Sqlite3.prepare db "SELECT value FROM ol_meta WHERE key = ?" in
  check db (Sqlite3.bind st 1 (Sqlite3.Data.TEXT key)) "bind";
  let r =
    match Sqlite3.step st with
    | Sqlite3.Rc.ROW -> (match Sqlite3.column st 0 with Sqlite3.Data.TEXT v -> Some v | _ -> None)
    | _ -> None
  in
  ignore (Sqlite3.finalize st);
  r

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

let set_mode db =
  exec db "PRAGMA busy_timeout=5000";
  match sqlite_mode with
  | "delete" -> exec db "PRAGMA journal_mode=DELETE"; exec db "PRAGMA synchronous=FULL"
  | "wal" -> exec db "PRAGMA journal_mode=WAL"; exec db "PRAGMA synchronous=FULL"
  | "walnormal" -> exec db "PRAGMA journal_mode=WAL"; exec db "PRAGMA synchronous=NORMAL"
  | m -> fail "OL_SQLITE_MODE=%s: expected wal, delete or walnormal" m

(* Opens (or creates) the database. Returns the store, the stored state, the
   last request id, and whether the database was just created. *)
let open_db ?(migrate = false) ?(cold = []) (path : string) (p : Elab.program) : t * db * int * bool =
  let existed = path <> ":memory:" && Sys.file_exists path in
  let db = Sqlite3.db_open path in
  if (not existed) && path <> ":memory:" && not Sys.win32 then
    (try Unix.chmod path 0o600 with Unix.Unix_error _ -> ());
  set_mode db;
  exec db "CREATE TABLE IF NOT EXISTS ol_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)";
  let rels = state_rels p in
  let schema = schema_of ~enums:(schema_enums p) rels in
  let rels = List.map (fun (n, cols) -> (n, store_cols p cols)) rels in
  let fresh = meta_get db "schema" = None in
  (match meta_get db "schema" with
   | Some s when s <> schema && migrate ->
       (* dev mode: keep the tables whose relation is unchanged; drop the
          others (their facts are lost, and said so) *)
       let defs str =
         List.filter_map
           (fun d -> match String.index_opt d '(' with Some i -> Some (String.sub d 0 i, d) | None -> None)
           (String.split_on_char ';' str)
       in
       let old = defs s and now = defs schema in
       List.iter
         (fun (n, d) ->
           if List.assoc_opt n now <> Some d then begin
             let count =
               let st = Sqlite3.prepare db (Printf.sprintf "SELECT count(*) FROM %s" (quote n)) in
               let k = match Sqlite3.step st with Sqlite3.Rc.ROW -> Sqlite3.Data.to_string_coerce (Sqlite3.column st 0) | _ -> "?" in
               ignore (Sqlite3.finalize st);
               k
             in
             Printf.printf "dev: %s changed (%s facts dropped)\n%!" n count;
             exec db (Printf.sprintf "DROP TABLE IF EXISTS %s" (quote n))
           end)
         old;
       meta_set db "schema" schema
   | Some s when s <> schema && additions s schema <> None ->
       (* only new relations: their tables start empty, and nothing stored is touched *)
       (match additions s schema with
        | Some added -> Printf.printf "%s: new relations %s (empty)
%!" path (String.concat ", " added)
        | None -> ());
       meta_set db "schema" schema
   | Some s when s <> schema ->
       fail "%s stores state for a different schema:\n  stored:  %s\n  program: %s\n(to migrate it, declare an input that reads each changed table in its old shape, input old_t(...) from stored t, and next rules that make the new state from it: docs/language.md, Migrations; or use a new database file, or ol run --dev, which drops changed relations)"
         path s schema
   | _ -> ());
  List.iter
    (fun (n, cols) ->
      exec db
        (Printf.sprintf "CREATE TABLE IF NOT EXISTS %s (%s, PRIMARY KEY (%s)) WITHOUT ROWID" (quote n)
           (String.concat ", " (List.map (fun (c, t) -> quote c ^ " " ^ sql_type t ^ " NOT NULL") cols))
           (String.concat ", " (List.map (fun (c, _) -> quote c) cols))))
    rels;
  if fresh then meta_set db "schema" schema;
  (* A cold relation the host reads on demand ([cold]: relation, a
     locator's columns) has an index for each locator, unless the primary
     key (all the columns, in order) already starts with it. *)
  List.iter
    (fun (n, cs) ->
      match List.assoc_opt n rels with
      | Some cols when cs <> [] && cs <> List.init (List.length cs) (fun i -> i) ->
          exec db
            (Printf.sprintf "CREATE INDEX IF NOT EXISTS %s ON %s (%s)"
               (quote ("ol_by_" ^ n ^ "_" ^ String.concat "_" (List.map string_of_int cs)))
               (quote n)
               (String.concat ", " (List.map (fun i -> quote (fst (List.nth cols i))) cs)))
      | _ -> ())
    cold;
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
          by_cols = Hashtbl.create 4;
        })
      rels
  in
  let facts =
    List.concat_map
      (fun (n, cols) ->
        if List.mem_assoc n cold then [] else
        let st =
          Sqlite3.prepare db
            (Printf.sprintf "SELECT %s FROM %s" (String.concat ", " (List.map (fun (c, _) -> quote c) cols)) (quote n))
        in
        let acc = ref [] in
        while Sqlite3.step st = Sqlite3.Rc.ROW do
          acc := (n, List.mapi (fun i (_, t) -> of_data t (Sqlite3.column st i)) cols) :: !acc
        done;
        ignore (Sqlite3.finalize st);
        !acc)
      rels
  in
  let last_rid = match meta_get db "last_rid" with Some v -> int_of_string v | None -> 0 in
  let rel_map = Hashtbl.create (max 16 (List.length stores * 2)) in
  List.iter (fun r -> Hashtbl.replace rel_map r.name r) stores;
  let meta_set_stmt = Sqlite3.prepare db "INSERT OR REPLACE INTO ol_meta(key, value) VALUES (?, ?)" in
  ({ db; rels = stores; rel_map; meta_set_stmt }, facts, last_rid, fresh)

(* ---------- reading on demand ----------

   The facts of a relation the host does not hold in memory (Server, cold
   relations: theories/Cold.v). TRUSTED: [fetch] returns exactly the stored
   facts of [rel] whose columns [cs] have the values [vs], as of the writes
   made so far on this connection (a tick of an open group included). *)

let read_rows (r : rel_store) st =
  let acc = ref [] in
  while Sqlite3.step st = Sqlite3.Rc.ROW do
    acc := (r.name, List.mapi (fun i (_, t) -> of_data t (Sqlite3.column st i)) r.cols) :: !acc
  done;
  !acc

let select_of (r : rel_store) = Printf.sprintf "SELECT %s FROM %s" (String.concat ", " (List.map (fun (c, _) -> quote c) r.cols)) (quote r.name)

let fetch (s : t) (rel : string) (cs : int list) (vs : value list) : db =
  let r = try Hashtbl.find s.rel_map rel with Not_found -> fail "no table for relation %s" rel in
  let st =
    match Hashtbl.find_opt r.by_cols cs with
    | Some st -> st
    | None ->
        let where =
          if cs = [] then "" else " WHERE " ^ String.concat " AND " (List.map (fun i -> quote (fst (List.nth r.cols i)) ^ " = ?") cs)
        in
        let st = Sqlite3.prepare s.db (select_of r ^ where) in
        Hashtbl.replace r.by_cols cs st;
        st
  in
  ignore (Sqlite3.reset st);
  List.iteri (fun i (c, v) -> check s.db (Sqlite3.bind st (i + 1) (to_data (snd (List.nth r.cols c)) v)) "bind") (List.combine cs vs);
  let facts = read_rows r st in
  ignore (Sqlite3.reset st);
  facts

(* All of a relation's stored facts, [chunk] at a time (to check a cold
   state without holding it). *)
let scan ?(chunk = 4096) (s : t) (rel : string) (f : db -> unit) : unit =
  let r = try Hashtbl.find s.rel_map rel with Not_found -> fail "no table for relation %s" rel in
  let st = Sqlite3.prepare s.db (select_of r) in
  let acc = ref [] and n = ref 0 in
  let flush () = if !acc <> [] then (f !acc; acc := []; n := 0) in
  while Sqlite3.step st = Sqlite3.Rc.ROW do
    acc := (r.name, List.mapi (fun i (_, t) -> of_data t (Sqlite3.column st i)) r.cols) :: !acc;
    incr n;
    if !n >= chunk then flush ()
  done;
  ignore (Sqlite3.finalize st);
  flush ()

(* whether two stored facts of [rel] agree on the columns [ks] (a key broken) *)
let key_broken (s : t) (rel : string) (ks : int list) : bool =
  let r = try Hashtbl.find s.rel_map rel with Not_found -> fail "no table for relation %s" rel in
  let sql =
    if ks = [] then Printf.sprintf "SELECT 1 FROM %s LIMIT 1 OFFSET 1" (quote r.name)
    else
      Printf.sprintf "SELECT 1 FROM %s GROUP BY %s HAVING count(*) > 1 LIMIT 1" (quote r.name)
        (String.concat ", " (List.map (fun i -> quote (fst (List.nth r.cols i))) ks))
  in
  let st = Sqlite3.prepare s.db sql in
  let broken = Sqlite3.step st = Sqlite3.Rc.ROW in
  ignore (Sqlite3.finalize st);
  broken

let count (s : t) (rel : string) : int =
  let st = Sqlite3.prepare s.db (Printf.sprintf "SELECT count(*) FROM %s" (quote rel)) in
  let n = match Sqlite3.step st with Sqlite3.Rc.ROW -> (match Sqlite3.column st 0 with Sqlite3.Data.INT n -> Int64.to_int n | _ -> 0) | _ -> 0 in
  ignore (Sqlite3.finalize st);
  n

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

let migration (path : string) (p : Elab.program) : migration option =
  if p.Elab.stored = [] || not (Sys.file_exists path) then None
  else
    let db = Sqlite3.db_open path in
    let close () = ignore (Sqlite3.db_close db) in
    match (try meta_get db "schema" with _ -> None) with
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
          let read table rel cols =
            let st =
              Sqlite3.prepare db
                (Printf.sprintf "SELECT %s FROM %s" (String.concat ", " (List.map (fun (c, _) -> quote c) cols)) (quote table))
            in
            let acc = ref [] in
            while Sqlite3.step st = Sqlite3.Rc.ROW do
              acc := (rel, List.mapi (fun i (_, t) -> of_data t (Sqlite3.column st i)) cols) :: !acc
            done;
            ignore (Sqlite3.finalize st);
            !acc
          in
          let kept =
            List.concat_map (fun (n, cols) -> if List.mem_assoc n changed || not (List.mem_assoc n old) then [] else read n n cols) rels
          in
          let olds =
            List.concat_map
              (fun (n, inp) -> read n inp (cols_of inp))
              resolved
          in
          let last_rid = match meta_get db "last_rid" with Some v -> int_of_string v | None -> 0 in
          let prev_migrations = match meta_get db "migration_count" with Some v -> Option.value ~default:0 (int_of_string_opt v) | None -> 0 in
          close ();
          let commit (state : db) (last_rid : int) =
            let db = Sqlite3.db_open path in
            set_mode db;
            exec db "BEGIN IMMEDIATE";
            (try
               List.iter (fun (n, _) -> exec db (Printf.sprintf "DROP TABLE IF EXISTS %s" (quote n))) changed;
               List.iter
                 (fun (n, cols) ->
                   exec db
                     (Printf.sprintf "CREATE TABLE IF NOT EXISTS %s (%s, PRIMARY KEY (%s)) WITHOUT ROWID" (quote n)
                        (String.concat ", " (List.map (fun (c, t) -> quote c ^ " " ^ sql_type t ^ " NOT NULL") cols))
                        (String.concat ", " (List.map (fun (c, _) -> quote c) cols)));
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
               meta_set db "last_rid" (string_of_int last_rid);
               exec db "COMMIT"
             with e ->
               ignore (Sqlite3.exec db "ROLLBACK");
               ignore (Sqlite3.db_close db);
               raise e);
            ignore (Sqlite3.db_close db)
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

let meta_set_cached (s : t) key value =
  run_stmt s.db s.meta_set_stmt [ Sqlite3.Data.TEXT key; Sqlite3.Data.TEXT value ] "meta write"

(* Lazy group commit: opening a SQLite write transaction is deferred until the
   first non-empty delta, so 100% read-only batches pay zero SQLite overhead. *)
let begin_group (_s : t) =
  group_changes := [];
  group_txn_open := false;
  in_group := true

(* Raises [Error] if the commit fails; the whole group is then rolled back. *)
let end_group (s : t) =
  let was_open = !group_txn_open in
  in_group := false;
  group_txn_open := false;
  let changes = List.rev !group_changes in
  group_changes := [];
  if was_open then begin
    (try
       if changes <> [] then meta_set_cached s "last_rid" (string_of_int !group_rid);
       exec s.db "COMMIT"
     with e -> ignore (Sqlite3.exec s.db "ROLLBACK"); raise e);
    if changes <> [] then !on_commit changes !group_rid
  end

(* Writes a state change given as the facts removed and added (the server
   passes a step's delta, proved to be the difference of its two states:
   Carried.step_ok; it is [diff old new] for the sorted states ticks make). *)
let write_delta (s : t) ~(dels : db) ~(adds : db) ~(last_rid : int) : int * int =
  if dels = [] && adds = [] then (0, 0) else
  let find n = Hashtbl.find s.rel_map n in
  if !in_group && not !group_txn_open then begin
    exec s.db "BEGIN IMMEDIATE";
    group_txn_open := true
  end;
  let start, finish, undo =
    if !in_group then ("SAVEPOINT tick", "RELEASE tick", "ROLLBACK TO tick; RELEASE tick")
    else ("BEGIN IMMEDIATE", "COMMIT", "ROLLBACK")
  in
  exec s.db start;
  (try
     List.iter (fun (n, vs) -> let r = find n in run_stmt s.db r.delete (args_of r.cols vs) "delete") dels;
     List.iter (fun (n, vs) -> let r = find n in run_stmt s.db r.insert (args_of r.cols vs) "insert") adds;
     if not !in_group then meta_set_cached s "last_rid" (string_of_int last_rid);
     exec s.db finish
   with e ->
     ignore (Sqlite3.exec s.db undo);
     raise e);
  if !in_group then begin
    group_changes := (dels, adds) :: !group_changes;
    group_rid := last_rid
  end
  else !on_commit [ (dels, adds) ] last_rid;
  (List.length dels, List.length adds)

let write (s : t) ~(old_state : db) ~(new_state : db) ~(last_rid : int) : int * int =
  let dels, adds = diff old_state new_state in
  write_delta s ~dels ~adds ~last_rid

let close (s : t) =
  ignore (Sqlite3.finalize s.meta_set_stmt);
  List.iter
    (fun r ->
      ignore (Sqlite3.finalize r.insert);
      ignore (Sqlite3.finalize r.delete);
      Hashtbl.iter (fun _ st -> ignore (Sqlite3.finalize st)) r.by_cols)
    s.rels;
  if sqlite_mode <> "delete" then
    (try ignore (Sqlite3.exec s.db "PRAGMA wal_checkpoint(TRUNCATE)") with _ -> ());
  ignore (Sqlite3.db_close s.db)

(* Stores a whole state into a fresh database (initial facts, or an import). *)
let write_all (s : t) (state : db) ~last_rid = ignore (write s ~old_state:[] ~new_state:state ~last_rid)
