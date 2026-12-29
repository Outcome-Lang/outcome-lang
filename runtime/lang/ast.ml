(* Surface syntax of .ol programs. *)

type pos = { line : int; col : int }

(* A module's positions are its lines plus [k * module_lines] for the k-th
   module a program uses, so a position also says which file it is in.
   Where ints are narrower (31 bits in WebAssembly, the playground), a
   module gets ten million lines rather than a billion. *)
let module_lines = if Sys.int_size >= 62 then 1_000_000_000 else 10_000_000
let files : (int, string) Hashtbl.t = Hashtbl.create 8

let file_of (p : pos) = Hashtbl.find_opt files (p.line / module_lines)
let line_in (p : pos) = p.line mod module_lines

let show_pos p =
  match file_of p with
  | Some f -> Printf.sprintf "%s:%d:%d" f (line_in p) p.col
  | None -> Printf.sprintf "%d:%d" p.line p.col

let show_line p =
  if p.line < module_lines then string_of_int p.line
  else
    match file_of p with
    | Some f -> Printf.sprintf "%d of %s" (line_in p) f
    | None -> string_of_int (line_in p)

(* "FILE:LINE:COL" for an error in [file] (or in a module it uses) *)
let where (file : string) (p : pos) = match file_of p with Some _ -> show_pos p | None -> file ^ ":" ^ show_pos p

(* Messages say "line N"; for a line of a module, "line N of FILE". *)
let readable (msg : string) =
  let b = Buffer.create (String.length msg) in
  let n = String.length msg in
  let i = ref 0 in
  while !i < n do
    if msg.[!i] >= '0' && msg.[!i] <= '9' && (!i = 0 || not (msg.[!i - 1] >= '0' && msg.[!i - 1] <= '9')) then begin
      let j = ref !i in
      while !j < n && msg.[!j] >= '0' && msg.[!j] <= '9' do incr j done;
      let digits = String.sub msg !i (!j - !i) in
      (match int_of_string_opt digits with
       | Some v when v >= module_lines && Hashtbl.mem files (v / module_lines) && !j - !i <= 12 ->
           Buffer.add_string b (Printf.sprintf "%d of %s" (v mod module_lines) (Hashtbl.find files (v / module_lines)))
       | _ -> Buffer.add_string b digits);
      i := !j
    end
    else (Buffer.add_char b msg.[!i]; incr i)
  done;
  Buffer.contents b

exception Error of pos * string

(* When multi-error recovery collects multiple diagnostics in one pass, all of
   them are recorded here in source order (for `ol check --json` and editors). *)
let all_errors : (pos * string) list ref = ref []

let error pos fmt = Printf.ksprintf (fun msg -> raise (Error (pos, msg))) fmt

(* Warnings of the last compile: the program means what it says, but says it
   in a way that is discouraged. [Elab.compile] resets them. *)
let warnings : (pos * string) list ref = ref []

let warn pos fmt = Printf.ksprintf (fun msg -> warnings := (pos, msg) :: !warnings) fmt

type sty =
  | TyInt
  | TyStr
  | TyBool
  | TyUnit
  | TyList of sty
  | TyPair of sty * sty
  | TyRec of (string * sty) list (* (id: int, title: str): parts with names; nests like a tuple *)
  | TyEnum of string (* a declared enum: [enum action = Toggle | Delete.] *)
  | TyOpt of sty (* option<T>: none or some(x) *)
  | TyResult of sty * sty (* result<T, E>: ok(x) or err(e) *)
  | TyHtml (* text that is HTML: built from literals, text(s) (escaped), raw(s) and ++ *)
  | TyVar of string (* type parameter inside a generic [fn f<T>(...)]: instantiated at call sites *)

let rec show_sty = function
  | TyInt -> "int"
  | TyStr -> "str"
  | TyBool -> "bool"
  | TyUnit -> "unit"
  | TyList t -> "list<" ^ show_sty t ^ ">"
  | TyPair (a, b) -> "(" ^ show_sty a ^ ", " ^ show_sty b ^ ")"
  | TyRec fs -> "(" ^ String.concat ", " (List.map (fun (f, t) -> f ^ ": " ^ show_sty t) fs) ^ ")"
  | TyEnum n -> n
  | TyOpt t -> "option<" ^ show_sty t ^ ">"
  | TyResult (a, b) -> "result<" ^ show_sty a ^ ", " ^ show_sty b ^ ">"
  | TyHtml -> "html"
  | TyVar v -> v

type expr = { e : expr_desc; pos : pos }

and expr_desc =
  | EInt of Z.t
  | EStr of string
  | EBool of bool
  | EUnit
  | EVar of string
  | EWild (* only meaningful as an atom argument *)
  | ENamed of string * expr
      (* [automation(id: a, ..)]: an atom's argument for the column [id]; gone after
         Elab.resolve_named, which puts each in its column's place *)
  | ERest (* [..]: an atom's remaining columns, each [_] (Elab.resolve_named) *)
  | ECall of string * expr list
  | EBin of string * expr * expr
  | EUn of string * expr
  | ETuple of expr list (* two or more; nests to the right *)
  | EProj of expr * int
  | EList of expr list
  | ENil of sty
  | EIf of expr * expr * expr
  | ELet of string * expr * expr
  | EFold of expr * expr * string * string * expr
  | EFoldl of expr * expr * string * string * expr (* left-to-right fold *)
  | ERecord of (string * expr) list (* (id: 1, title: "x") *)
  | EWith of expr * (string * expr) list (* r with (title: "y"): r, some fields changed *)
  | EField of expr * string (* r.title *)
  | ENone of sty (* none<T> *)
  | ENoneInfer (* none, element type inferred from context *)
  | EMatch of expr * expr * string * expr (* match e with none => a | some(x) => b *)
  | EMatchCases of expr * (string * string list * expr * pos) list
      (* match e with Toggle => a | Rect(w, h) => b | ok(x) => c | _ => d: by cases, every
         case once (Elab.match_plan) *)
  | EOk of sty * expr (* ok<E>(x): a result<T, E> *)
  | EErr of sty * expr (* err<T>(e): a result<T, E> *)
  | EOkInfer of expr (* ok(x), error type inferred from context *)
  | EErrInfer of expr (* err(e), ok type inferred from context *)

let map_expr_children ?(rn = Fun.id) r (e : expr) : expr =
  let d =
    match e.e with
    | EVar x -> EVar (rn x)
    | EInt _ | EStr _ | EBool _ | EUnit | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> e.e
    | ENamed (c, a) -> ENamed (c, r a)
    | ECall (f, args) -> ECall (f, List.map r args)
    | EBin (o, a, b) -> EBin (o, r a, r b)
    | EUn (o, a) -> EUn (o, r a)
    | ETuple es -> ETuple (List.map r es)
    | EProj (a, i) -> EProj (r a, i)
    | EList es -> EList (List.map r es)
    | EIf (c, a, b) -> EIf (r c, r a, r b)
    | ELet (x, a, b) -> ELet (rn x, r a, r b)
    | EFold (l, i, x, acc, b) -> EFold (r l, r i, rn x, rn acc, r b)
    | EFoldl (l, i, x, acc, b) -> EFoldl (r l, r i, rn x, rn acc, r b)
    | ERecord fs -> ERecord (List.map (fun (f, a) -> (f, r a)) fs)
    | EWith (a, fs) -> EWith (r a, List.map (fun (f, b) -> (f, r b)) fs)
    | EField (a, f) -> EField (r a, f)
    | EMatch (a, b, x, c) -> EMatch (r a, r b, rn x, r c)
    | EMatchCases (a, cs) -> EMatchCases (r a, List.map (fun (c, xs, b, p) -> (c, List.map rn xs, r b, p)) cs)
    | EOk (t, a) -> EOk (t, r a)
    | EErr (t, a) -> EErr (t, r a)
    | EOkInfer a -> EOkInfer (r a)
    | EErrInfer a -> EErrInfer (r a)
  in
  { e with e = d }

type literal =
  | LNot of string * expr list * pos
  | LBind of string * expr * pos
  | LSome of string list * expr * pos (* some(x) = e or some((a, b)) = e *)
  | LOk of string list * expr * pos (* ok(x) = e or ok((a, b)) = e *)
  | LErr of string list * expr * pos (* err(e) = expr *)
  | LIn of string list * expr * pos
      (* [x in e], [(k, x) in e]: one solution per element of the list e (a tuple's parts named) *)
  | LExpr of expr (* an atom if it calls a relation, otherwise a guard *)

type head = { hname : string; hargs : expr list; hagg : expr option; hpos : pos }

type role = RInput | RState | RView | ROutput

(* a path segment of a route: written out, or a value of a type ({id: TodoId}) *)
type route_seg = RLit of string | RParam of string * sty

(* A page template's tree (Parser.parse_template). It becomes rules once the
   program's parts are known (Parser.template_rules, from Elab.expand_pages). *)
type tattr = TStr of string | TExpr of expr | TFlag

type titem =
  | TElem of telem
  | TText of string
  | TTextExpr of expr
  | TFor of literal list * titem list (* {for literals} ... {/for}: once per solution *)
  | TWith of literal list * titem list (* {with literals} ... {/with}: at most once *)
  | TIf of expr * titem list * titem list (* {if cond} ... [{else} ...] {/if}: at most once *)

and telem = {
  tag : string;
  tkind : string option;
  tkey : expr option;
  tattrs : (string * tattr) list;
  kids : titem list;
  tpos : pos;
  tsrc : string; (* the opening tag, for messages *)
}

type decl =
  | DPage of titem list * pos (* [page { ... }] *)
  | DPart of string * (string * sty) list * titem list * pos (* [part name(x: T, ...) { ... }] *)
  | DRel of role * string * (string * sty) list * pos
  | DRule of bool * head * literal list (* [true] for [next] rules *)
  | DInit of string * expr list * pos
  | DFn of string * string list * (string * sty) list * expr * pos
      (* name, type parameters (<T, ...>), parameters, body, pos *)
  | DTest of test_decl (* [test "name" { ... }]: stripped from production builds, run by [ol test] *)
  | DEnum of string * string list * pos (* [enum action = Toggle | Delete.] *)
  | DType of string * sty * pos (* [type point = (x: int, y: int).]: a name for a type, in this file *)
  | DUnion of string * (string * (string * sty) list) list * pos
      (* [enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.]: cases with values *)
  | DNominal of string * sty * expr option * pos
      (* [newtype UserId = int.], [refine Title = str where len(value) > 0.] *)
  | DRoute of string * route_seg list * (string * sty) list * string * pos
      (* [route POST "/toggle/{id: TodoId}" form(note: str) => toggle.]: method, path, form
         fields, the view of the requests it decodes (Elab.expand_routes) *)
  | DUpdate of string * head * literal list
      (* [update R(...) :- ...], [upsert ...], [delete ...], [add ...]: next rules for a state
         relation with a key, which [keep R.] carries over (Elab.desugar_updates) *)
  | DKeep of string * pos (* [keep R.] *)
  | DRebuild of string * pos (* [rebuild R.]: untouched facts are dropped *)
  | DTransient of string * pos (* [transient R.]: in-memory-only state, never written to SQLite/disk *)
  | DPrefer of string * string * pos (* [prefer delete R.] / [prefer update R.] *)
  | DOwn of string * string list * string * string list * string * pos
      (* [own agent(id) by tab(id).]: the owned relation and its columns, the owner and its
         columns, the declaration's text; an owned fact lives only while its owner does
         (Elab.desugar_updates) *)
  | DFirst of string option * decl list * pos
      (* [first [R] { rule1. rule2. ... }]: ordered priority rules; earlier branches shadow
         later ones on R's declared key (Elab.expand_first) *)
  | DClear of string * expr * string * pos
      (* [clear R on fact(...).]: delete all facts of R whenever the trigger fact holds
         (Elab.desugar_updates) *)
  | DTtl of string * Z.t * string * string option * pos
      (* [ttl R 60000 by at [on clock].]: expire facts of R when clock - col > ms
         (Elab.desugar_updates) *)
  | DStored of string * string * pos
      (* [input old_todo(...) from stored todo]: the input that holds, when the database is
         migrated, the facts of the stored table [todo] in their old shape *)
  | DKey of string * string list * pos
  | DLimit of string * int * pos (* [limit todo 1000.]: the state holds at most 1000 todo facts *)
  | DAnswers of string * string * (string * string) list * pos
  | DAnswersElse of string * string * (string * string) list * head * pos
      (* [answers request(rid) by response(rid) || redirect(rid) else response(rid, 404, ...).]:
         the default answer; [Elab.answers_else] turns it into ordinary declarations *)
  | DChecked of decl * pos (* [checked key/answers ...] or an input condition: may stay a run-time check *)
  | DProp of prop_decl
  | DMsg of bool * bool * string * (string * sty) list * pos
      (* incoming?, peer is a client?, name, fields: [from client m(...)] is
         (true, true, ...), [to server m(...)] is (false, false, ...) *)
  | DServeClient of string * pos (* [serve client "file.ol".] *)
  | DShare of string * (string * string) option * pos
      (* [share cell.]: replicate a state relation to clients; [share player to viewer by lobby.]:
         only the facts whose [lobby] some [viewer(conn, lobby)] fact lets the connection see *)
  | DShared of string * (string * sty) list * pos (* [shared cell(...)]: a client's copy *)
  | DPartition of (string * pos) list * string * pos
      (* [partition lobby, stage by l.]: these state relations are partitioned by their column [l] *)
  | DUse of string * pos (* [use "file.ol".]: the declarations of another file *)
  | DUseAs of string * string * (string * expr * pos) list * pos
      (* [use "std/ratelimit.ol" as login with attempt = tries, limit = 5.]: an instance of a
         module, its names qualified ([login.allowed]), its parameters given (Elab.instantiate) *)
  | DParam of string * (string * sty) list * pos
      (* in a module, [param attempt(rid: int, key: str).]: a relation its user gives; after
         instantiation, a check that the given relation has these column types *)
  | DParamConst of string * sty * expr option * pos (* in a module, [param limit: int = 5.] *)
  | DExport of string list * pos (* in a module, [export allowed, refused.]: what its users may name *)
  | DExtern of string * string * pos (* [extern media = "node media.js".]: a port's handler process *)
  | DWidget of string * pos (* [widget "pad.js".]: a client's custom elements, in JavaScript *)
  | DEventually of live_decl
  | DPort of string * bool * string * pos
      (* [input r(...) from media] (true) / [output r(...) to media] (false): relation, incoming?, port *)
  | DNet of net_decl (* [to net ask(...) post "URL" ... .]: an outbound request and its contract *)

(* [to net ask(prompt: str, model = "gpt-5") post "https://..." header "Authorization" = "Bearer " ++ secret KEY
    prompt from chat.text, "Summarize: " when chat.] *)
and net_decl = {
  nname : string;
  nfields : (string * net_field * pos) list;
  nmethod : string; (* GET, POST, PUT, PATCH or DELETE *)
  nurl : string;
  nheaders : (string * net_part list) list;
  nfrom : (string * (net_src * pos) list * pos) list; (* a field, and what it may depend on *)
  nwhen : (net_src * pos) list option; (* what may decide whether a request is sent *)
  nbody : string option;
      (* [body "{...{{field}}...}"]: the request's body, a template; each {{name}} is a
         field or fixed field, JSON-encoded. Without it, POST bodies are the fields as
         a JSON object *)
  nblob : string option;
      (* [body blob FIELD]: the body is the file (blobs port) whose id the str field
         holds; the other fields go in the query string. Only on hosts with a blobs port *)
  nreply : (jfield list * pos) option;
      (* [reply json(text: str, n: int from usage.total, tags: list<str> from labels[])]:
         a 2xx reply's JSON body has these fields, which come in as NAME_data
         (theories/Json.v) *)
  nstream : string option;
      (* [reply stream sse] / [reply stream lines]: the reply's body comes in piece by
         piece, each server-sent event ("sse") or line ("lines") as a NAME_chunk fact
         on a tick of its own; with [json(...)], a piece that is a JSON object with
         those fields also comes in as NAME_event (not NAME_data). NAME_reply ends
         the stream, and the output NAME_stop closes it *)
  nstop : (net_src * pos) list option;
      (* [stop when SOURCES]: what may decide whether a stream is closed, besides
         what the request itself may depend on *)
  npos : pos;
}

(* a field of a reply's JSON body: read at a path (a plain field [f] at [f]);
   a list field reads an array there, each element by [jparts], paths into the
   element ([[ [] ]]: the element itself), one per part of the element type *)
and jfield = { jname : string; jty : sty; jpath : jstep list; jparts : jstep list list option }

(* one step of a path into a JSON body: an object's key, or an array's index *)
and jstep = JSKey of string | JSIdx of int | JSParse (* (json): the string found holds JSON; parse it *)

(* a field the program fills in, or one the contract fixes *)
and net_field = NFree of sty | NFixed of expr

(* a header's value: text, and secrets the platform fills in (the program never sees them) *)
and net_part = NLit of string | NSecret of string

(* a source: whether there are facts of an input relation, one of its columns, or a string
   constant. [form.value[key = "q"]] names one element of the relation: its facts whose
   key column holds that constant. *)
and net_src = SRow of string * net_elem option | SCol of string * string * net_elem option | SLit of string

and net_elem = string * expr (* the key column, and the element's constant *)

(* [eventually R(x, ...), conds => G1(...) || G2(...) by deadline [on clock].] *)
and live_decl = {
  lrel : string;
  largs : expr list;
  lconds : expr list;
  lgoals : (string * expr list * pos) list;
  ldeadline : expr;
  ltrig : string;
  lpos : pos;
  ltext : string;
}

(* [always R(x, ...) => rhs.] *)
and prop_decl = {
  pnext : bool; (* [always next R(...) => ...]: about the next state and the tick before *)
  prel : string;
  pargs : expr list;
  prhs : expr;
  ppos : pos;
  ptext : string; (* the declaration as written *)
}

and test_assert = {
  ta_neg : bool;
  ta_kind : [ `State | `Output ];
  ta_rel : string;
  ta_args : expr list;
  ta_pos : pos;
}

and test_step =
  | THttp of {
      tmeth : string;
      tpath : string;
      tform : (string * string) list;
      theaders : (string * string) list;
      tbody : string option;
      tstatus : int option;
      tcontains : string list;
      tnot_contains : string list;
      tlocation : string option;
      tctype : string option;
      tpos : pos;
    }
  | TTick of {
      tinputs : (string * expr list * pos) list;
      texpect : test_assert list;
      tpos : pos;
    }
  | TAssert of test_assert
  | TReject of {
      tsnippet : string;
      texpect_err : string option;
      tpos : pos;
    }

and test_decl = {
  test_name : string;
  test_steps : test_step list;
  test_pos : pos;
}

(* Source text of declarations, by start position (for messages). *)
let spans : (int * int, string) Hashtbl.t = Hashtbl.create 64

let span_of (p : pos) = Hashtbl.find_opt spans (p.line, p.col)

(* Where each rule's closing "." is, and whether it already has a ":-" body,
   by the rule's head position (for fixes that add a literal to a rule's body). *)
let rule_ends : (int * int, pos * bool) Hashtbl.t = Hashtbl.create 64

(* a path into a JSON body, as written: key.key[0] *)
let show_jpath (p : jstep list) =
  String.concat ""
    (List.mapi
       (fun i st ->
         match st with
         | JSKey k when i = 0 -> k
         | JSKey k -> "." ^ k
         | JSIdx n -> "[" ^ string_of_int n ^ "]"
         | JSParse -> "(json)")
       p)
