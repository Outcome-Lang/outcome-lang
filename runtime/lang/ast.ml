(* Surface syntax of .ol programs. *)

type pos = { line : int; col : int }

let show_pos p = Printf.sprintf "%d:%d" p.line p.col

exception Error of pos * string

let error pos fmt = Printf.ksprintf (fun msg -> raise (Error (pos, msg))) fmt

type sty =
  | TyInt
  | TyStr
  | TyBool
  | TyUnit
  | TyList of sty
  | TyPair of sty * sty

let rec show_sty = function
  | TyInt -> "int"
  | TyStr -> "str"
  | TyBool -> "bool"
  | TyUnit -> "unit"
  | TyList t -> "list<" ^ show_sty t ^ ">"
  | TyPair (a, b) -> "(" ^ show_sty a ^ ", " ^ show_sty b ^ ")"

type expr = { e : expr_desc; pos : pos }

and expr_desc =
  | EInt of int
  | EStr of string
  | EBool of bool
  | EUnit
  | EVar of string
  | EWild (* only meaningful as an atom argument *)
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

type literal =
  | LNot of string * expr list * pos
  | LBind of string * expr * pos
  | LExpr of expr (* an atom if it calls a relation, otherwise a guard *)

type head = { hname : string; hargs : expr list; hagg : expr option; hpos : pos }

type role = RInput | RState | RView | ROutput

type decl =
  | DRel of role * string * (string * sty) list * pos
  | DRule of bool * head * literal list (* [true] for [next] rules *)
  | DInit of string * expr list * pos
  | DFn of string * (string * sty) list * expr * pos
  | DKey of string * string list * pos
  | DAnswers of string * string * (string * string) list * pos
  | DChecked of decl * pos (* [checked key ...] / [checked answers ...]: may stay a run-time check *)
  | DProp of prop_decl
  | DMsg of bool * bool * string * (string * sty) list * pos
      (* incoming?, peer is a client?, name, fields: [from client m(...)] is
         (true, true, ...), [to server m(...)] is (false, false, ...) *)
  | DServeClient of string * pos (* [serve client "file.ol".] *)
  | DShare of string * (string * string) option * pos
      (* [share cell.]: replicate a state relation to clients; [share player to viewer by lobby.]:
         only the facts whose [lobby] some [viewer(conn, lobby)] fact lets the connection see *)
  | DShared of string * (string * sty) list * pos (* [shared cell(...)]: a client's copy *)

(* [always R(x, ...) => rhs.] *)
and prop_decl = {
  pnext : bool; (* [always next R(...) => ...]: about the next state and the tick before *)
  prel : string;
  pargs : expr list;
  prhs : expr;
  ppos : pos;
  ptext : string; (* the declaration as written *)
}

(* Source text of declarations, by start position (for messages). *)
let spans : (int * int, string) Hashtbl.t = Hashtbl.create 64

let span_of (p : pos) = Hashtbl.find_opt spans (p.line, p.col)
