(* Project source policies. The policy is an ordinary, pure OL program; this
   module supplies facts about authored syntax, before templates and modules
   lose their source structure. This is a source check, not a runtime theorem. *)
open Ast
module C = Oc_core

let inputs = [
  "source_file", [TyStr];
  "source_string", [TyStr; TyInt; TyInt; TyStr; TyStr];
  "source_element", [TyStr; TyInt; TyInt; TyStr];
  "source_attribute", [TyStr; TyInt; TyInt; TyStr; TyStr; TyStr];
  "source_declaration", [TyStr; TyInt; TyInt; TyStr; TyStr];
  "source_import", [TyStr; TyInt; TyInt; TyStr];
]
let output = "violation", [TyStr; TyInt; TyInt; TyStr]
let origin = { line = 1; col = 1 }

let slash s = String.map (fun c -> if c = '\\' then '/' else c) s
let canonical path =
  try Unix.realpath path with Unix.Unix_error _ ->
    (* An editor can compile a named buffer before writing its file. *)
    Filename.concat (Unix.realpath (Filename.dirname path)) (Filename.basename path)

let discover file =
  let rec up dir =
    let policy = Filename.concat dir "codestyles.ol" in
    if Sys.file_exists policy then Some (canonical policy)
    else if Sys.file_exists (Filename.concat dir ".git") || Filename.dirname dir = dir then None
    else up (Filename.dirname dir)
  in
  if file = "" || not (Sys.file_exists (Filename.dirname file)) then None
  else up (Filename.dirname (canonical file))

let read file = In_channel.with_open_bin file In_channel.input_all

(* String contexts distinguish content from syntax such as module paths. All
   expressions are visited, including unused functions and branches. *)
let inspect ~emit ~path decls =
  let at relation p values =
    emit relation (C.VStr path :: C.VInt (Z.of_int p.line) :: C.VInt (Z.of_int p.col) :: values)
  in
  let string p context value = at "source_string" p [C.VStr context; C.VStr value] in
  let rec expr (e : expr) =
    let each = List.iter expr in
    match e.e with
    | EStr value -> string e.pos "expression" value
    | ENamed (_, e) | EUn (_, e) | EProj (e, _) | EField (e, _)
    | EOk (_, e) | EErr (_, e) | EOkInfer e | EErrInfer e -> expr e
    | ECall (_, es) | ETuple es | EList es -> each es
    | EBin (_, a, b) | ELet (_, a, b) -> each [a; b]
    | EIf (a, b, c) | EFold (a, b, _, _, c) | EFoldl (a, b, _, _, c) | EMatch (a, b, _, c) -> each [a; b; c]
    | ERecord fields -> each (List.map snd fields)
    | EWith (e, fields) -> expr e; each (List.map snd fields)
    | EMatchCases (e, cases) -> expr e; List.iter (fun (_, _, e, _) -> expr e) cases
    | EInt _ | EBool _ | EUnit | EVar _ | EWild | ERest | ENil _ | ENone _ | ENoneInfer -> ()
  in
  let literal = function
    | LNot (_, es, _) -> List.iter expr es
    | LBind (_, e, _) | LSome (_, e, _) | LOk (_, e, _) | LErr (_, e, _) | LIn (_, e, _) | LExpr e -> expr e
  in
  let head h = List.iter expr h.hargs; Option.iter expr h.hagg in
  let rec template p = List.iter (function
    | TText value -> if String.trim value <> "" then string p "text" value
    | TTextExpr e -> expr e
    | TFor (body, kids) | TWith (body, kids) -> List.iter literal body; template p kids
    | TIf (e, kids, else_kids) -> expr e; template p kids; template p else_kids
    | TElem el ->
        at "source_element" el.tpos [C.VStr el.tag];
        Option.iter expr el.tkey;
        List.iter (fun (name, value) ->
          let kind, text = match value with
            | TStr text -> string el.tpos ("attribute:" ^ name) text; "literal", text
            | TExpr e -> expr e; "expression", ""
            | TFlag -> "flag", ""
          in
          at "source_attribute" el.tpos [C.VStr name; C.VStr kind; C.VStr text]) el.tattrs;
        template el.tpos el.kids)
  in
  let named p kind name = at "source_declaration" p [C.VStr kind; C.VStr name] in
  let net_source p = function
    | SLit s -> string p "network" s
    | SRow (_, Some (_, e)) | SCol (_, _, Some (_, e)) -> expr e
    | SRow (_, None) | SCol (_, _, None) -> ()
  in
  let rec decl = function
    | DFn (n, _, _, e, p) -> named p "fn" n; expr e
    | DPart (n, _, items, p) -> named p "part" n; template p items
    | DPage (items, p) -> template p items
    | DRel (role, n, _, p) ->
        named p (match role with RInput -> "input" | RState -> "state" | RView -> "view" | ROutput -> "output") n
    | DRule (_, h, body) | DUpdate (_, h, body) -> head h; List.iter literal body
    | DInit (_, es, _) -> List.iter expr es
    | DType (n, _, p) | DNominal (n, _, None, p) -> named p "type" n
    | DNominal (n, _, Some e, p) -> named p "type" n; expr e
    | DEnum (n, _, p) | DUnion (n, _, p) -> named p "enum" n
    | DRoute (_, segs, _, n, p) ->
        named p "route" n;
        List.iter (function RLit s -> string p "route" s | RParam _ -> ()) segs
    | DAnswersElse (_, _, _, h, _) -> head h
    | DChecked (d, _) -> decl d
    | DProp d -> List.iter expr d.pargs; expr d.prhs
    | DEventually d ->
        List.iter expr (d.largs @ d.lconds); expr d.ldeadline;
        List.iter (fun (_, es, _) -> List.iter expr es) d.lgoals
    | DUse (s, p) | DServeClient (s, p) ->
        string p "import" s; at "source_import" p [C.VStr s]
    | DUseAs (s, _, args, p) ->
        string p "import" s; at "source_import" p [C.VStr s];
        List.iter (fun (_, e, _) -> expr e) args
    | DParamConst (_, _, e, _) -> Option.iter expr e
    | DExtern (_, s, p) | DWidget (s, p) -> string p "host" s
    | DNet n ->
        string n.npos "network" n.nurl;
        Option.iter (string n.npos "network") n.nbody;
        List.iter (fun (_, field, _) -> match field with NFixed e -> expr e | NFree _ -> ()) n.nfields;
        List.iter (fun (name, parts) ->
          string n.npos "network" name;
          List.iter (function NLit s -> string n.npos "network" s | NSecret _ -> ()) parts) n.nheaders;
        List.iter (fun (_, sources, _) -> List.iter (fun (s, p) -> net_source p s) sources) n.nfrom;
        Option.iter (List.iter (fun (s, p) -> net_source p s)) n.nwhen;
        Option.iter (List.iter (fun (s, p) -> net_source p s)) n.nstop
    | DFirst (_, ds, _) -> List.iter decl ds
    | DClear (_, e, _, _) -> expr e
    | DKeep _ | DRebuild _ | DTransient _ | DPrefer _ | DOwn _ | DTtl _ | DStored _ | DKey _ | DLimit _
    | DAnswers _ | DMsg _ | DShare _ | DShared _ | DPartition _ | DParam _
    | DExport _ | DPort _ | DTest _ -> ()
  in
  List.iter decl decls

type sources = { facts : C.db; paths : (string * string) list; dependencies : string list }

let directory_prefix dir =
  let dir = slash dir in
  if String.ends_with ~suffix:"/" dir then dir else dir ^ "/"

let collect ~std_dir ~module_file ~root ~policy ~file ~src =
  let root = directory_prefix root in
  let relative full =
    let path = slash full in
    if String.starts_with ~prefix:root path then String.sub path (String.length root) (String.length path - String.length root)
    else path
  in
  let facts = ref [] and paths = ref [] and dependencies = ref [] in
  let seen = Hashtbl.create 16 in
  let emit name values = facts := (Lexer.intern name, values) :: !facts in
  let rec visit full content =
    let full = canonical full in
    if not (Hashtbl.mem seen full) && full <> policy then begin
      Hashtbl.add seen full ();
      dependencies := full :: !dependencies;
      let path = relative full in
      paths := (path, full) :: !paths;
      emit "source_file" [C.VStr path];
      Hashtbl.replace Ast.files 0 full;
      let decls = Parser.parse_program content in
      inspect ~emit ~path decls;
      List.iter (function
        | DUse (target, p) | DUseAs (target, _, _, p)
        | DServeClient (target, p) ->
            let standard = String.starts_with ~prefix:"std/" target in
            Hashtbl.replace Ast.files 0 full;
            let dependency = module_file (Filename.dirname full) target p in
            (* Exempt the actual standard library, not a path such as
               std/../app/copy.ol that escapes it. *)
            let in_standard = standard && String.starts_with
              ~prefix:(directory_prefix (canonical std_dir)) (slash (canonical dependency)) in
            if not in_standard then
              visit dependency (read dependency)
        | _ -> ()) decls
    end
  in
  visit file src;
  { facts = C.add_facts !facts []; paths = !paths; dependencies = List.rev !dependencies }

(* The policy the person running ol names (OL_CODESTYLES=FILE), instead of the
   one found above the program. *)
let supplied () = match Sys.getenv_opt "OL_CODESTYLES" with Some f when f <> "" -> Some f | _ -> None

(* [compile_policy] uses the normal compiler, with source-policy discovery
   disabled. No host is started: only the pure evaluator consumes the AST facts.
   A policy compiles outside the sandbox, so a sandboxed compile never runs one
   found beside the program, which may have come with it: only a supplied one. *)
let check ~compile_policy ~std_dir ~module_file ~sandbox ~file ~src =
  let policy =
    match supplied () with
    | Some f when Sys.file_exists f -> Some (canonical f)
    | Some f -> error origin "no source policy %s (OL_CODESTYLES)" f
    | None -> (
        match discover file with
        | Some found when sandbox ->
            Printf.eprintf "note: source policy %s not checked: in a sandbox only the one named by OL_CODESTYLES is\n%!" found;
            None
        | p -> p)
  in
  match policy with
  | None -> []
  | Some policy when canonical file = policy -> []
  | Some policy ->
      let root = Filename.dirname (if supplied () = None then policy else canonical file) in
      let sources = collect ~std_dir ~module_file ~root ~policy ~file ~src in
      Hashtbl.replace Ast.files 0 policy;
      let prog, init = compile_policy policy (read policy) in
      let result = match C.tick 1_000_000 prog init sources.facts with
        | None -> error origin "codestyles policy did not finish within its evaluation budget: %s" policy
        | Some (_, out) -> out
      in
      let diagnostics = List.filter_map (function
        | "violation", [C.VStr path; C.VInt line; C.VInt col; C.VStr message] ->
            (match List.assoc_opt path sources.paths with
             | Some full when Z.fits_int line && Z.fits_int col && Z.sign line > 0 && Z.sign col > 0 ->
                 Some (full, Z.to_int line, Z.to_int col, message)
             | _ -> error origin "codestyles violation must name a source file and positive line/column: %s" path)
        | _ -> None) result |> List.sort_uniq compare
      in
      (match diagnostics with
       | [] -> ()
       | (full, line, col, message) :: rest ->
           Hashtbl.replace Ast.files 0 full;
           let more = List.filteri (fun i _ -> i < 19) rest in
           let extra = String.concat "" (List.map (fun (f, l, c, m) -> Printf.sprintf "\n%s:%d:%d: %s" f l c m) more) in
           let remaining = if List.length rest > 19 then Printf.sprintf "\n... %d more violations" (List.length rest - 19) else "" in
           error { line; col } "codestyles (%s): %s%s%s" policy message extra remaining);
      policy :: sources.dependencies
