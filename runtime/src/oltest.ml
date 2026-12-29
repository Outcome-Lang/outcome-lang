(* Built-in declarative test runner (`ol test [PATH...]`).
   Executes `test "name" { ... }` blocks declared in .ol or .test.ol files
   against the verified incremental evaluator (`Oc_core.ist_tick`).
   Test blocks are stripped during production compilation (`ol check`/`ol run`). *)

open Ast
module C = Oc_core

type test_result = {
  file : string;
  name : string;
  ok : bool;
  message : string;
}

let has_sub s sub =
  let n = String.length sub and m = String.length s in
  if n = 0 then true
  else
    let rec go i = i + n <= m && (String.sub s i n = sub || go (i + 1)) in
    go 0

(* Evaluate a constant test expression into an Oc_core.value (or None for `_` wildcard). *)
let rec eval_pat (p : Elab.program) (e : expr) : C.value option =
  match e.e with
  | EWild -> None
  | EInt z -> Some (C.VInt z)
  | EStr s -> Some (C.VStr s)
  | EBool b -> Some (C.VBool b)
  | EUnit -> Some C.VUnit
  | EUn ("-", { e = EInt z; _ }) -> Some (C.VInt (Z.neg z))
  | ENil _ -> Some C.VNil
  | ENone _ | ENoneInfer -> Some (C.VInl C.VUnit)
  | EOk (_, a) | EOkInfer a -> Option.map (fun v -> C.VInl v) (eval_pat p a)
  | EErr (_, a) | EErrInfer a -> Option.map (fun v -> C.VInr v) (eval_pat p a)
  | ECall ("some", [ a ]) -> Option.map (fun v -> C.VInr v) (eval_pat p a)
  | ECall ("Text", [ a ]) | ECall ("raw", [ a ]) -> eval_pat p a
  | ECall (f, [ a ]) when List.mem_assoc f p.Elab.nominal_tys -> eval_pat p a
  | EVar x when List.exists (fun (_, cs) -> List.mem x cs) p.Elab.enums -> Some (C.VStr x)
  | EList es ->
      let vs = List.map (fun x -> match eval_pat p x with Some v -> v | None -> error x.pos "wildcard _ not allowed inside a list literal in test") es in
      Some (List.fold_right (fun v acc -> C.VCons (v, acc)) vs C.VNil)
  | ETuple es ->
      let rec nest = function
        | [] -> C.VUnit
        | [ x ] -> (match eval_pat p x with Some v -> v | None -> error x.pos "wildcard _ not allowed inside a tuple in test")
        | x :: xs ->
            let v = match eval_pat p x with Some v -> v | None -> error x.pos "wildcard _ not allowed inside a tuple in test" in
            C.VPair (v, nest xs)
      in
      Some (nest es)
  | _ -> error e.pos "test arguments must be constants (int, str, bool, list, tuple, enum, none, some) or _"

let fact_matches (rel : string) (pats : C.value option list) ((r, vs) : C.fact) : bool =
  r = rel
  && List.length vs = List.length pats
  && List.for_all2 (fun pat v -> match pat with None -> true | Some w -> C.value_cmp w v = C.Eq) pats vs

let check_assert (p : Elab.program) (state : C.db) (out : C.db) (a : test_assert) : (unit, string) result =
  let pats = List.map (eval_pat p) a.ta_args in
  let pool = match a.ta_kind with `State -> state | `Output -> out in
  let kind_str = match a.ta_kind with `State -> "state" | `Output -> "output" in
  let matched = List.exists (fact_matches a.ta_rel pats) pool in
  if a.ta_neg then
    if not matched then Stdlib.Ok ()
    else
      let sample = List.filter (fact_matches a.ta_rel pats) pool |> List.map Zint.show_fact |> String.concat ", " in
      Stdlib.Error (Printf.sprintf "line %d: expected NO %s fact matching %s, but found: %s" a.ta_pos.line kind_str a.ta_rel sample)
  else if matched then Stdlib.Ok ()
  else
    let existing =
      List.filter (fun (r, _) -> r = a.ta_rel) pool |> List.map Zint.show_fact |> String.concat ", "
    in
    Stdlib.Error
      (Printf.sprintf "line %d: expected %s fact matching %s, none found (existing %s facts: %s)" a.ta_pos.line kind_str
         a.ta_rel a.ta_rel (if existing = "" then "none" else existing))

let encode_form (ps : (string * string) list) : string =
  let hex c = Printf.sprintf "%%%02X" (Char.code c) in
  let esc s =
    let b = Buffer.create (String.length s) in
    String.iter
      (fun c ->
        if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '-' || c = '_' || c = '.'
        then Buffer.add_char b c
        else if c = ' ' then Buffer.add_char b '+'
        else Buffer.add_string b (hex c))
      s;
    Buffer.contents b
  in
  String.concat "&" (List.map (fun (k, v) -> esc k ^ "=" ^ esc v) ps)

let run_test (file : string) (p : Elab.program) (td : test_decl) : test_result =
  let fuel = Server.fuel () in
  let st = ref (C.ist_new fuel p.Elab.prog p.Elab.init) in
  let last_out = ref [] in
  let rid = ref 0 in
  let schema = Server.schema p in
  let run_step = function
    | TReject { tsnippet; texpect_err; tpos } -> (
        match Elab.compile ~file:("<test:" ^ td.test_name ^ ">") tsnippet with
        | _ -> Stdlib.Error (Printf.sprintf "line %d: expected snippet to be rejected, but it compiled cleanly" tpos.line)
        | exception Ast.Error (_, msg) -> (
            let msg = Ast.readable msg in
            match texpect_err with
            | None -> Stdlib.Ok ()
            | Some sub when has_sub msg sub -> Stdlib.Ok ()
            | Some sub ->
                Stdlib.Error (Printf.sprintf "line %d: expected error containing %S, but got:\n    %s" tpos.line sub msg)))
    | TAssert a -> check_assert p (C.ist_db !st) !last_out a
    | TTick { tinputs; texpect; tpos } -> (
        let facts =
          List.map
            (fun (rel, args, fp) ->
              let vs =
                List.map
                  (fun a ->
                    match eval_pat p a with
                    | Some v -> v
                    | None -> error fp "tick inputs cannot contain wildcards (_)")
                  args
              in
              (rel, vs))
            tinputs
        in
        match C.ist_tick !st facts with
        | None -> Stdlib.Error (Printf.sprintf "line %d: tick did not reach a fixpoint" tpos.line)
        | Some (((st', _), _), out) ->
            let errs = Server.violations p ~before:(C.ist_db !st) facts (C.ist_db st') out in
            if errs <> [] then
              Stdlib.Error (Printf.sprintf "line %d: tick violated runtime invariant: %s" tpos.line (String.concat "; " errs))
            else begin
              st := st';
              last_out := out;
              List.fold_left
                (fun acc a -> match acc with Stdlib.Error _ as e -> e | Stdlib.Ok () -> check_assert p (C.ist_db !st) !last_out a)
                (Stdlib.Ok ()) texpect
            end)
    | THttp { tmeth; tpath; tform; theaders; tbody; tstatus; tcontains; tnot_contains; tlocation; tctype; tpos } -> (
        incr rid;
        let r = !rid in
        let body_str, headers =
          match (tbody, tform) with
          | Some b, _ -> (b, theaders)
          | None, (_ :: _ as fs) ->
              let enc = encode_form fs in
              let hs =
                if List.exists (fun (k, _) -> String.lowercase_ascii k = "content-type") theaders then theaders
                else ("content-type", "application/x-www-form-urlencoded") :: theaders
              in
              (enc, hs)
          | None, [] -> ("", theaders)
        in
        let hs_lower = List.map (fun (k, v) -> (String.lowercase_ascii k, v)) headers in
        let ctype = Option.value ~default:"" (List.assoc_opt "content-type" hs_lower) in
        let ev = C.EvHttp (Z.of_int r, Z.zero, tmeth, tpath, ctype, body_str, hs_lower, "") in
        let inputs = C.inputs_of p.Elab.prog.C.decls schema ev in
        match C.ist_tick !st inputs with
        | None -> Stdlib.Error (Printf.sprintf "line %d: HTTP %s %s did not reach a fixpoint" tpos.line tmeth tpath)
        | Some (((st', _), _), out) ->
            let errs = Server.violations p ~before:(C.ist_db !st) inputs (C.ist_db st') out in
            if errs <> [] then
              Stdlib.Error (Printf.sprintf "line %d: HTTP %s %s violated invariant: %s" tpos.line tmeth tpath (String.concat "; " errs))
            else begin
              st := st';
              last_out := out;
              let mine = Server.mine r out in
              let got_status, got_ctype, got_body, got_loc =
                match List.find_opt (fun (rel, _) -> rel = "response") mine with
                | Some (_, [ _; C.VInt st_code; C.VStr ct; C.VStr b ]) -> (Some (Z.to_int st_code), Some ct, b, None)
                | _ -> (
                    match List.find_opt (fun (rel, _) -> rel = "redirect") mine with
                    | Some (_, [ _; C.VStr loc ]) -> (Some 303, None, "", Some loc)
                    | _ -> (None, None, "", None))
              in
              let checks =
                (match tstatus with
                 | None -> []
                 | Some want ->
                     if got_status = Some want then []
                     else
                       [ Printf.sprintf "expected status %d, got %s" want
                           (match got_status with Some s -> string_of_int s | None -> "no response") ])
                @ (match tlocation with
                   | None -> []
                   | Some want ->
                       if got_loc = Some want then []
                       else
                         [ Printf.sprintf "expected redirect location %S, got %s" want
                             (match got_loc with Some l -> Printf.sprintf "%S" l | None -> "none") ])
                @ (match tctype with
                   | None -> []
                   | Some want ->
                       if got_ctype = Some want then []
                       else
                         [ Printf.sprintf "expected content-type %S, got %s" want
                             (match got_ctype with Some c -> Printf.sprintf "%S" c | None -> "none") ])
                @ List.filter_map
                    (fun sub ->
                      if has_sub got_body sub then None
                      else Some (Printf.sprintf "expected body to contain %S (body: %S)" sub
                                   (if String.length got_body > 160 then String.sub got_body 0 160 ^ "..." else got_body)))
                    tcontains
                @ List.filter_map
                    (fun sub ->
                      if not (has_sub got_body sub) then None
                      else Some (Printf.sprintf "expected body NOT to contain %S" sub))
                    tnot_contains
              in
              match checks with
              | [] -> Stdlib.Ok ()
              | es -> Stdlib.Error (Printf.sprintf "line %d: HTTP %s %s: %s" tpos.line tmeth tpath (String.concat "; " es))
            end)
  in
  try
    match List.fold_left (fun acc step -> match acc with Stdlib.Error _ as e -> e | Stdlib.Ok () -> run_step step) (Stdlib.Ok ()) td.test_steps with
    | Stdlib.Ok () -> { file; name = td.test_name; ok = true; message = "" }
    | Stdlib.Error message -> { file; name = td.test_name; ok = false; message }
  with Ast.Error (pos, msg) ->
    { file; name = td.test_name; ok = false; message = Printf.sprintf "%s: %s" (Ast.where file pos) (Ast.readable msg) }

let read_file f =
  let ic = open_in_bin f in
  let s = really_input_string ic (in_channel_length ic) in
  close_in ic;
  s

let run_file (file : string) : test_result list =
  let src = read_file file in
  let decls = Parser.parse_program src in
  let tests = List.filter_map (function DTest td -> Some td | _ -> None) decls in
  if tests = [] then []
  else
    (* Only compile the enclosing program if at least one test uses http/tick/assert *)
    let needs_prog =
      List.exists
        (fun td -> List.exists (function TReject _ -> false | _ -> true) td.test_steps)
        tests
    in
    if not needs_prog then
      let dummy = Elab.compile ~file:"" "input _dummy(rid: int)\n" in
      List.map (run_test file dummy) tests
    else
      let p = Elab.compile ~file src in
      List.map (run_test file p) tests
