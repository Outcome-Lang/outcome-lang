(* A compiled client program, as the browser receives it.

   `ol` compiles a served client program and proves its properties (and that
   it fits the server) once, when it checks or starts the server. The browser
   gets the result: the verified core's program (rules in strata, next rules,
   declarations), its initial facts, and what the page needs to drive it.
   ol.js only runs it, on the verified tick; it has no parser, compiler or
   checker. The browser trusts that the server checked the program, as it
   trusts the ol.js the server sends.

   The encoding is s-expressions with length-prefixed strings ([#5:hello]), so
   any text survives. *)

module C = Oc_core
let version = Version.current

type t = {
  prog : C.prog;
  init : C.db;
  inputs : (string * C.ty list) list; (* the page's input relations, without the tick id *)
  shared : (string * C.ty list) list; (* copies of shared server state *)
  msgs_in : (string * C.ty list) list; (* messages from the server *)
  msgs_out : (string * C.ty list) list; (* messages to the server *)
  report : string list; (* what was proved, as text *)
  (* the [checked] outcomes the compiler could not prove: ol.js checks them
     on every tick, as the server does, and refuses a tick that breaks one *)
  keys : (string * int list) list;
  answers : (string * int * (string * int) list) list;
  input_contracts : C.props; (* checked before evaluation; premises of the proofs *)
  input_keys : (string * int list) list;
}

(* Browser input keys are one host contract, shared by the compiler and the
   runtime. Keeping them outside the artifact also protects older .olc/.plan
   files: OL.load must not need the playground compiler to supply these. *)
let browser_keys =
  [ ("tick", []); ("click", []); ("submitted", []); ("now", []); ("connected", []); ("random", []);
    ("param", [ 1 ]); ("stored", [ 1 ]); ("field", [ 1 ]); ("widget", []); ("edited", []); ("keydown", []); ("file", []) ]

(* Compatibility diagnostics for artifacts made before input contracts. *)
let checked_input_error name =
  match String.index_opt name '#' with
  | Some i when String.length name > i + 8 && String.sub name i 8 = "#checked" ->
      Some ("checked input condition failed: " ^ String.sub name 0 i)
  | _ -> None

(* This predicate is extracted from Platform.input_contracts_ok. Passing it
   establishes all the input premises used by the compiler's proof checker. *)
let input_error contracts keys facts =
  if C.input_contracts_ok contracts keys facts then None
  else match List.find_opt (fun f -> not (C.contract_ok contracts f)) facts with
  | Some (r, _) -> Some ("checked input condition failed: " ^ r)
  | None ->
      let r, _ = List.find (fun (r, ks) -> not (C.key_check facts r ks)) keys in
      Some ("checked input key " ^ r ^ " does not hold: two facts share a key")

(* Check decoded, well-typed facts BEFORE legacy port contracts filter them.
   Otherwise a bad row could disappear and a partial batch could be accepted. *)
let event_facts decls schema ev =
  List.filter (C.input_ok decls)
    (("tick", [C.VInt (C.ev_rid ev)]) ::
     ("time", [C.VInt (C.ev_rid ev); C.VInt (C.ev_time ev)]) :: C.expand_event schema ev)

let event_input_error decls schema contracts keys ev =
  input_error contracts keys (event_facts decls schema ev)

let browser_input_keys (a : t) =
  let schema = { C.msgs = a.msgs_in; exts = []; contract = []; jsons = [] } in
  List.filter
    (fun (name, _) -> List.exists (fun (d : C.reldecl) -> d.C.rname = name && d.C.rrole = C.Input) a.prog.C.decls)
    (browser_keys @ C.platform_keys schema)

(* Names are interned, so the evaluator's name comparisons usually succeed on
   physical equality (as for programs parsed on the server). *)
let names : (string, string) Hashtbl.t = Hashtbl.create 64

let intern s =
  match Hashtbl.find_opt names s with
  | Some s' -> s'
  | None ->
      Hashtbl.add names s s;
      s

(* ---------- s-expressions ---------- *)

type sx = A of string | S of string | L of sx list

let to_string (x : sx) : string =
  let b = Buffer.create 4096 in
  let rec go = function
    | A a -> Buffer.add_string b a
    | S s ->
        Buffer.add_char b '#';
        Buffer.add_string b (string_of_int (String.length s));
        Buffer.add_char b ':';
        Buffer.add_string b s
    | L l ->
        Buffer.add_char b '(';
        List.iteri (fun i y -> if i > 0 then Buffer.add_char b ' '; go y) l;
        Buffer.add_char b ')'
  in
  go x;
  Buffer.contents b

exception Bad of string

let of_string (src : string) : sx =
  let n = String.length src in
  let i = ref 0 in
  let rec skip () = if !i < n && (src.[!i] = ' ' || src.[!i] = '\n') then (incr i; skip ()) in
  let rec item depth =
    if depth > 256 then raise (Bad "nesting too deep");
    skip ();
    if !i >= n then raise (Bad "unexpected end");
    match src.[!i] with
    | '(' ->
        incr i;
        let acc = ref [] in
        skip ();
        while !i < n && src.[!i] <> ')' do
          acc := item (depth + 1) :: !acc;
          skip ()
        done;
        if !i >= n then raise (Bad "unclosed (");
        incr i;
        L (List.rev !acc)
    | '#' ->
        incr i;
        let start = !i in
        while !i < n && src.[!i] <> ':' do incr i done;
        if !i >= n then raise (Bad "missing ':' in string length");
        let len =
          match int_of_string_opt (String.sub src start (!i - start)) with
          | Some l when l >= 0 && l <= n - (!i + 1) -> l
          | _ -> raise (Bad "bad string length")
        in
        incr i;
        let s = String.sub src !i len in
        i := !i + len;
        S s
    | _ ->
        let start = !i in
        (* not String.contains: it raises Not_found inside for every other
           character, and exceptions are slow in JavaScript (ol.js,
           olserve.js), very slow with a debugger attached *)
        let delim = function ' ' | '\n' | '(' | ')' -> true | _ -> false in
        while !i < n && not (delim src.[!i]) do incr i done;
        A (String.sub src start (!i - start))
  in
  let x = item 0 in
  skip ();
  if !i <> n then raise (Bad "trailing text");
  x

(* ---------- the core's types ---------- *)

let bad what = raise (Bad ("not " ^ what))

(* the text may be a damaged or a foreign file: [Bad], not int_of_string's Failure *)
let num what a = match int_of_string_opt a with Some k -> k | None -> bad what

let rec ty_sx = function
  | C.TUnit -> A "u"
  | C.TBool -> A "b"
  | C.TInt -> A "i"
  | C.TStr -> A "s"
  | C.TProd (a, b) -> L [ A "*"; ty_sx a; ty_sx b ]
  | C.TSum (a, b) -> L [ A "+"; ty_sx a; ty_sx b ]
  | C.TList a -> L [ A "list"; ty_sx a ]

let rec sx_ty = function
  | A "u" -> C.TUnit
  | A "b" -> C.TBool
  | A "i" -> C.TInt
  | A "s" -> C.TStr
  | L [ A "*"; a; b ] -> C.TProd (sx_ty a, sx_ty b)
  | L [ A "+"; a; b ] -> C.TSum (sx_ty a, sx_ty b)
  | L [ A "list"; a ] -> C.TList (sx_ty a)
  | _ -> bad "a type"

let rec value_sx = function
  | C.VUnit -> A "U"
  | C.VBool true -> A "T"
  | C.VBool false -> A "F"
  | C.VInt z -> L [ A "z"; A (Big_int_Z.string_of_big_int z) ]
  | C.VStr s -> S s
  | C.VPair (a, b) -> L [ A "P"; value_sx a; value_sx b ]
  | C.VInl a -> L [ A "L"; value_sx a ]
  | C.VInr a -> L [ A "R"; value_sx a ]
  | C.VNil -> A "N"
  | C.VCons (a, b) -> L [ A "C"; value_sx a; value_sx b ]

let rec sx_value = function
  | A "U" -> C.VUnit
  | A "T" -> C.VBool true
  | A "F" -> C.VBool false
  | L [ A "z"; A z ] -> C.VInt (try Big_int_Z.big_int_of_string z with Failure _ | Invalid_argument _ -> bad "an integer")
  | S s -> C.VStr s
  | L [ A "P"; a; b ] -> C.VPair (sx_value a, sx_value b)
  | L [ A "L"; a ] -> C.VInl (sx_value a)
  | L [ A "R"; a ] -> C.VInr (sx_value a)
  | A "N" -> C.VNil
  | L [ A "C"; a; b ] -> C.VCons (sx_value a, sx_value b)
  | _ -> bad "a value"

let unops = [ (C.ONot, "not"); (C.ONeg, "neg"); (C.OStrLen, "len"); (C.OShow, "show"); (C.OEscape, "escape");
              (C.OJoin, "join"); (C.OParseInt, "int"); (C.OChars, "chars"); (C.OLower, "lower"); (C.OUpper, "upper");
              (C.OCharLen, "length"); (C.OFromByte, "from_byte"); (C.ORev, "rev");
              (C.OSha256, "sha256") ]

let binops = [ (C.OAdd, "+"); (C.OSub, "-"); (C.OMul, "*"); (C.ODiv, "/"); (C.OMod, "%"); (C.OLt, "<");
               (C.OLe, "<="); (C.OEq, "=="); (C.OAnd, "&&"); (C.OOr, "||"); (C.OConcat, "++");
               (C.OPrefix, "prefix"); (C.OSlice, "slice"); (C.OByte, "byte"); (C.OFind, "find");
               (C.OSplit, "split"); (C.ORepeat, "repeat"); (C.OSliceChars, "slice_chars");
               (C.OHmac, "hmac"); (C.OPwHash, "pwhash") ]

let rassoc x l = match List.find_opt (fun (_, y) -> y = x) l with Some (o, _) -> o | None -> bad "an operator"
let name s = S s
let sx_name = function S s -> intern s | _ -> bad "a name"

let rec expr_sx = function
  | C.EVar x -> L [ A "var"; name x ]
  | C.EConst (v, t) -> L [ A "const"; value_sx v; ty_sx t ]
  | C.EUn (o, a) -> L [ A "un"; A (List.assoc o unops); expr_sx a ]
  | C.EBin (o, a, b) -> L [ A "bin"; A (List.assoc o binops); expr_sx a; expr_sx b ]
  | C.EPair (a, b) -> L [ A "pair"; expr_sx a; expr_sx b ]
  | C.EFst a -> L [ A "fst"; expr_sx a ]
  | C.ESnd a -> L [ A "snd"; expr_sx a ]
  | C.EInl (t, a) -> L [ A "inl"; ty_sx t; expr_sx a ]
  | C.EInr (t, a) -> L [ A "inr"; ty_sx t; expr_sx a ]
  | C.ECase (a, x, l, y, r) -> L [ A "case"; expr_sx a; name x; expr_sx l; name y; expr_sx r ]
  | C.EIf (c, a, b) -> L [ A "if"; expr_sx c; expr_sx a; expr_sx b ]
  | C.ELet (x, a, b) -> L [ A "let"; name x; expr_sx a; expr_sx b ]
  | C.ENil t -> L [ A "nil"; ty_sx t ]
  | C.ECons (a, b) -> L [ A "cons"; expr_sx a; expr_sx b ]
  | C.EFold (l, i, x, acc, b) -> L [ A "fold"; expr_sx l; expr_sx i; name x; name acc; expr_sx b ]

let rec sx_expr = function
  | L [ A "var"; x ] -> C.EVar (sx_name x)
  | L [ A "const"; v; t ] -> C.EConst (sx_value v, sx_ty t)
  | L [ A "un"; A o; a ] -> C.EUn (rassoc o unops, sx_expr a)
  | L [ A "bin"; A o; a; b ] -> C.EBin (rassoc o binops, sx_expr a, sx_expr b)
  | L [ A "pair"; a; b ] -> C.EPair (sx_expr a, sx_expr b)
  | L [ A "fst"; a ] -> C.EFst (sx_expr a)
  | L [ A "snd"; a ] -> C.ESnd (sx_expr a)
  | L [ A "inl"; t; a ] -> C.EInl (sx_ty t, sx_expr a)
  | L [ A "inr"; t; a ] -> C.EInr (sx_ty t, sx_expr a)
  | L [ A "case"; a; x; l; y; r ] -> C.ECase (sx_expr a, sx_name x, sx_expr l, sx_name y, sx_expr r)
  | L [ A "if"; c; a; b ] -> C.EIf (sx_expr c, sx_expr a, sx_expr b)
  | L [ A "let"; x; a; b ] -> C.ELet (sx_name x, sx_expr a, sx_expr b)
  | L [ A "nil"; t ] -> C.ENil (sx_ty t)
  | L [ A "cons"; a; b ] -> C.ECons (sx_expr a, sx_expr b)
  | L [ A "fold"; l; i; x; acc; b ] -> C.EFold (sx_expr l, sx_expr i, sx_name x, sx_name acc, sx_expr b)
  | _ -> bad "an expression"

let pat_sx = function C.PVar x -> L [ A "v"; name x ] | C.PWild -> A "_" | C.PConst v -> L [ A "c"; value_sx v ]
let sx_pat = function L [ A "v"; x ] -> C.PVar (sx_name x) | A "_" -> C.PWild | L [ A "c"; v ] -> C.PConst (sx_value v) | _ -> bad "a pattern"

let literal_sx = function
  | C.LPos (r, ps) -> L (A "pos" :: name r :: List.map pat_sx ps)
  | C.LNeg (r, ps) -> L (A "neg" :: name r :: List.map pat_sx ps)
  | C.LBind (x, e) -> L [ A "bind"; name x; expr_sx e ]
  | C.LGuard e -> L [ A "guard"; expr_sx e ]
  | C.LIn (x, e) -> L [ A "in"; name x; expr_sx e ]

let sx_literal = function
  | L (A "pos" :: r :: ps) -> C.LPos (sx_name r, List.map sx_pat ps)
  | L (A "neg" :: r :: ps) -> C.LNeg (sx_name r, List.map sx_pat ps)
  | L [ A "bind"; x; e ] -> C.LBind (sx_name x, sx_expr e)
  | L [ A "guard"; e ] -> C.LGuard (sx_expr e)
  | L [ A "in"; x; e ] -> C.LIn (sx_name x, sx_expr e)
  | _ -> bad "a literal"

let rule_sx (r : C.rule) =
  L [ name r.C.head; A (match r.C.rwhen with C.Now -> "now" | C.Next -> "next");
      L (List.map expr_sx r.C.head_args); L (List.map literal_sx r.C.body);
      (match r.C.ragg with Some e -> L [ expr_sx e ] | None -> L []) ]

let sx_rule = function
  | L [ h; A w; L args; L body; L agg ] ->
      C.mkRule (sx_name h) (List.map sx_expr args)
        (match w with "now" -> C.Now | "next" -> C.Next | _ -> bad "now or next")
        (List.map sx_literal body)
      |> fun r -> { r with C.ragg = (match agg with [ e ] -> Some (sx_expr e) | [] -> None | _ -> bad "an aggregate") }
  | _ -> bad "a rule"

let roles = [ (C.Input, "input"); (C.State, "state"); (C.Derived, "view"); (C.Output, "output") ]

let decl_sx (d : C.reldecl) = L [ name d.C.rname; A (List.assoc d.C.rrole roles); L (List.map ty_sx d.C.rcols) ]

let sx_decl = function
  | L [ n; A r; L ts ] -> { C.rname = sx_name n; C.rrole = rassoc r roles; C.rcols = List.map sx_ty ts }
  | _ -> bad "a declaration"

let rels_sx l = L (List.map (fun (n, ts) -> L [ name n; L (List.map ty_sx ts) ]) l)
let sx_rels = function L l -> List.map (function L [ n; L ts ] -> (sx_name n, List.map sx_ty ts) | _ -> bad "a relation") l | _ -> bad "relations"
let fact_sx ((r, vs) : C.fact) = L (name r :: List.map value_sx vs)
let sx_fact = function L (r :: vs) -> (sx_name r, List.map sx_value vs) | _ -> bad "a fact"

let rec pf_sx = function
  | C.PfGuard e -> L [ A "guard"; expr_sx e ]
  | C.PfAtom (r, ps) -> L (A "atom" :: name r :: List.map pat_sx ps)
  | C.PfAnd (a, b) -> L [ A "and"; pf_sx a; pf_sx b ]
  | C.PfOr (a, b) -> L [ A "or"; pf_sx a; pf_sx b ]

let rec sx_pf = function
  | L [ A "guard"; e ] -> C.PfGuard (sx_expr e)
  | L (A "atom" :: r :: ps) -> C.PfAtom (sx_name r, List.map sx_pat ps)
  | L [ A "and"; a; b ] -> C.PfAnd (sx_pf a, sx_pf b)
  | L [ A "or"; a; b ] -> C.PfOr (sx_pf a, sx_pf b)
  | _ -> bad "a property"

let prop_sx ((r, p) : C.rel * C.prop) = L [ name r; L (List.map name p.C.pvars0); pf_sx p.C.pbody ]

let sx_prop = function
  | L [ r; L vs; b ] -> (sx_name r, { C.pvars0 = List.map sx_name vs; C.pbody = sx_pf b })
  | _ -> bad "a property"

let client_sx (a : t) : sx =
  L [ A "ol-client-3";
      L (List.map decl_sx a.prog.C.decls);
      L (List.map (fun s -> L (List.map rule_sx s)) a.prog.C.strata);
      L (List.map rule_sx a.prog.C.next_rules);
      L (List.map fact_sx a.init);
      rels_sx a.inputs; rels_sx a.shared; rels_sx a.msgs_in; rels_sx a.msgs_out;
      L (List.map (fun s -> S s) a.report);
      L (List.map (fun (r, ks) -> L [ name r; L (List.map (fun k -> A (string_of_int k)) ks) ]) a.keys);
      L (List.map (fun (src, k, ts) ->
             L [ name src; A (string_of_int k); L (List.map (fun (t, kt) -> L [ name t; A (string_of_int kt) ]) ts) ])
           a.answers);
      L (List.map prop_sx a.input_contracts);
      L (List.map (fun (r, ks) -> L [ name r; L (List.map (fun k -> A (string_of_int k)) ks) ]) a.input_keys) ]

let rec sx_client = function
  | L (A "ol-client-2" :: fields) -> sx_client (L (A "ol-client-3" :: fields @ [L []; L []]))
  | L [ A "ol-client-3"; L decls; L strata; L next; L init; inputs; shared; msgs_in; msgs_out; L report; L keys; L answers; L contracts; L input_keys ] ->
      let num = function A a -> (match int_of_string_opt a with Some k -> k | None -> bad "a column") | _ -> bad "a column" in
      { prog =
          { C.decls = List.map sx_decl decls;
            C.strata = List.map (function L rs -> List.map sx_rule rs | _ -> bad "a stratum") strata;
            C.next_rules = List.map sx_rule next };
        init = List.map sx_fact init;
        inputs = sx_rels inputs; shared = sx_rels shared; msgs_in = sx_rels msgs_in; msgs_out = sx_rels msgs_out;
        report = List.map (function S s -> s | _ -> bad "a report line") report;
        keys = List.map (function L [ r; L ks ] -> (sx_name r, List.map num ks) | _ -> bad "a key") keys;
        answers =
          List.map
            (function
              | L [ src; k; L ts ] ->
                  (sx_name src, num k, List.map (function L [ t; kt ] -> (sx_name t, num kt) | _ -> bad "a target") ts)
              | _ -> bad "an answers outcome")
            answers;
        input_contracts = List.map sx_prop contracts;
        input_keys = List.map (function L [ r; L ks ] -> (sx_name r, List.map num ks) | _ -> bad "an input key") input_keys }
  | _ -> raise (Bad "not a compiled client program (ol-client-3)")

let encode (a : t) : string = to_string (client_sx a)
let decode (src : string) : t = sx_client (of_string src)

(* ---------- the compiled plans, shipped with a client ----------

   Building a program's plans (Plan.iplan_of: the strata's reads, heads and
   indexes; and the well-formedness check) is a pure function of the program,
   and costs a browser half a second for a page program of a couple of
   thousand rules. The compiler runs the same proved functions when it builds
   a deployment, so it writes their result next to client.olc as client.plan:
   a first line naming the client.olc text it belongs to (its MD5), then the
   [plan] in base64, in the plain binary form below (OCaml's Marshal writes
   an integer from 2^30 up with a code the browser's runtime refuses, and
   its format is the two runtimes' to agree on; this one is ours). ol.js
   reads it and finishes the plans from it
   (the compiled rules hold closures, which cannot travel, and are cheap to
   make: [cplan_of_ip] is Plan.cplan_of from its iplan onwards). A plan that
   names another text, or that cannot be read, is ignored and the plans are
   built. The browser trusts it as it trusts client.olc: both are the
   server's word, written by the same `ol` from the same program. *)

type plan = { p_art : t; p_iplan : C.iplan; p_wf : bool }

(* A binary form of plain data: an int as a zigzag varint ('i'), a string
   once ('s', its length, its bytes) and by its number after ('r'), a block as
   its tag, its size and its fields ('b'). Nothing else: a value holding a
   closure, a float or a custom block (a big integer) is refused, and an int
   beyond 32 bits too, as the browser's ints are 32 bits. The reader makes
   the same blocks back (Obj.new_block), so, like Marshal, it is only as
   right as the type it is read at: the plan's, written by the same code.

   Both walk a block's last field in a loop, not by a recursive call: a
   list's tail is its last field, so a list of any length (the initial facts
   of a large state) takes no stack (a JavaScript stack holds about ten
   thousand calls). The bytes are the same in the same order. *)
let bin_write (v : Obj.t) : string =
  let b = Buffer.create (1 lsl 20) in
  let strings : (string, int) Hashtbl.t = Hashtbl.create 4096 in
  let nstr = ref 0 in
  let rec varint n = if n < 128 then Buffer.add_char b (Char.chr n) else (Buffer.add_char b (Char.chr (n land 127 lor 128)); varint (n lsr 7)) in
  let rec go (o : Obj.t) =
    let o = ref o and fin = ref false in
    while not !fin do
      let x = !o in
      if Obj.is_int x then begin
        let n : int = Obj.obj x in
        if n > 0x7fffffff || n < -0x80000000 then failwith "an int beyond 32 bits";
        Buffer.add_char b 'i';
        varint (if n >= 0 then n lsl 1 else ((-n) lsl 1) - 1);
        fin := true
      end
      else
        let t = Obj.tag x in
        if t = Obj.string_tag then begin
          let s : string = Obj.obj x in
          (match Hashtbl.find_opt strings s with
           | Some k -> Buffer.add_char b 'r'; varint k
           | None ->
               Hashtbl.add strings s !nstr; incr nstr;
               Buffer.add_char b 's'; varint (String.length s); Buffer.add_string b s);
          fin := true
        end
        else if t < Obj.no_scan_tag then begin
          let n = Obj.size x in
          Buffer.add_char b 'b'; varint t; varint n;
          if n = 0 then fin := true
          else begin
            for i = 0 to n - 2 do go (Obj.field x i) done;
            o := Obj.field x (n - 1)
          end
        end
        else failwith (Printf.sprintf "a block of tag %d (a float, a custom block or a closure)" t)
    done
  in
  go v;
  Buffer.contents b

let bin_read (s : string) : Obj.t =
  let total = String.length s in
  let pos = ref 0 in
  let nodes = ref 0 in
  let max_nodes = max 65536 (total * 2) in
  let strings = ref (Array.make 4096 "") and nstr = ref 0 in
  let byte () =
    if !pos >= total then failwith "unexpected end of plan";
    let c = Char.code s.[!pos] in
    incr pos;
    c
  in
  let rec varint shift acc =
    if shift > 56 then failwith "varint overflow";
    let c = byte () in
    let acc = acc lor ((c land 127) lsl shift) in
    if c < 128 then acc else varint (shift + 7) acc
  in
  (* a value that is not a block *)
  let leaf () =
    if !pos >= total then failwith "unexpected end of plan";
    match s.[!pos] with
    | 'i' -> incr pos; let z = varint 0 0 in Obj.repr (if z land 1 = 0 then z lsr 1 else - ((z + 1) lsr 1))
    | 's' ->
        incr pos;
        let n = varint 0 0 in
        if n < 0 || n > total - !pos then failwith "bad string length in plan";
        let str = String.sub s !pos n in
        pos := !pos + n;
        if !nstr = Array.length !strings then strings := Array.append !strings (Array.make (Array.length !strings) "");
        !strings.(!nstr) <- str; incr nstr;
        Obj.repr str
    | 'r' ->
        incr pos;
        let idx = varint 0 0 in
        if idx < 0 || idx >= !nstr then failwith "bad string reference in plan";
        Obj.repr !strings.(idx)
    | c -> failwith (Printf.sprintf "a bad code %C at %d" c !pos)
  in
  (* each value goes into field [!slot] of [!into]; a block's fields but its
     last are read by recursive calls, its last by the loop *)
  let rec go depth =
    if depth > 512 then failwith "plan nesting too deep";
    let holder = Obj.new_block 0 1 in
    let into = ref holder and slot = ref 0 and fin = ref false in
    while not !fin do
      incr nodes;
      if !nodes > max_nodes then failwith "plan node limit exceeded";
      if !pos >= total then failwith "unexpected end of plan";
      if s.[!pos] = 'b' then begin
        incr pos;
        let t = varint 0 0 in
        let n = varint 0 0 in
        (* Only structured OCaml data blocks (tag < no_scan_tag) and bounded arity. *)
        if t < 0 || t >= Obj.no_scan_tag || n < 0 || n > 65536 then failwith "invalid block header in plan";
        let o = Obj.new_block t n in
        Obj.set_field !into !slot o;
        if n = 0 then fin := true
        else begin
          for i = 0 to n - 2 do Obj.set_field o i (go (depth + 1)) done;
          into := o;
          slot := n - 1
        end
      end
      else begin
        Obj.set_field !into !slot (leaf ());
        fin := true
      end
    done;
    Obj.field holder 0
  in
  let res = go 0 in
  if !pos <> total then failwith "trailing bytes in plan";
  res

(* [cplan_of p], given [iplan_of p]: the same record, built the same way *)
let cplan_of_ip (ip : C.iplan) : C.cplan =
  let sps = C.plans_of ip.C.ip_strata in
  { C.cp_ip = ip; cp_strata = sps; cp_rd = C.readers_of sps; cp_next = List.map C.cnplan_of ip.C.ip_next;
    cp_hset = C.rs_of (List.append ip.C.ip_hs ip.C.ip_nh) }

let plan_hash (olc : string) = Digest.to_hex (Digest.string olc)

let base64 (s : string) =
  let tbl = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/" in
  let n = String.length s in
  let b = Buffer.create ((n + 2) / 3 * 4) in
  let i = ref 0 in
  while !i + 2 < n do
    let x = Char.code s.[!i] and y = Char.code s.[!i + 1] and z = Char.code s.[!i + 2] in
    Buffer.add_char b tbl.[x lsr 2];
    Buffer.add_char b tbl.[((x land 3) lsl 4) lor (y lsr 4)];
    Buffer.add_char b tbl.[((y land 15) lsl 2) lor (z lsr 6)];
    Buffer.add_char b tbl.[z land 63];
    i := !i + 3
  done;
  (match n - !i with
   | 1 ->
       let x = Char.code s.[!i] in
       Buffer.add_char b tbl.[x lsr 2]; Buffer.add_char b tbl.[(x land 3) lsl 4]; Buffer.add_string b "=="
   | 2 ->
       let x = Char.code s.[!i] and y = Char.code s.[!i + 1] in
       Buffer.add_char b tbl.[x lsr 2]; Buffer.add_char b tbl.[((x land 3) lsl 4) lor (y lsr 4)];
       Buffer.add_char b tbl.[(y land 15) lsl 2]; Buffer.add_char b '='
   | _ -> ());
  Buffer.contents b

(* client.plan for a client whose client.olc is [olc] *)
let plan_blob (olc : string) (a : t) : string =
  let p = { p_art = a; p_iplan = C.iplan_of a.prog; p_wf = C.wf_prog a.prog } in
  plan_hash olc ^ "\n" ^ base64 ("OLP3" ^ bin_write (Obj.repr p))

(* the plan in client.plan's bytes (its base64 decoded), if it is the one of
   [olc] when that text is at hand (the plan holds the program itself, so a
   page may load from it alone); else why not *)
let plan_read ?olc (hash : string) (bytes : string) : (plan, string) result =
  match olc with
  | Some olc when hash <> plan_hash olc -> Error ("it is another program's (" ^ hash ^ ", not " ^ plan_hash olc ^ ")")
  | _ ->
    (* The OLP3 marker carries input premises (input_contracts, input_keys).
       Legacy 9-field plans (which never had input premises) are still accepted
       through the bounds-checked bin_read with strict block tag/size checks,
       unless the matching .olc source declares input premises. *)
    match (if String.starts_with ~prefix:"OLP3" bytes then
             (Obj.obj (bin_read (String.sub bytes 4 (String.length bytes - 4))) : plan)
           else
             let old = bin_read bytes in
             if Obj.is_int old || Obj.tag old <> 0 || Obj.size old <> 3 then failwith "bad legacy plan";
             let a = Obj.field old 0 in
             if Obj.is_int a || Obj.tag a <> 0 || Obj.size a <> 9 then failwith "bad legacy artifact";
             let art = { prog = Obj.obj (Obj.field a 0); init = Obj.obj (Obj.field a 1);
                         inputs = Obj.obj (Obj.field a 2); shared = Obj.obj (Obj.field a 3);
                         msgs_in = Obj.obj (Obj.field a 4); msgs_out = Obj.obj (Obj.field a 5);
                         report = Obj.obj (Obj.field a 6); keys = Obj.obj (Obj.field a 7);
                         answers = Obj.obj (Obj.field a 8); input_contracts = []; input_keys = [] } in
             (match olc with
              | Some src ->
                  let expected = decode src in
                  if expected.input_contracts <> [] || expected.input_keys <> [] then
                    failwith "legacy plan missing required input contracts"
              | None -> ());
             { p_art = art; p_iplan = Obj.obj (Obj.field old 1); p_wf = Obj.obj (Obj.field old 2) }) with
    | p -> Ok p
    | exception e -> Error ("it could not be read: " ^ Printexc.to_string e)

(* ---------- desktop apps ----------

   A desktop app ([desktop "name" page "shell.html".]) is compiled and proved
   by `ol build`, into one file the native host (runtime/desktop) runs: the
   compiled program, as for a browser, the files its page needs (the page
   shell, then each widget script in the order the program names them), and
   its icon (a PNG, optional; at the end, so older files still load), and the
   program its terminals run ([terminal "std/term.ol".], compiled and proved
   the same way; optional, after the icon). *)

type app = {
  app_name : string;
  client : t;
  page : string; (* the page shell (HTML) *)
  icon : string; (* the app's icon, a PNG ("": none) *)
  widgets : (string * string) list; (* widget scripts: name as written, contents *)
  state_props : C.props; (* the properties of state relations: a saved state must meet them *)
  state_keys : (string * int list) list; (* and the keys of state *)
  terminal : t option; (* the program each terminal runs, one instance per terminal *)
  stored : (string * string) list;
      (* [input old_r(...) from stored r]: the input and the relation it reads in its
         saved shape, to migrate a saved state (docs/language.md, Migrations) *)
  stored_props : C.props; (* what the program says of those inputs: the saved facts must meet it *)
  stored_keys : (string * int list) list; (* and their keys *)
  transient : string list;
      (* [transient r.]: state relations never written to the saved state, and never read
         from one: each start has their initial facts *)
}

let encode_app (a : app) : string =
  to_string
    (L ([ A "ol-desktop-1"; S a.app_name; S a.page;
         L (List.map (fun (n, c) -> L [ S n; S c ]) a.widgets);
         L (List.map prop_sx a.state_props);
         L (List.map (fun (r, ks) -> L (name r :: List.map (fun k -> A (string_of_int k)) ks)) a.state_keys);
         client_sx a.client; S a.icon ]
       @ (match a.terminal with Some t -> [ client_sx t ] | None -> [])
       @ (if a.stored = [] then []
       else
         [ L
             [ A "stored";
               L (List.map (fun (i, r) -> L [ name i; name r ]) a.stored);
               L (List.map prop_sx a.stored_props);
               L (List.map (fun (r, ks) -> L (name r :: List.map (fun k -> A (string_of_int k)) ks)) a.stored_keys) ] ])
       @ if a.transient = [] then [] else [ L [ A "transient"; L (List.map name a.transient) ] ]))

let decode_app (src : string) : app =
  let keys_of =
    List.map (function
      | L (r :: ks) -> (sx_name r, List.map (function A k -> int_of_string k | _ -> bad "a column") ks)
      | _ -> bad "a key")
  in
  match of_string src with
  | L (A "ol-desktop-1" :: S app_name :: S page :: L widgets :: L props :: L keys :: client :: rest) ->
      (* then the icon, the terminal's program and the stored inputs, each optional *)
      let icon = match rest with S b :: _ -> b | _ -> "" in
      let rest = match rest with S _ :: r -> r | r -> r in
      let stored_sx = List.find_opt (function L (A "stored" :: _) -> true | _ -> false) rest in
      let transient =
        match List.find_opt (function L (A "transient" :: _) -> true | _ -> false) rest with
        | Some (L [ _; L rs ]) -> List.map sx_name rs
        | Some _ -> bad "the transient relations"
        | None -> []
      in
      let terminal =
        match List.filter (function L (A ("stored" | "transient") :: _) -> false | _ -> true) rest with
        | t :: _ -> Some (sx_client t)
        | [] -> None
      in
      let stored, stored_props, stored_keys =
        match stored_sx with
        | Some (L [ _; L ins; L ps; L ks ]) ->
            ( List.map (function L [ i; r ] -> (sx_name i, sx_name r) | _ -> bad "a stored input") ins,
              List.map sx_prop ps,
              keys_of ks )
        | _ -> ([], [], [])
      in
      { app_name; page; icon; terminal; stored; stored_props; stored_keys; transient;
        widgets = List.map (function L [ S n; S c ] -> (n, c) | _ -> bad "a widget") widgets;
        state_props = List.map sx_prop props;
        state_keys =
          List.map
            (function
              | L (r :: ks) -> (sx_name r, List.map (function A k -> int_of_string k | _ -> bad "a column") ks)
              | _ -> bad "a key")
            keys;
        client = sx_client client }
  | _ -> raise (Bad "not a compiled desktop app (ol-desktop-1)")

(* ---------- a compiled server program ----------

   What a host other than [ol run] needs to serve a program that `ol` has
   compiled and proved: the program, its initial facts, the platform's
   schema of its inputs (client and port messages, and the ports'
   contracts), its shared relations, the outcomes still checked on every
   tick, what a stored state must meet, and its [to net] contracts. A
   Cloudflare Worker serves programs this way (runtime/cloudflare). *)

type net = {
  nname : string;
  nmethod : string;
  nurl : string;
  nheaders : (string * (bool * string) list) list; (* header: parts, (true, NAME) a secret *)
  nfixed : (string * C.value) list;
  nfields : string list;
  nbody : string; (* a body template ("" none) *)
  nblob : string; (* the field whose file is the body ("" none) *)
  nstream : string; (* a streamed reply's pieces: "sse" or "lines" ("" not streamed) *)
}

type server = {
  sprog : C.prog;
  sinit : C.db;
  smsgs_in : (string * C.ty list) list;
  smsgs_out : (string * C.ty list) list;
  sexts : (string * C.ty list) list;
  scontracts : C.props;
  sshares : (string * C.ty list) list;
  sscopes : (string * (string * int)) list;
  skeys : (string * int list) list; (* keys checked on every tick *)
  sanswers : (string * int * (string * int) list) list; (* answers checked on every tick *)
  sstate_keys : (string * int list) list; (* a stored state must meet them *)
  sprops : C.props; (* and these *)
  snets : net list;
  sreport : string list;
  sjsons : (string * (string * (C.jpath * C.jshape) list)) list; (* replies with JSON data: reply, data relation, fields by path and shape *)
  scaps : (string * int) list; (* [limit r n.]: checked on what each tick commits *)
  sports_out : (string * string) list; (* output relation, its port *)
  sports_in : (string * string) list; (* input relation, its port *)
  sinput_contracts : C.props;
  sinput_keys : (string * int list) list;
}

let jpath_sx (p : C.jpath) =
  L (List.map (function C.JKey k -> L [ A "k"; S k ] | C.JIdx i -> L [ A "i"; A (string_of_int i) ] | C.JParse -> L [ A "j" ]) p)
let sx_jpath = function
  | L l ->
      List.map
        (function L [ A "k"; S k ] -> C.JKey k | L [ A "i"; A i ] -> C.JIdx (num "an index" i) | L [ A "j" ] -> C.JParse | _ -> bad "a path step")
        l
  | _ -> bad "a path"
let jshape_sx = function
  | C.JScalar t -> L [ A "s"; ty_sx t ]
  | C.JList parts -> L [ A "l"; L (List.map (fun (p, t) -> L [ jpath_sx p; ty_sx t ]) parts) ]
let sx_jshape = function
  | L [ A "s"; t ] -> C.JScalar (sx_ty t)
  | L [ A "l"; L parts ] -> C.JList (List.map (function L [ p; t ] -> (sx_jpath p, sx_ty t) | _ -> bad "a part") parts)
  | _ -> bad "a field shape"
let props_sx (ps : C.props) = L (List.map prop_sx ps)
let sx_props = function L l -> List.map sx_prop l | _ -> bad "properties"

let int_sx n = A (string_of_int n)
let sx_int = function A n -> num "a number" n | _ -> bad "a number"
let keys_sx l = L (List.map (fun (r, ks) -> L [ name r; L (List.map int_sx ks) ]) l)
let sx_keys = function L l -> List.map (function L [ r; L ks ] -> (sx_name r, List.map sx_int ks) | _ -> bad "a key") l | _ -> bad "keys"

let net_sx (n : net) =
  L [ S n.nname; S n.nmethod; S n.nurl;
      L (List.map (fun (h, parts) -> L [ S h; L (List.map (fun (sec, t) -> L [ A (if sec then "secret" else "text"); S t ]) parts) ]) n.nheaders);
      L (List.map (fun (f, v) -> L [ S f; value_sx v ]) n.nfixed);
      L (List.map (fun f -> S f) n.nfields); S n.nbody; S n.nblob; S n.nstream ]

let rec sx_net = function
  (* before streamed replies: no stream *)
  | L [ nname; nmethod; nurl; hs; fixed; fields; nbody; nblob ] -> sx_net (L [ nname; nmethod; nurl; hs; fixed; fields; nbody; nblob; S "" ])
  | L [ S nname; S nmethod; S nurl; L hs; L fixed; L fields; S nbody; S nblob; S nstream ] ->
      { nname; nmethod; nurl; nbody; nblob; nstream;
        nheaders =
          List.map
            (function
              | L [ S h; L parts ] -> (h, List.map (function L [ A k; S t ] -> (k = "secret", t) | _ -> bad "a header part") parts)
              | _ -> bad "a header")
            hs;
        nfixed = List.map (function L [ S f; v ] -> (f, sx_value v) | _ -> bad "a fixed field") fixed;
        nfields = List.map (function S f -> f | _ -> bad "a field") fields }
  | _ -> bad "a net contract"

let encode_server (a : server) : string =
  to_string
    (L [ A "ol-server-4";
         L (List.map decl_sx a.sprog.C.decls);
         L (List.map (fun s -> L (List.map rule_sx s)) a.sprog.C.strata);
         L (List.map rule_sx a.sprog.C.next_rules);
         L (List.map fact_sx a.sinit);
         rels_sx a.smsgs_in; rels_sx a.smsgs_out; rels_sx a.sexts; props_sx a.scontracts;
         rels_sx a.sshares;
         L (List.map (fun (r, (v, i)) -> L [ name r; name v; int_sx i ]) a.sscopes);
         keys_sx a.skeys;
         L (List.map (fun (s, k, ts) -> L [ name s; int_sx k; L (List.map (fun (t, kt) -> L [ name t; int_sx kt ]) ts) ]) a.sanswers);
         keys_sx a.sstate_keys; props_sx a.sprops;
         L (List.map net_sx a.snets);
         L (List.map (fun s -> S s) a.sreport);
         L (List.map (fun (r, (d, fs)) -> L [ name r; name d; L (List.map (fun (p, sh) -> L [ jpath_sx p; jshape_sx sh ]) fs) ]) a.sjsons);
         L (List.map (fun (r, n) -> L [ name r; int_sx n ]) a.scaps);
         L (List.map (fun (r, p) -> L [ name r; S p ]) a.sports_out);
         L (List.map (fun (r, p) -> L [ name r; S p ]) a.sports_in);
         props_sx a.sinput_contracts; keys_sx a.sinput_keys ])

let rec sx_server = function
  | L (A "ol-server-3" :: fields) -> sx_server (L (A "ol-server-4" :: fields @ [L []; L []]))
  | L [ A "ol-server-4"; L decls; L strata; L next; L init; msgs_in; msgs_out; exts; contracts; shares; L scopes;
        keys; L answers; state_keys; props; L nets; L report; L jsons; L caps; L ports_out; L ports_in; input_contracts; input_keys ] ->
      { sprog =
          { C.decls = List.map sx_decl decls;
            C.strata = List.map (function L rs -> List.map sx_rule rs | _ -> bad "a stratum") strata;
            C.next_rules = List.map sx_rule next };
        sinit = List.map sx_fact init;
        smsgs_in = sx_rels msgs_in; smsgs_out = sx_rels msgs_out; sexts = sx_rels exts; scontracts = sx_props contracts;
        sshares = sx_rels shares;
        sscopes = List.map (function L [ r; v; i ] -> (sx_name r, (sx_name v, sx_int i)) | _ -> bad "a scope") scopes;
        skeys = sx_keys keys;
        sanswers =
          List.map
            (function
              | L [ s; k; L ts ] -> (sx_name s, sx_int k, List.map (function L [ t; kt ] -> (sx_name t, sx_int kt) | _ -> bad "a target") ts)
              | _ -> bad "an answers")
            answers;
        sstate_keys = sx_keys state_keys; sprops = sx_props props;
        snets = List.map sx_net nets;
        sreport = List.map (function S s -> s | _ -> bad "a report line") report;
        sjsons =
          List.map
            (function
              | L [ r; d; L fs ] -> (sx_name r, (sx_name d, List.map (function L [ p; sh ] -> (sx_jpath p, sx_jshape sh) | _ -> bad "a field") fs))
              | _ -> bad "a JSON reply")
            jsons;
        scaps = List.map (function L [ r; n ] -> (sx_name r, sx_int n) | _ -> bad "a limit") caps;
        sports_out = List.map (function L [ r; S p ] -> (sx_name r, p) | _ -> bad "a port relation") ports_out;
        sports_in = List.map (function L [ r; S p ] -> (sx_name r, p) | _ -> bad "a port relation") ports_in;
        sinput_contracts = sx_props input_contracts; sinput_keys = sx_keys input_keys }
  | _ -> raise (Bad "not a compiled server program (ol-server-4)")

let decode_server src = sx_server (of_string src)

(* The sandbox admission budget: one computation shared by the host
   (Server.prepare_sandbox) and the certificate verifier, so a client's
   checked claim and the platform's admission cannot disagree about W.

   The proved part is the extracted analysis ([an_ok], [checkN], [sandbox_W];
   CostCheck.sandbox_tick). The keys, column limits and caps are what the
   bound assumes of every state it meets: a host MUST check them on stored
   state and on each commit ([state_okb], [commit_okb]) and the inputs with
   [inputs_okb]. A certificate that carries a budget does not replace that. *)
module Sandbox_budget = struct
  open C

  type limits = { in_facts : int; st_facts : int; vsize : int; int_max : int }

  type plan = {
    cp : cplan;
    keys : (rel * int list) list;
    lims : ((rel * int) * int) list;
    caps : (rel * int) list;
    sg : int -> Big_int_Z.big_int;
    w : Big_int_Z.big_int;
    state_facts : int; (* the quota used: the limit, or the caps' sum when smaller *)
  }

  let is_state decls r = role_of decls r = Some State

  (* the state's quota: [n], or less when every state relation has a cap *)
  let state_quota decls caps n =
    let states = List.filter_map (fun (d : reldecl) -> if d.rrole = State then Some d.rname else None) decls in
    if states <> [] && List.for_all (fun r -> List.mem_assoc r caps) states then
      List.fold_left (fun a r -> let k = List.assoc r caps in if k >= n - a then n else a + k) 0 states
    else n

  (* Column [k] of a state relation whose proved property says [len(x) <= n]
     (or [== n], [< n]) of its [k]-th variable, at the top of its
     conjunctions. Checked again on what each tick commits. *)
  let column_limits ?(intern = Fun.id) decls (props : props) : ((rel * int) * int) list =
    let rec conj = function EBin (OAnd, a, b) -> conj a @ conj b | e -> [ e ] in
    let rec guards = function PfAnd (a, b) -> guards a @ guards b | PfGuard e -> conj e | _ -> [] in
    (* Bound.v: vsize (VStr s) = 1 + String.length s *)
    let size_of_len n = n + 1 in
    let index x vars =
      let rec go i = function [] -> None | v :: r -> if v = x then Some i else go (i + 1) r in go 0 vars in
    List.sort_uniq compare
      (List.concat_map
         (fun (r, (pr : prop)) ->
           if not (is_state decls r) then []
           else
             List.filter_map
               (function
                 | EBin ((OLe | OEq), EUn (OStrLen, EVar x), EConst (VInt z, _))
                 | EBin (OEq, EConst (VInt z, _), EUn (OStrLen, EVar x))
                   when Big_int_Z.is_int_big_int z && Big_int_Z.sign_big_int z >= 0
                        && Big_int_Z.lt_big_int z (Big_int_Z.big_int_of_int max_int) ->
                     Option.map (fun k -> ((intern r, k), size_of_len (Big_int_Z.int_of_big_int z))) (index x pr.pvars0)
                 | EBin (OLt, EUn (OStrLen, EVar x), EConst (VInt z, _))
                   when Big_int_Z.is_int_big_int z && Big_int_Z.sign_big_int z > 0 ->
                     Option.map (fun k -> ((intern r, k), size_of_len (Big_int_Z.int_of_big_int z - 1))) (index x pr.pvars0)
                 | _ -> None)
               (guards pr.pbody))
         props)

  (* The bound that decides admission is a number of steps. The core computes it
     with exact integers and checks what it reads as machine ones; were one ever
     to wrap, a negative bound would be under every limit. *)
  let sound_bound w = if Big_int_Z.sign_big_int w < 0 then Error "the sandbox cost bound came out negative" else Ok w

  (* [state_keys]: keys of state relations that hold of every stored state
     (proved by induction, or checked by the host on each commit). *)
  let prepare ?(intern = Fun.id) ?(mark = fun (_ : string) -> ()) ~(prog : prog) ~(props : props)
      ~state_keys ~caps (l : limits) : (plan, string) result =
    if l.in_facts <= 0 || l.st_facts <= 0 || l.vsize <= 0 || l.int_max <= 0 then Error "invalid sandbox limits"
    else begin
      mark "plan";
      let cp = cplan_of prog in
      let keys = List.sort_uniq compare state_keys @ input_keys in
      let lims = column_limits ~intern prog.decls props in
      let state_facts = state_quota prog.decls caps l.st_facts in
      if not (an_ok cp keys lims) then Error "program has no sandbox cost bound"
      else begin
        mark "symbols";
        let n = Big_int_Z.big_int_of_int in
        let constraints = an_cons cp keys lims caps in
        mark "solve symbols";
        let sg = solveN constraints (limitsN cp (n l.vsize) (n l.in_facts) (n state_facts) (n l.int_max) one_per_event) in
        mark "constraints";
        if not (checkN constraints sg) then Error "invalid sandbox limits"
        else begin
          mark "tick bound";
          let w = sandbox_W cp keys lims sg in
          mark "complete";
          Result.map (fun w -> { cp; keys; lims; caps; sg; w; state_facts }) (sound_bound w)
        end
      end
    end

  (* The HTTP instance profile, as far as the core program shows it. Every
     effect is an output, so outputs are a whitelist: ports, network contracts
     and browser sockets all appear as other outputs. The host feeds a program
     only HTTP request facts, so an input it never sends is inert (a page
     declares click, submitted and the like for its browser side); the
     scheduled and socket events are named, to say plainly they will not come. *)
  let non_http_inputs = [ "clock"; "ws_open"; "ws_msg"; "ws_arg"; "ws_close" ]
  let http_outputs = [ "response"; "redirect"; "page_response"; "response_header"; "node"; "text"; "attr" ]

  let http_profile_error (p : prog) : string option =
    List.find_map
      (fun (d : reldecl) ->
        match d.rrole with
        | Input when List.mem d.rname non_http_inputs ->
            Some (Printf.sprintf "input %s is outside the HTTP sandbox profile" d.rname)
        | Output when not (List.mem d.rname http_outputs) ->
            Some (Printf.sprintf "output %s is outside the HTTP sandbox profile" d.rname)
        | _ -> None)
      p.decls
end
