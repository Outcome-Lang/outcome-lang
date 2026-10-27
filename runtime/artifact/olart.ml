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
}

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
  let rec item () =
    skip ();
    if !i >= n then raise (Bad "unexpected end");
    match src.[!i] with
    | '(' ->
        incr i;
        let acc = ref [] in
        skip ();
        while !i < n && src.[!i] <> ')' do
          acc := item () :: !acc;
          skip ()
        done;
        if !i >= n then raise (Bad "unclosed (");
        incr i;
        L (List.rev !acc)
    | '#' ->
        incr i;
        let start = !i in
        while !i < n && src.[!i] <> ':' do incr i done;
        let len = int_of_string (String.sub src start (!i - start)) in
        incr i;
        if !i + len > n then raise (Bad "short string");
        let s = String.sub src !i len in
        i := !i + len;
        S s
    | _ ->
        let start = !i in
        while !i < n && not (String.contains " \n()" src.[!i]) do incr i done;
        A (String.sub src start (!i - start))
  in
  let x = item () in
  skip ();
  if !i <> n then raise (Bad "trailing text");
  x

(* ---------- the core's types ---------- *)

let bad what = raise (Bad ("not " ^ what))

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
  | L [ A "z"; A z ] -> C.VInt (Big_int_Z.big_int_of_string z)
  | S s -> C.VStr s
  | L [ A "P"; a; b ] -> C.VPair (sx_value a, sx_value b)
  | L [ A "L"; a ] -> C.VInl (sx_value a)
  | L [ A "R"; a ] -> C.VInr (sx_value a)
  | A "N" -> C.VNil
  | L [ A "C"; a; b ] -> C.VCons (sx_value a, sx_value b)
  | _ -> bad "a value"

let unops = [ (C.ONot, "not"); (C.ONeg, "neg"); (C.OStrLen, "len"); (C.OShow, "show"); (C.OEscape, "escape");
              (C.OJoin, "join"); (C.OParseInt, "int"); (C.OChars, "chars"); (C.OLower, "lower"); (C.OUpper, "upper");
              (C.OCharLen, "length"); (C.OFromByte, "from_byte"); (C.ORev, "rev") ]

let binops = [ (C.OAdd, "+"); (C.OSub, "-"); (C.OMul, "*"); (C.ODiv, "/"); (C.OMod, "%"); (C.OLt, "<");
               (C.OLe, "<="); (C.OEq, "=="); (C.OAnd, "&&"); (C.OOr, "||"); (C.OConcat, "++");
               (C.OPrefix, "prefix"); (C.OSlice, "slice"); (C.OByte, "byte"); (C.OFind, "find");
               (C.OSplit, "split"); (C.ORepeat, "repeat"); (C.OSliceChars, "slice_chars") ]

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

let client_sx (a : t) : sx =
  L [ A "ol-client-2";
      L (List.map decl_sx a.prog.C.decls);
      L (List.map (fun s -> L (List.map rule_sx s)) a.prog.C.strata);
      L (List.map rule_sx a.prog.C.next_rules);
      L (List.map fact_sx a.init);
      rels_sx a.inputs; rels_sx a.shared; rels_sx a.msgs_in; rels_sx a.msgs_out;
      L (List.map (fun s -> S s) a.report);
      L (List.map (fun (r, ks) -> L [ name r; L (List.map (fun k -> A (string_of_int k)) ks) ]) a.keys);
      L (List.map (fun (src, k, ts) ->
             L [ name src; A (string_of_int k); L (List.map (fun (t, kt) -> L [ name t; A (string_of_int kt) ]) ts) ])
           a.answers) ]

let sx_client = function
  | L [ A "ol-client-2"; L decls; L strata; L next; L init; inputs; shared; msgs_in; msgs_out; L report; L keys; L answers ] ->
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
            answers }
  | _ -> raise (Bad "not a compiled client program (ol-client-2)")

let encode (a : t) : string = to_string (client_sx a)
let decode (src : string) : t = sx_client (of_string src)

(* A program as olr/olc_pack marshals it (decoded, its equal parts shared),
   for a host that has it built in; its relation names interned as decode
   interns them (unless a name is already, by another program). *)
let unpack (bin : string) : t =
  let a : t = Marshal.from_string bin 0 in
  List.iter (fun (d : C.reldecl) -> if not (Hashtbl.mem names d.C.rname) then Hashtbl.add names d.C.rname d.C.rname)
    a.prog.C.decls;
  a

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
}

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

let encode_app (a : app) : string =
  to_string
    (L ([ A "ol-desktop-1"; S a.app_name; S a.page;
         L (List.map (fun (n, c) -> L [ S n; S c ]) a.widgets);
         L (List.map prop_sx a.state_props);
         L (List.map (fun (r, ks) -> L (name r :: List.map (fun k -> A (string_of_int k)) ks)) a.state_keys);
         client_sx a.client; S a.icon ]
       @ match a.terminal with Some t -> [ client_sx t ] | None -> []))

let decode_app (src : string) : app =
  match of_string src with
  | L ([ A "ol-desktop-1"; S app_name; S page; L widgets; L props; L keys; client ] as l)
  | L ([ A "ol-desktop-1"; S app_name; S page; L widgets; L props; L keys; client; _ ] as l)
  | L ([ A "ol-desktop-1"; S app_name; S page; L widgets; L props; L keys; client; _; _ ] as l) ->
      let icon = match List.nth_opt l 7 with Some (S b) -> b | _ -> "" in
      let terminal = match List.nth_opt l 8 with Some t -> Some (sx_client t) | None -> None in
      { app_name; page; icon; terminal;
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
