(* The extracted JSON decoder (theories/Json.v, json_get) against Python's
   json module, on random documents: numbers valid and not, every escape,
   surrogate pairs and lone surrogates, raw UTF-8, nesting, whitespace,
   duplicate and missing fields, wrong types, and mangled bytes. Python reads
   them the way the decoder means to (RFC 8259: no NaN or Infinity; a string
   with a lone surrogate is no text; a declared field given twice is no data),
   and the two must give the same fields, or both none. Documents that are
   not UTF-8 after mangling are left out (Python reads text, not bytes). *)

module C = Oc_core

let fs = [ ("a", C.TInt); ("b", C.TStr); ("c", C.TBool) ]

let pick l = List.nth l (Random.int (List.length l))

let ws () = pick [ ""; ""; ""; " "; "\n"; "\t"; "\r\n  "; "  " ]

let gen_int () =
  pick
    [ string_of_int (Random.int 100);
      string_of_int (- Random.int 100000);
      "0"; "-0";
      "123456789012345678901234567890";
      "-98765432109876543210" ]

let gen_float () = pick [ "1.5"; "1e3"; "-2E-2"; "0.0"; "3.25e+10"; "1E400"; "-0.5" ]

let gen_bad_number () = pick [ "01"; "1."; ".5"; "-"; "1e"; "+1"; "0x10"; "NaN"; "Infinity"; "--1"; "1e+" ]

let gen_str_body () =
  let b = Buffer.create 16 in
  (* mostly short; now and then thousands of characters, as a model's reply is *)
  for _ = 1 to (if Random.int 200 = 0 then 2000 + Random.int 6000 else Random.int 8) do
    Buffer.add_string b
      (pick
         [ "a"; "z"; " "; "Q"; "7"; "\\n"; "\\\""; "\\\\"; "\\/"; "\\b"; "\\f"; "\\r"; "\\t";
           "\\u00e9"; "\\u20AC"; "\\ud83d\\ude00"; "\\u0041"; "\\u0000"; "\xc3\xa9"; "\xe2\x82\xac";
           "\xf0\x9f\x98\x80"; "\x7f";
           (* rarely: what the decoder refuses *)
           (if Random.int 20 = 0 then "\\ud800" else "x");
           (if Random.int 20 = 0 then "\\udc00x" else "y");
           (if Random.int 30 = 0 then "\\x" else "w");
           (if Random.int 30 = 0 then "\x01" else "v");
           (if Random.int 30 = 0 then "\\u12" else "u") ])
  done;
  Buffer.contents b

let gen_str () = "\"" ^ gen_str_body () ^ "\""

let rec gen_value depth =
  match Random.int (if depth > 2 then 6 else 9) with
  | 0 -> pick [ "null"; "true"; "false" ]
  | 1 | 2 -> gen_int ()
  | 3 -> gen_float ()
  | 4 | 5 -> gen_str ()
  | 6 -> "[" ^ ws () ^ String.concat ("," ^ ws ()) (List.init (Random.int 4) (fun _ -> gen_value (depth + 1))) ^ ws () ^ "]"
  | 7 -> gen_object (depth + 1) (List.init (Random.int 3) (fun _ -> (pick [ "a"; "x"; "b"; "é" ], gen_value (depth + 1))))
  | _ -> if Random.int 4 = 0 then gen_bad_number () else gen_int ()

and gen_object _depth members =
  "{" ^ ws ()
  ^ String.concat ("," ^ ws ()) (List.map (fun (k, v) -> "\"" ^ k ^ "\"" ^ ws () ^ ":" ^ ws () ^ v ^ ws ()) members)
  ^ "}"

let shuffle l = List.map snd (List.sort compare (List.map (fun x -> (Random.bits (), x)) l))

let gen_doc () =
  let wanted =
    [ ("a", if Random.int 6 = 0 then gen_value 1 else gen_int ());
      ("b", if Random.int 6 = 0 then gen_value 1 else gen_str ());
      ("c", if Random.int 6 = 0 then gen_value 1 else pick [ "true"; "false" ]) ]
  in
  let wanted = List.filter (fun _ -> Random.int 12 <> 0) wanted in
  let extra = List.init (Random.int 3) (fun _ -> (pick [ "d"; "é"; "a\\u0062"; "aa"; "a"; "nested" ], gen_value 1)) in
  let doc =
    match Random.int 20 with
    | 0 -> gen_value 0 (* not an object at all *)
    | _ -> ws () ^ gen_object 0 (shuffle (wanted @ extra)) ^ ws ()
  in
  (* sometimes mangle a byte *)
  if Random.int 8 = 0 && doc <> "" then begin
    let i = Random.int (String.length doc) in
    let c = pick [ ""; "{"; "}"; ","; ":"; "\""; "\\"; " "; "0"; "]" ] in
    String.sub doc 0 i ^ c ^ String.sub doc (i + 1) (String.length doc - i - 1)
  end
  else doc

let rec show_value = function
  | C.VInt z -> "i" ^ Big_int_Z.string_of_big_int z
  | C.VBool b -> if b then "b1" else "b0"
  | C.VStr s -> "s" ^ String.concat "" (List.init (String.length s) (fun i -> Printf.sprintf "%02x" (Char.code s.[i])))
  | C.VPair (a, b) -> "(" ^ show_value a ^ "," ^ show_value b ^ ")"
  | C.VNil -> "[]"
  | C.VCons _ as l ->
      let rec items = function C.VCons (h, t) -> show_value h :: items t | _ -> [] in
      "[" ^ String.concat "," (items l) ^ "]"
  | _ -> "?"

let show_values = function None -> "none" | Some vs -> String.concat " " (List.map show_value vs)

let python =
  {|import json, sys
FS = [("a", "int"), ("b", "str"), ("c", "bool")]
def no_const(x): raise ValueError(x)
def strings_ok(o):
    if isinstance(o, str): o.encode("utf-8")
    elif isinstance(o, list): [strings_ok(x) for x in o]
    elif isinstance(o, tuple):
        for k, v in o[1]: strings_ok(k); strings_ok(v)
def get(raw):
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "skip"
    try:
        o = json.loads(text, object_pairs_hook=lambda ps: ("obj", ps), parse_constant=no_const)
        strings_ok(o)
    except (ValueError, UnicodeEncodeError, RecursionError): return "none"
    if not (isinstance(o, tuple) and o[0] == "obj"): return "none"
    out = []
    for f, t in FS:
        vs = [v for k, v in o[1] if k == f]
        if len(vs) != 1: return "none"
        v = vs[0]
        if t == "int" and type(v) is int: out.append("i%d" % v)
        elif t == "str" and type(v) is str: out.append("s" + v.encode("utf-8").hex())
        elif t == "bool" and type(v) is bool: out.append("b1" if v else "b0")
        else: return "none"
    return " ".join(out)
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
    for line in f:
        out.write(get(bytes.fromhex(line.strip())) + "\n")
|}


(* Fields read by path (json_get_at): nested objects and arrays, a key that
   must be there exactly once, an index that must be in range. *)
let fs2 : (C.jpath * C.jshape) list =
  [ ([ C.JKey "o"; C.JKey "a" ], C.JScalar C.TInt);
    ([ C.JKey "arr"; C.JIdx 1 ], C.JScalar C.TStr);
    ([ C.JKey "o"; C.JKey "d"; C.JIdx 0; C.JKey "c" ], C.JScalar C.TBool) ]

(* List fields: [items] an array of objects read as (name, n) tuples, [tags]
   an array of strings; every element must read. *)
let fs3 : (C.jpath * C.jshape) list =
  [ ([ C.JKey "items" ], C.JList [ ([ C.JKey "name" ], C.TStr); ([ C.JKey "n" ], C.TInt) ]);
    ([ C.JKey "tags" ], C.JList [ ([], C.TStr) ]) ]

let gen_doc3 () =
  let item () =
    let name = if Random.int 8 = 0 then gen_value 2 else gen_str () in
    let n = if Random.int 8 = 0 then gen_value 2 else gen_int () in
    let ms = List.filter (fun _ -> Random.int 12 <> 0) [ ("name", name); ("n", n) ] @ (if Random.int 10 = 0 then [ ("n", "7") ] else []) in
    if Random.int 15 = 0 then gen_value 2 else gen_object 2 (shuffle ms)
  in
  let items = List.init (Random.int 4) (fun _ -> item ()) in
  let tags = List.init (Random.int 4) (fun _ -> if Random.int 8 = 0 then gen_value 2 else gen_str ()) in
  let arr l = "[" ^ ws () ^ String.concat ("," ^ ws ()) l ^ ws () ^ "]" in
  let top =
    shuffle
      (List.filter (fun _ -> Random.int 12 <> 0)
         [ ("items", if Random.int 12 = 0 then gen_value 1 else arr items); ("tags", if Random.int 12 = 0 then gen_value 1 else arr tags) ])
  in
  match Random.int 25 with 0 -> gen_value 0 | _ -> ws () ^ gen_object 0 top ^ ws ()

(* A parse step: the value at [args] is a string holding JSON (as a tool call's
   arguments come), read on into it. *)
let fs4 : (C.jpath * C.jshape) list = [ ([ C.JKey "args"; C.JParse; C.JKey "n" ], C.JScalar C.TInt) ]

let gen_doc4 () =
  let inner =
    match Random.int 6 with
    | 0 -> gen_value 1
    | 1 -> gen_object 2 [ ("n", gen_str ()) ]
    | 2 -> gen_object 2 [ ("m", gen_int ()) ]
    | _ -> gen_object 2 (shuffle ([ ("n", gen_int ()) ] @ if Random.int 6 = 0 then [ ("n", "1") ] else []))
  in
  (* the inner document as a JSON string (escaped), or, sometimes, not a string at all *)
  let quoted =
    if Random.int 8 = 0 then inner
    else
      let b = Buffer.create (String.length inner + 8) in
      Buffer.add_char b '"';
      String.iter
        (fun ch ->
          match ch with
          | '"' -> Buffer.add_string b "\\\""
          | '\\' -> Buffer.add_string b "\\\\"
          | '\n' -> Buffer.add_string b "\\n"
          | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
          | c -> Buffer.add_char b c)
        inner;
      Buffer.add_char b '"';
      Buffer.contents b
  in
  match Random.int 25 with 0 -> gen_value 0 | _ -> ws () ^ gen_object 0 [ ("args", quoted) ] ^ ws ()

let python4 =
  {|import json, sys
def no_const(x): raise ValueError(x)
def strings_ok(o):
    if isinstance(o, str): o.encode("utf-8")
    elif isinstance(o, list): [strings_ok(x) for x in o]
    elif isinstance(o, tuple):
        for k, v in o[1]: strings_ok(k); strings_ok(v)
def key(o, k):
    if not (isinstance(o, tuple) and o[0] == "obj"): return None
    vs = [v for kk, v in o[1] if kk == k]
    return vs if len(vs) == 1 else None
def load(text):
    o = json.loads(text, object_pairs_hook=lambda ps: ("obj", ps), parse_constant=no_const)
    strings_ok(o)
    return o
def get(raw):
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "skip"
    try: o = load(text)
    except (ValueError, UnicodeEncodeError, RecursionError): return "none"
    args = key(o, "args")
    if args is None or type(args[0]) is not str: return "none"
    try: inner = load(args[0])
    except (ValueError, UnicodeEncodeError, RecursionError): return "none"
    n = key(inner, "n")
    if n is None or type(n[0]) is not int: return "none"
    return "i%d" % n[0]
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
    for line in f:
        out.write(get(bytes.fromhex(line.strip())) + "\n")
|}

let python3 =
  {|import json, sys
def no_const(x): raise ValueError(x)
def strings_ok(o):
    if isinstance(o, str): o.encode("utf-8")
    elif isinstance(o, list): [strings_ok(x) for x in o]
    elif isinstance(o, tuple):
        for k, v in o[1]: strings_ok(k); strings_ok(v)
def key(o, k):
    if not (isinstance(o, tuple) and o[0] == "obj"): return None
    vs = [v for kk, v in o[1] if kk == k]
    return vs if len(vs) == 1 else None
def scalar(v, t):
    if t == "int" and type(v) is int: return "i%d" % v
    if t == "str" and type(v) is str: return "s" + v.encode("utf-8").hex()
    if t == "bool" and type(v) is bool: return "b1" if v else "b0"
    return None
def get(raw):
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "skip"
    try:
        o = json.loads(text, object_pairs_hook=lambda ps: ("obj", ps), parse_constant=no_const)
        strings_ok(o)
    except (ValueError, UnicodeEncodeError, RecursionError): return "none"
    if not (isinstance(o, tuple) and o[0] == "obj"): return "none"
    items = key(o, "items")
    if items is None or not isinstance(items[0], list): return "none"
    out_items = []
    for e in items[0]:
        name = key(e, "name"); n = key(e, "n")
        if name is None or n is None: return "none"
        a = scalar(name[0], "str"); b = scalar(n[0], "int")
        if a is None or b is None: return "none"
        out_items.append("(" + a + "," + b + ")")
    tags = key(o, "tags")
    if tags is None or not isinstance(tags[0], list): return "none"
    out_tags = []
    for e in tags[0]:
        a = scalar(e, "str")
        if a is None: return "none"
        out_tags.append(a)
    return "[" + ",".join(out_items) + "] [" + ",".join(out_tags) + "]"
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
    for line in f:
        out.write(get(bytes.fromhex(line.strip())) + "\n")
|}

let gen_doc2 () =
  let a = if Random.int 6 = 0 then gen_value 1 else gen_int () in
  let s1 = if Random.int 6 = 0 then gen_value 1 else gen_str () in
  let c = if Random.int 6 = 0 then gen_value 1 else pick [ "true"; "false" ] in
  let d_items = List.init (Random.int 3) (fun _ -> gen_object 2 (shuffle [ ("c", c); ("x", gen_int ()) ])) in
  let arr = List.filter (fun _ -> Random.int 8 <> 0) [ gen_int (); s1; gen_value 2 ] in
  let o_members =
    shuffle
      (List.filter (fun _ -> Random.int 10 <> 0)
         [ ("a", a); ("d", "[" ^ ws () ^ String.concat ("," ^ ws ()) d_items ^ "]"); ("z", gen_value 2) ]
      @ if Random.int 10 = 0 then [ ("a", gen_int ()) ] else [])
  in
  let top =
    shuffle
      (List.filter (fun _ -> Random.int 12 <> 0)
         [ ("o", if Random.int 15 = 0 then gen_value 1 else gen_object 1 o_members);
           ("arr", if Random.int 15 = 0 then gen_value 1 else "[" ^ ws () ^ String.concat ("," ^ ws ()) arr ^ ws () ^ "]") ]
      @ if Random.int 10 = 0 then [ ("o", "1") ] else [])
  in
  match Random.int 25 with 0 -> gen_value 0 | _ -> ws () ^ gen_object 0 top ^ ws ()

let python2 =
  {|import json, sys
PATHS = [([("k", "o"), ("k", "a")], "int"), ([("k", "arr"), ("i", 1)], "str"), ([("k", "o"), ("k", "d"), ("i", 0), ("k", "c")], "bool")]
def no_const(x): raise ValueError(x)
def strings_ok(o):
    if isinstance(o, str): o.encode("utf-8")
    elif isinstance(o, list): [strings_ok(x) for x in o]
    elif isinstance(o, tuple):
        for k, v in o[1]: strings_ok(k); strings_ok(v)
def follow(o, path):
    for kind, x in path:
        if kind == "k":
            if not (isinstance(o, tuple) and o[0] == "obj"): return None
            vs = [v for k, v in o[1] if k == x]
            if len(vs) != 1: return None
            o = vs[0]
        else:
            if not isinstance(o, list) or x >= len(o): return None
            o = o[x]
    return [o]
def get(raw):
    try: text = raw.decode("utf-8")
    except UnicodeDecodeError: return "skip"
    try:
        o = json.loads(text, object_pairs_hook=lambda ps: ("obj", ps), parse_constant=no_const)
        strings_ok(o)
    except (ValueError, UnicodeEncodeError, RecursionError): return "none"
    if not (isinstance(o, tuple) and o[0] == "obj"): return "none"
    out = []
    for path, t in PATHS:
        got = follow(o, path)
        if got is None: return "none"
        v = got[0]
        if t == "int" and type(v) is int: out.append("i%d" % v)
        elif t == "str" and type(v) is str: out.append("s" + v.encode("utf-8").hex())
        elif t == "bool" and type(v) is bool: out.append("b1" if v else "b0")
        else: return "none"
    return " ".join(out)
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
    for line in f:
        out.write(get(bytes.fromhex(line.strip())) + "\n")
|}

(* runs [decode] on [docs] against the Python program [prog]; returns (some, none, skipped) *)
let against_python ~what prog docs decode =
  let dir = Filename.get_temp_dir_name () in
  let docs_file = Filename.temp_file ~temp_dir:dir "json_docs" ".txt" in
  let out_file = Filename.temp_file ~temp_dir:dir "json_out" ".txt" in
  let py_file = Filename.temp_file ~temp_dir:dir "json_ref" ".py" in
  Out_channel.with_open_bin py_file (fun oc -> output_string oc prog);
  Out_channel.with_open_bin docs_file (fun oc ->
      List.iter
        (fun d ->
          String.iter (fun c -> Printf.fprintf oc "%02x" (Char.code c)) d;
          output_char oc '\n')
        docs);
  if Sys.command (Printf.sprintf "python3 %s %s %s" (Filename.quote py_file) (Filename.quote docs_file) (Filename.quote out_file)) <> 0
  then begin
    print_endline "json: the Python reference failed";
    exit 1
  end;
  let want = In_channel.with_open_bin out_file In_channel.input_all |> String.split_on_char '\n' in
  let some = ref 0 and none = ref 0 and skipped = ref 0 in
  List.iteri
    (fun i d ->
      match List.nth want i with
      | "skip" -> incr skipped
      | w ->
          let got = show_values (decode d) in
          if got = "none" then incr none else incr some;
          if got <> w then begin
            Printf.printf "json (%s): disagrees with Python on %S:\n  decoder %s\n  python  %s\n" what d got w;
            exit 1
          end)
    docs;
  List.iter Sys.remove [ docs_file; out_file; py_file ];
  (!some, !none, !skipped)

let () =
  Random.init 2026;
  (* the canonical encoding of random records decodes to them (json_get_enc, proved) *)
  for _ = 1 to 2000 do
    let s = String.init (Random.int 12) (fun _ -> Char.chr (Random.int 256)) in
    let vs = [ C.VInt (Big_int_Z.big_int_of_int (Random.int 2000000 - 1000000)); C.VStr s; C.VBool (Random.bool ()) ] in
    if C.json_get fs (C.json_enc fs vs) <> Some vs then begin
      print_endline ("json: the encoding of a record does not decode to it: " ^ C.json_enc fs vs);
      exit 1
    end
  done;
  (* read by plain paths, the same records decode (json_get_at_flat, proved) *)
  let flat = List.map (fun (f, t) -> ([ C.JKey f ], C.JScalar t)) fs in
  for _ = 1 to 500 do
    let s = String.init (Random.int 12) (fun _ -> Char.chr (Random.int 256)) in
    let vs = [ C.VInt (Big_int_Z.big_int_of_int (Random.int 2000)); C.VStr s; C.VBool (Random.bool ()) ] in
    if C.json_get_at flat (C.json_enc fs vs) <> Some vs then begin
      print_endline ("json: a record read by plain paths is not the record: " ^ C.json_enc fs vs);
      exit 1
    end
  done;
  if Sys.command "command -v python3 > /dev/null" <> 0 then begin
    print_endline "json: python3 not found; only the encoding was checked";
    exit 0
  end;
  let docs = List.init 20000 (fun _ -> gen_doc ()) in
  let some, none, skipped = against_python ~what:"fields" python docs (C.json_get fs) in
  Printf.printf "json: agrees with Python's json on %d random documents (%d with the fields, %d without; %d not UTF-8, left out); 2000 encoded records decode\n"
    (List.length docs - skipped) some none skipped;
  let docs2 = List.init 20000 (fun _ -> gen_doc2 ()) in
  let some, none, skipped = against_python ~what:"paths" python2 docs2 (C.json_get_at fs2) in
  Printf.printf "json: fields read by path (o.a, arr[1], o.d[0].c) agree with Python on %d nested documents (%d with every field, %d without; %d not UTF-8, left out)\n"
    (List.length docs2 - skipped) some none skipped;
  let docs3 = List.init 20000 (fun _ -> gen_doc3 ()) in
  let some, none, skipped = against_python ~what:"lists" python3 docs3 (C.json_get_at fs3) in
  Printf.printf "json: list fields (items[] (name, n), tags[]) agree with Python on %d documents (%d with both lists, %d without; %d not UTF-8, left out)\n"
    (List.length docs3 - skipped) some none skipped;
  let docs4 = List.init 20000 (fun _ -> gen_doc4 ()) in
  let some, none, skipped = against_python ~what:"parse" python4 docs4 (C.json_get_at fs4) in
  Printf.printf "json: a parse step (args(json).n) agrees with Python on %d documents (%d with the field, %d without; %d not UTF-8, left out)\n"
    (List.length docs4 - skipped) some none skipped
