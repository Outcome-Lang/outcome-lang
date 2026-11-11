(* Generate a closed, typed codec. No Obj/Marshal, dynamic constructors, closures
   or arbitrary OCaml values are accepted. Concrete types are followed from the
   compiler certificate schema; unsupported type forms stop the build. *)
open Parsetree
type shape = Named of string | Seq of shape | Opt of shape | Tup of shape list
           | Int | Bool | Text | Byte | Big
let rec lid = function Longident.Lident s -> s | Longident.Ldot (a,b) -> lid a ^ "." ^ b
  | _ -> failwith "applied module in certificate type"
let rec ty module_name t = match t.ptyp_desc with
  | Ptyp_constr (n, []) -> (match lid n.txt with
      | "int" -> Int | "bool" -> Bool | "string" -> Text | "char" -> Byte
      | "Big_int_Z.big_int" -> Big
      | n -> Named (if String.contains n '.' then n else module_name ^ "." ^ n))
  | Ptyp_constr ({txt = Longident.Lident "list"; _}, [a]) -> Seq (ty module_name a)
  | Ptyp_constr ({txt = Longident.Lident "option"; _}, [a]) -> Opt (ty module_name a)
  | Ptyp_tuple xs -> Tup (List.map (ty module_name) xs)
  | _ -> failwith "unsupported certificate type"
let rec show = function
  | Named n -> n | Int -> "int" | Bool -> "bool" | Text -> "string" | Byte -> "char"
  | Big -> "Big_int_Z.big_int" | Seq a -> "(" ^ show a ^ ") list"
  | Opt a -> "(" ^ show a ^ ") option"
  | Tup xs -> "(" ^ String.concat " * " (List.map show xs) ^ ")"
let () =
  let decls = Hashtbl.create 256 in
  let add module_name ts = List.iter (fun td ->
    if td.ptype_params <> [] then () else
    Hashtbl.add decls (module_name ^ "." ^ td.ptype_name.txt) (module_name,td)) ts in
  let ic = open_in Sys.argv.(1) in
  let core = Parse.interface (Lexing.from_channel ic) in close_in ic;
  List.iter (fun x -> match x.psig_desc with Psig_type (_,ts) -> add "Oc_core" ts | _ -> ()) core;
  let ic = open_in Sys.argv.(2) in
  let schema = Parse.implementation (Lexing.from_channel ic) in close_in ic;
  let roots = ref [] in
  List.iter (fun x -> match x.pstr_desc with Pstr_type (_,ts) ->
    add "Compiler_schema" ts;
    List.iter (fun td -> roots := !roots @ [td.ptype_name.txt]) ts | _ -> ()) schema;
  let ids = Hashtbl.create 256 and shapes = ref [] in
  let rec visit s = if not (Hashtbl.mem ids s) then (
    Hashtbl.add ids s (Hashtbl.length ids); shapes := !shapes @ [s];
    match s with
    | Seq a | Opt a -> visit a | Tup xs -> List.iter visit xs
    | Named n -> let mn,td = Hashtbl.find decls n in
        (match td.ptype_kind, td.ptype_manifest with
         | Ptype_variant cs, _ -> List.iter (fun c -> match c.pcd_args, c.pcd_res with
             | Pcstr_tuple ts, None -> List.iter (fun t -> visit (ty mn t)) ts
             | _ -> failwith "GADT/inline record certificate constructor") cs
         | Ptype_record fs, _ -> List.iter (fun f ->
             if f.pld_mutable = Asttypes.Mutable then failwith "mutable certificate field";
             visit (ty mn f.pld_type)) fs
         | Ptype_abstract, Some t -> visit (ty mn t)
         | _ -> failwith ("abstract certificate type " ^ n))
    | _ -> ()) in
  List.iter (fun r -> visit (Named ("Compiler_schema." ^ r))) !roots;
  let id s = Hashtbl.find ids s in
  let en s = Printf.sprintf "e%d" (id s) and de s = Printf.sprintf "d%d" (id s) in
  let oc = open_out Sys.argv.(3) in
  let out fmt = Printf.fprintf oc fmt in
  out "(* Generated typed DAG codec. No runtime-object deserialization. *)\nmodule D = Compiler_dag\n";
  (* Values are immutable. A physical memo avoids repeatedly comparing entire
     shared compiler states; canonical equality is established by D.intern on
     constructor tags and child IDs, never by this performance cache. *)
  List.iter (fun s -> out "module M%d = Hashtbl.Make(struct type t = %s let equal a b = a == b let hash x = Hashtbl.hash x end)\n"
    (id s) (show s)) !shapes;
  out "type encoder = { pool : D.t;\n";
  List.iter (fun s -> out " m%d : int M%d.t;\n" (id s) (id s)) !shapes;
  out "}\nlet encoder pool = {pool;\n";
  List.iter (fun s -> out "m%d = M%d.create 128;\n" (id s) (id s)) !shapes; out "}\n";
  let branches s = match s with
    | Named n -> let mn,td = Hashtbl.find decls n in (match td.ptype_kind,td.ptype_manifest with
        | Ptype_variant cs,_ -> List.map (fun c ->
            let ts = match c.pcd_args with Pcstr_tuple ts -> List.map (ty mn) ts | _ -> assert false in
            let vs = List.mapi (fun i _ -> "v" ^ string_of_int i) ts in
            let pat = mn ^ "." ^ c.pcd_name.txt ^
              (if vs = [] then "" else " (" ^ String.concat "," vs ^ ")") in
            c.pcd_name.txt, ts, vs, pat, pat) cs
        | Ptype_record fs,_ ->
            let ts = List.map (fun f -> ty mn f.pld_type) fs in
            let vs = List.mapi (fun i _ -> "v" ^ string_of_int i) fs in
            let record = "{" ^ String.concat ";" (List.map2 (fun f v -> mn ^ "." ^ f.pld_name.txt ^ "=" ^ v) fs vs) ^ "}" in
            ["record", ts, vs, record, record]
        | Ptype_abstract,Some _ -> [] | _ -> assert false)
    | Seq a -> ["nil",[],[],"[]","[]"; "cons",[a; s],["v0";"v1"],"v0::v1","v0::v1"]
    | Opt a -> ["none",[],[],"None","None"; "some",[a],["v0"],"Some v0","Some v0"]
    | Tup ts -> let vs = List.mapi (fun i _ -> "v" ^ string_of_int i) ts in
        let p = "(" ^ String.concat "," vs ^ ")" in ["tuple",ts,vs,p,p]
    | _ -> [] in
  let alias = function Named n -> let mn,td = Hashtbl.find decls n in
      (match td.ptype_kind,td.ptype_manifest with Ptype_abstract,Some t -> Some (ty mn t) | _ -> None)
    | _ -> None in
  List.iteri (fun i s ->
    out "%s %s e (x : %s) = match M%d.find_opt e.m%d x with Some i -> i | None -> let i =\n"
      (if i=0 then "let rec" else "and") (en s) (show s) (id s) (id s);
    (match alias s with Some a -> out "%s e x" (en a) | None ->
      let scalar = match s with
        | Int -> Some "D.nat_text x" | Bool -> Some "string_of_bool x" | Text -> Some "x"
        | Byte -> Some "String.make 1 x" | Big -> Some "Big_int_Z.string_of_big_int x" | _ -> None in
      match scalar with
      | Some value -> out "D.intern e.pool %S (%s) []" ("t" ^ string_of_int (id s)) value
      | None -> out "match x with\n";
          List.iter (fun (tag,ts,vs,pat,_) ->
            out "| %s -> D.intern e.pool %S \"\" [%s]\n" pat
              (Printf.sprintf "t%d/%s" (id s) tag)
              (String.concat ";" (List.map2 (fun t v -> en t ^ " e " ^ v) ts vs))) (branches s));
    out "\nin M%d.add e.m%d x i; i\n" (id s) (id s)) !shapes;
  out "type decoder = { enc : encoder;\n";
  List.iter (fun s -> out " c%d : (int, %s) Hashtbl.t;\n" (id s) (show s)) !shapes;
  out "}\nlet decoder pool = {enc = encoder pool;\n";
  List.iter (fun s -> out "c%d = Hashtbl.create 128;\n" (id s)) !shapes; out "}\n";
  List.iteri (fun i s ->
    out "%s %s d i : %s = match Hashtbl.find_opt d.c%d i with Some x -> x | None ->\nlet x =\n"
      (if i=0 then "let rec" else "and") (de s) (show s) (id s);
    (match alias s with Some a -> out "%s d i\n" (de a) | None ->
      out "let n = D.get d.enc.pool i in\n";
      let scalar = match s with
        | Int -> Some "D.parse_nat n.payload" | Bool -> Some "D.parse_bool n.payload" | Text -> Some "n.payload"
        | Byte -> Some "D.parse_byte n.payload" | Big -> Some "D.parse_big n.payload" | _ -> None in
      match scalar with
      | Some value -> out "if n.tag <> %S || n.refs <> [] then D.fail \"compiler value type mismatch\"; %s\n"
          ("t" ^ string_of_int (id s)) value
      | None -> out "if n.payload <> \"\" then D.fail \"compiler constructor payload\";\nmatch n.tag, n.refs with\n";
          List.iter (fun (tag,ts,vs,_,construct) ->
            let ids = List.map (fun v -> "i" ^ v) vs in
            out "| %S, [%s] ->\n" (Printf.sprintf "t%d/%s" (id s) tag) (String.concat ";" ids);
            List.iter2 (fun (t,v) iv -> out "let %s = %s d %s in\n" v (de t) iv) (List.combine ts vs) ids;
            out "%s\n" construct) (branches s);
          out "| _ -> D.fail \"compiler value type mismatch\"\n");
    out "in Hashtbl.add d.c%d i x; M%d.replace d.enc.m%d x i; x\n" (id s) (id s) (id s)) !shapes;
  out "let preload d = D.iter (fun i n -> match n.D.tag with\n";
  List.iter (fun s -> if alias s = None then (
    let tags = match branches s with [] -> ["t" ^ string_of_int (id s)]
      | bs -> List.map (fun (t,_,_,_,_) -> Printf.sprintf "t%d/%s" (id s) t) bs in
    out "| %s -> ignore (%s d i)\n" (String.concat " | " (List.map (Printf.sprintf "%S") tags)) (de s)
  )) !shapes;
  out "| _ -> D.fail \"unknown compiler node tag\") d.enc.pool\n";
  List.iter (fun r -> let s = Named ("Compiler_schema." ^ r) in
    out "let encode_%s = %s\nlet decode_%s = %s\n" r (en s) r (de s)) !roots;
  close_out oc
