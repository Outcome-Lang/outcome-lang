(* HTTP rendering of the same node/text/attr facts as ol-dom.js. No browser
   program or websocket is needed. Trusted renderer: escape every value, reject
   active markup and invalid graphs, and bound depth/output independently of OL. *)
open Oc_core

let escape s =
  let b = Buffer.create (String.length s) in
  String.iter (function '&' -> Buffer.add_string b "&amp;" | '<' -> Buffer.add_string b "&lt;"
    | '>' -> Buffer.add_string b "&gt;" | '"' -> Buffer.add_string b "&quot;"
    | '\'' -> Buffer.add_string b "&#39;" | c -> Buffer.add_char b c) s;
  Buffer.contents b

let local s = String.length s > 0 && s.[0] = '/' &&
  not (String.contains s '\\') && not (String.exists (fun c -> Char.code c <= 32) s) &&
  (String.length s = 1 || s.[1] <> '/')

let render ~sandbox facts =
  let tags = String.split_on_char ' ' "html head body title meta link main aside nav header footer section article div span h1 h2 h3 h4 p a strong em small label input select option textarea button form pre code ul ol li dl dt dd table thead tbody tr th td img br hr details summary noscript script" in
  let voids = ["meta"; "link"; "input"; "img"; "br"; "hr"] in
  let nodes = Hashtbl.create 64 and children = Hashtbl.create 64 in
  let texts = Hashtbl.create 64 and attrs = Hashtbl.create 64 in
  let id k n = k, n in
  let fail () = failwith "invalid HTTP page graph" in
  let unique table k v = if Hashtbl.mem table k then fail () else Hashtbl.add table k v in
  List.iter (function
    | "node", [VStr k; VInt n; VStr p; VInt pn; VInt pos; VStr tag] ->
        if not (List.mem tag tags) then fail ();
        unique nodes (id k n) tag;
        let kids = Option.value ~default:[] (Hashtbl.find_opt children (id p pn)) in
        Hashtbl.replace children (id p pn) ((pos, id k n) :: kids)
    | "text", [VStr k; VInt n; VStr s] -> unique texts (id k n) s
    | "attr", [VStr k; VInt n; VStr a; VStr v] ->
        if a = "" || not (String.for_all (function 'a'..'z' | '0'..'9' | '-' | '_' -> true | _ -> false) a)
           || String.starts_with ~prefix:"on" a || List.mem a ["style"; "srcdoc"] then fail ();
        let xs = Option.value ~default:[] (Hashtbl.find_opt attrs (id k n)) in
        if List.mem_assoc a xs then fail ();
        Hashtbl.replace attrs (id k n) ((a,v)::xs)
    | _ -> ()) facts;
  if Hashtbl.length nodes > 20000 then fail ();
  Hashtbl.iter (fun k _ -> if not (Hashtbl.mem nodes k) then fail ()) texts;
  Hashtbl.iter (fun k _ -> if not (Hashtbl.mem nodes k) then fail ()) attrs;
  let b = Buffer.create 4096 and seen = Hashtbl.create 64 in
  let add s = if Buffer.length b + String.length s > 4 * 1024 * 1024 then fail (); Buffer.add_string b s in
  let rec tree depth key =
    if depth > 64 || Hashtbl.mem seen key then fail ();
    Hashtbl.add seen key ();
    let tag = Hashtbl.find nodes key in
    let attributes = Option.value ~default:[] (Hashtbl.find_opt attrs key) in
    let text = Option.value ~default:"" (Hashtbl.find_opt texts key) in
    if tag = "script" && (sandbox || text <> "" ||
       not (Option.fold ~none:false ~some:local (List.assoc_opt "src" attributes))) then fail ();
    List.iter (fun (a,v) ->
      if List.mem a ["href"; "src"; "action"; "formaction"; "poster"] then begin
        let trimmed = String.trim v in
        if String.contains trimmed ':' || String.contains trimmed '\\' ||
           String.starts_with ~prefix:"//" trimmed ||
           String.exists (fun c -> Char.code c < 32) trimmed then fail ()
      end) attributes;
    add ("<" ^ tag);
    List.iter (fun (a,v) -> add (" " ^ a ^ "=\"" ^ escape v ^ "\"")) (List.sort compare attributes);
    add ">";
    let kids = List.sort compare (Option.value ~default:[] (Hashtbl.find_opt children key)) in
    if List.mem tag voids then (if text <> "" || kids <> [] then fail ())
    else (add (escape text); List.iter (fun (_,k) -> tree (depth+1) k) kids; add ("</" ^ tag ^ ">"))
  in
  add "<!doctype html>";
  let roots = List.sort compare (Option.value ~default:[] (Hashtbl.find_opt children ("root", Big_int_Z.zero_big_int))) in
  List.iter (fun (_,k) -> tree 0 k) roots;
  if Hashtbl.length seen <> Hashtbl.length nodes then fail ();
  Buffer.contents b
