(* Server pages: repeated imported-style parts, escaped values, native forms,
   and refusal of active markup. These exercise compiled OL, not canned output. *)
module C = Oc_core
let require b m = if not b then failwith m
let contains s t =
  let rec loop i = i + String.length t <= String.length s &&
    (String.sub s i (String.length t) = t || loop (i+1)) in loop 0
let src = {|
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, value: str)
output page_response(rid: int, status: int) { key rid. }
part ui-field(name: str, value: str) { <label>{name}<input name={name} value={value}></label> }
part ui-options(values: list<str>) {
  <select>{for (k, v) in enumerate(values)}<option #_[k]>{v}</option>{/for}</select>
}
page { <html><head><title>{"<unsafe>"}</title></head><body>
  <form method="post" action="/save">
    <ui-field name="first" value={"\" onfocus=\"bad"}/>
    <ui-field name="second" value="safe"/>
    <ui-options values={["one", "two"]}/><ui-options values={["three"]}/>
  </form>
  <dl><dt>{"Access <boundary>"}</dt><dd>{"tenant & principal"}</dd></dl>
</body></html> }
route GET "/" { page_response(rid, 200). }
otherwise { page_response(rid, 404). }
|}
let () =
  let p = Elab.compile ~file:"http-pages.ol" src in
  require (p.keys = [] && p.answers = []) "page keys/routes must prove";
  let z n = C.VInt (Big_int_Z.big_int_of_int n) in
  let input = ["tick", [z 1]; "request", [z 1; C.VStr "GET"; C.VStr "/"]] in
  let output = match C.tick 100000 p.prog p.init input with
    | Some (_, out) -> out | None -> failwith "page tick failed" in
  let html = Olc.Page_html.render ~sandbox:false output in
  List.iter (fun s -> require (contains html s) ("missing " ^ s))
    ["&lt;unsafe&gt;"; "&quot; onfocus=&quot;bad"; "name=\"first\"";
     "name=\"second\""; "<option>one</option>"; "<option>three</option>";
     "<dl><dt>Access &lt;boundary&gt;</dt><dd>tenant &amp; principal</dd></dl>"];
  require (Olc.Page_html.render ~sandbox:true output = html) "inert semantic page differs in sandbox";
  let malicious = ["node", [C.VStr "n"; z 0; C.VStr "root"; z 0; z 0; C.VStr "script"];
                   "text", [C.VStr "n"; z 0; C.VStr "alert(1)"]] in
  require (try ignore (Olc.Page_html.render ~sandbox:false malicious); false with Failure _ -> true)
    "inline script accepted";
  let bad_url = ["node", [C.VStr "n"; z 0; C.VStr "root"; z 0; z 0; C.VStr "a"];
                 "attr", [C.VStr "n"; z 0; C.VStr "href"; C.VStr "javascript:alert(1)"]] in
  require (try ignore (Olc.Page_html.render ~sandbox:true bad_url); false with Failure _ -> true)
    "active URL accepted";
  let global = {|
input request(rid: int, method: str, path: str)
input segment(rid: int, pos: int, value: str)
output response(rid: int, status: int, ctype: str, body: str) { key rid. }
answers request(rid) by response(rid) else response(rid, 404, "text/plain", "missing").
route GET "/" { response(rid, 200, "text/plain", "ok"). }
|} in
  let g = Elab.compile ~file:"global-http-pages.ol" global in
  require (g.keys = [] && g.answers = []) "global request outcome must prove";
  require (List.exists (fun s -> contains s "answers request") g.keys_report)
    "global request proof was dropped";
  require (not (List.exists (fun s -> contains s "answers unrouted") g.keys_report))
    "redundant route proof retained";
  print_endline "HTTP pages: parts, keys, escaping, native forms and active markup checks passed"
