(* Dev tools: the tick history, time travel, and "why is this fact here".

   Ticks are deterministic: a tick's facts are a function of the state before
   it and the event's input facts. So dev mode keeps, for each recent tick,
   only those two (immutable values, shared with the live state), and
   recomputes anything else on demand with the verified core: the derived
   facts, the next state, the outputs, and the rule instances that made any
   fact. None of this is trusted for correctness; it only shows things. *)

open Oc_core

type record = {
  n : int; (* tick number *)
  rid : int;
  what : string; (* the event, as the log shows it *)
  inputs : db;
  before : db; (* the state before the tick *)
  mutable result : string; (* "ok", or why the tick failed *)
}

let cap = 1000
let history : record Queue.t = Queue.create ()

let add r =
  Queue.add r history;
  if Queue.length history > cap then ignore (Queue.pop history)

let find n = Queue.fold (fun acc r -> if r.n = n then Some r else acc) None history

let fuel = 100_000

(* the tick's derived facts, next state and outputs, recomputed *)
let replay (p : Elab.program) (r : record) : (db * db * db) option =
  match run_strata fuel p.Elab.prog.strata (add_facts r.inputs r.before) with
  | Some d -> (
      match tick fuel p.Elab.prog r.before r.inputs with
      | Some (st', out) -> Some (d, st', out)
      | None -> Some (d, r.before, []))
  | None -> None

(* ---------- JSON ---------- *)

let json_str s =
  let b = Buffer.create (String.length s + 8) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let jlist f l = "[" ^ String.concat "," (List.map f l) ^ "]"
let jfact (f : fact) = json_str (Zint.show_fact f)

let role_of (p : Elab.program) r =
  match List.assoc_opt r p.Elab.rels with
  | Some ri -> (
      match ri.Elab.role with Ast.RInput -> "input" | Ast.RState -> "state" | Ast.RView -> "view" | Ast.ROutput -> "output")
  | None -> "platform"

(* ---------- why ---------- *)

let rule_text (p : Elab.program) (ru : rule) =
  match List.find_opt (fun ((x : rule), _) -> x == ru || x = ru) p.Elab.rules_at with
  | Some (_, pos) -> (pos.Ast.line, Option.value ~default:"" (Ast.span_of pos))
  | None -> (0, "")

(* The rule instances that make [f] from [d]: for each, the rule and the facts
   it read (with the [not]s that held). A fact of the next state is made by a
   next rule from the tick's facts; any other derived fact by a rule of the
   tick. *)
let why (p : Elab.program) (d : db) ~(next : bool) (f : fact) : (rule * string list) list =
  let rules = if next then p.Elab.prog.next_rules else List.concat p.Elab.prog.strata in
  List.concat_map
    (fun (ru : rule) ->
      if ru.head <> fst f || ru.ragg <> None then []
      else
        List.filter_map
          (fun env ->
            match eval_exprs env ru.head_args with
            | Some vs when (ru.head, vs) = f ->
                let shown =
                  List.filter_map
                    (function
                      | LPos (r, ps) -> (
                          match List.find_opt (matches env r ps) d with
                          | Some g -> Some (Zint.show_fact g)
                          | None -> None)
                      | LNeg (r, ps) ->
                          Some
                            ("no " ^ r ^ "("
                            ^ String.concat ", "
                                (List.map
                                   (function
                                     | PVar x -> (match List.assoc_opt x env with Some v -> Zint.show_value v | None -> "_")
                                     | PWild -> "_"
                                     | PConst c -> Zint.show_value c)
                                   ps)
                            ^ ")")
                      | _ -> None)
                    ru.body
                in
                Some (ru, shown)
            | _ -> None)
          (sols d ru))
    rules
  @
  (* an aggregate: name the rule, not every fact it counted *)
  List.filter_map
    (fun (ru : rule) -> if ru.head = fst f && ru.ragg <> None then Some (ru, [ "(an aggregate over the facts it reads)" ]) else None)
    rules

(* ---------- the API ---------- *)

let summary (p : Elab.program) (current : db) =
  let items = List.of_seq (Queue.to_seq history) in
  let rec go acc = function
    | [] -> List.rev acc
    | r :: rest ->
        let after = match rest with r' :: _ -> r'.before | [] -> current in
        let dels, adds = Storage.diff r.before after in
        ignore p;
        go
          (Printf.sprintf "{\"n\":%d,\"rid\":%d,\"what\":%s,\"result\":%s,\"adds\":%d,\"dels\":%d}" r.n r.rid (json_str r.what)
             (json_str r.result) (List.length adds) (List.length dels)
          :: acc)
          rest
  in
  jlist Fun.id (go [] items)

let group (p : Elab.program) (facts : db) =
  let rels = List.sort_uniq compare (List.map fst facts) in
  jlist
    (fun r ->
      Printf.sprintf "{\"rel\":%s,\"role\":%s,\"facts\":%s}" (json_str r) (json_str (role_of p r))
        (jlist jfact (List.filter (fun (x, _) -> x = r) facts)))
    rels

let detail (p : Elab.program) (r : record) =
  match replay p r with
  | None -> Printf.sprintf "{\"error\":%s}" (json_str "the tick did not reach a fixpoint")
  | Some (d, st', out) ->
      let dels, adds = Storage.diff r.before st' in
      let derived = List.filter (fun (x, _) -> match role_of p x with "view" -> true | _ -> false) d in
      Printf.sprintf "{\"n\":%d,\"what\":%s,\"result\":%s,\"inputs\":%s,\"added\":%s,\"removed\":%s,\"outputs\":%s,\"views\":%s}"
        r.n (json_str r.what) (json_str r.result) (group p r.inputs) (jlist jfact adds) (jlist jfact dels) (group p out)
        (group p derived)

(* why [text] (a fact as shown) holds in tick [r]: made by the tick's rules,
   or (a fact of the next state) by its next rules *)
let why_json (p : Elab.program) (r : record) (text : string) =
  match replay p r with
  | None -> "{\"error\":\"no fixpoint\"}"
  | Some (d, st', out) ->
      let find db = List.find_opt (fun f -> Zint.show_fact f = text) db in
      let answer next f =
        let made = why p d ~next f in
        Printf.sprintf "{\"fact\":%s,\"made\":%s}" (jfact f)
          (jlist
             (fun (ru, reads) ->
               let line, src = rule_text p ru in
               Printf.sprintf "{\"line\":%d,\"rule\":%s,\"reads\":%s}" line (json_str src) (jlist json_str reads))
             made)
      in
      (match find r.inputs with
       | Some f -> Printf.sprintf "{\"fact\":%s,\"input\":true}" (jfact f)
       | None -> (
           match find (List.filter (fun (x, _) -> role_of p x <> "state") (d @ out)) with
           | Some f -> answer false f
           | None -> (
               match find st' with
               | Some f -> answer true f
               | None -> (
                   match find r.before with
                   | Some f -> Printf.sprintf "{\"fact\":%s,\"before\":true}" (jfact f)
                   | None -> "{\"error\":\"no such fact in this tick\"}"))))

(* ---------- recording and replay ---------- *)

(* A recording: the state when it started, then every event. *)
type recording = { start : db; last_rid : int; events : (int * event) list }

let recorder : (out_channel * string) option ref = ref None

(* A recording file: [recording_magic], then records of the proved codec
   (Cdio.output_record): first the starting state and the last tick id,
   then one per event (its tick id and the event). Facts and events are
   decoded by the extracted, proved decoders (Codec.db_cd, Codec.event_cd). *)
let recording_magic = "ol recording 3\n"

(* a recording holds whole states: allow large records, never more than the file *)
let record_limit = 1 lsl 30

let start_recording path (state : db) last_rid =
  (* it holds the state, and every request with its form fields and cookies:
     only this user reads a file made here *)
  let oc = open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 path in
  output_string oc recording_magic;
  Cdio.output_record oc (Cdio.node 0 [ db_to_cd state; Cdio.int last_rid ]);
  flush oc;
  recorder := Some (oc, path)

let record_event rid (ev : event) =
  match !recorder with
  | Some (oc, _) ->
      Cdio.output_record oc (Cdio.node 0 [ Cdio.int rid; event_to_cd ev ]);
      flush oc
  | None -> ()

let load_recording path : recording =
  let ic = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in_noerr ic) (fun () ->
      let n = String.length recording_magic in
      let head = try really_input_string ic n with End_of_file -> "" in
      if head <> recording_magic then
        failwith (path ^ " is not a recording of this version of ol (record it again)");
      try
        let start, last_rid =
          match Cdio.input_record ~limit:record_limit ic with
          | Some t -> (match Cdio.get_node 0 t with
              | [ s; r ] -> (Cdio.proved "facts" db_of_cd s, Cdio.get_int r)
              | _ -> Cdio.bad "a recording starts with a state and a tick id")
          | None -> Cdio.bad "an empty recording"
        in
        (* a recording cut short (the server stopped while writing) ends at its last whole event *)
        let rec events acc =
          match Cdio.input_record ~limit:record_limit ic with
          | Some t -> (match Cdio.get_node 0 t with
              | [ rid; ev ] -> events ((Cdio.get_int rid, Cdio.proved "an event" event_of_cd ev) :: acc)
              | _ -> Cdio.bad "a recorded event is a tick id and an event")
          | None -> List.rev acc
        in
        { start; last_rid; events = events [] }
      with Cdio.Bad msg -> failwith (path ^ ": " ^ msg))

(* ---------- the page ---------- *)

let page =
  {|<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>ol ticks</title><style>
:root{--bg:#fbfbfa;--ink:#1d1d1f;--muted:#6b6b70;--line:#e3e3e0;--pick:#eef3ff;--add:#1a7f37;--del:#cf222e;--accent:#3b5bdb}
@media (prefers-color-scheme:dark){:root{--bg:#141416;--ink:#e8e8ea;--muted:#9a9aa0;--line:#2c2c30;--pick:#1d2540;--add:#3fb950;--del:#f85149;--accent:#8ca0ff}}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--ink);font:13px/1.45 ui-monospace,SFMono-Regular,Menlo,monospace}
header{padding:10px 16px;border-bottom:1px solid var(--line);display:flex;gap:12px;align-items:baseline}
header b{font-size:15px}header span{color:var(--muted)}
main{display:grid;grid-template-columns:minmax(260px,34%) 1fr;height:calc(100vh - 44px)}
@media (max-width:760px){main{grid-template-columns:1fr;height:auto}#list{max-height:40vh}}
#list{overflow:auto;border-right:1px solid var(--line)}
.t{padding:6px 12px;border-bottom:1px solid var(--line);cursor:pointer;display:flex;gap:8px}
.t:hover,.t.on{background:var(--pick)}.t .n{color:var(--muted);min-width:4ch}.t .w{flex:1;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.t .d{color:var(--muted)}.t.bad .w{color:var(--del)}
#detail{overflow:auto;padding:12px 16px}
h3{font-size:12px;letter-spacing:.08em;text-transform:uppercase;color:var(--muted);margin:16px 0 6px}
.f{cursor:pointer;padding:1px 4px;display:block}.f:hover{background:var(--pick)}
.add{color:var(--add)}.del{color:var(--del)}.rel{color:var(--muted);margin-top:6px}
button{font:inherit;padding:4px 10px;border:1px solid var(--line);background:transparent;color:var(--ink);cursor:pointer}
#why{border:1px solid var(--line);padding:8px 10px;margin-top:10px}#why .r{color:var(--accent);white-space:pre-wrap}
</style></head><body><header><b>ol ticks</b><span id="sum"></span><label style="margin-left:auto;color:var(--muted)"><input type="checkbox" id="idle"> idle ticks</label></header>
<main><div id="list"></div><div id="detail"><p style="color:var(--muted)">Pick a tick.</p></div></main>
<script>
"use strict";
let cur=null,idle=false;const rows=new Map();
const el=(t,c,txt)=>{const e=document.createElement(t);if(c)e.className=c;if(txt!=null)e.textContent=txt;return e};
// a clock tick that changed nothing is idle: hidden unless asked for
const isIdle=t=>t.what==="clock"&&t.adds+t.dels===0&&t.result==="ok";
async function load(){const ticks=await (await fetch("/_ol/ticks")).json();
  const shown=ticks.filter(t=>idle||!isIdle(t));
  document.getElementById("sum").textContent=ticks.length+" recent ticks"+(idle?"":", "+(ticks.length-shown.length)+" idle clock ticks hidden");
  const list=document.getElementById("list");const keep=new Set(shown.map(t=>t.n));
  for(const [n,d] of rows)if(!keep.has(n)){d.remove();rows.delete(n)}
  for(const t of shown){let d=rows.get(t.n);
    if(!d){d=el("div","t"+(t.result==="ok"?"":" bad"));d.append(el("span","n",t.n),el("span","w",t.what),el("span","d",""));d.onclick=()=>show(t.n);rows.set(t.n,d)}
    d.lastChild.textContent="+"+t.adds+" -"+t.dels;d.classList.toggle("on",cur===t.n);list.prepend(d)}}
function facts(box,title,groups,cls){if(!groups.length)return;box.append(el("h3",null,title));
  for(const g of groups){box.append(el("div","rel",g.rel+" ("+g.role+")"));for(const f of g.facts){const s=el("span","f "+(cls||""),f);s.onclick=()=>why(f);box.append(s)}}}
function flat(box,title,list,cls){if(!list.length)return;box.append(el("h3",null,title));for(const f of list){const s=el("span","f "+cls,(cls==="add"?"+ ":"- ")+f);s.onclick=()=>why(f);box.append(s)}}
async function show(n){cur=n;const t=await (await fetch("/_ol/tick?n="+n)).json();const box=document.getElementById("detail");box.textContent="";
  if(t.error){box.append(el("p",null,t.error));return}
  box.append(el("div",null,"tick "+t.n+": "+t.what),el("div",t.result==="ok"?"":"del",t.result));
  const b=el("button",null,"Go back to the state before this tick");b.onclick=async()=>{if(!confirm("Replace the live state with the state before tick "+n+"?"))return;
    const r=await fetch("/_ol/restore?n="+n,{method:"POST",headers:{"X-OL-Devtools":"1"}});alert(await r.text());load()};box.append(el("div"),b);
  box.append(Object.assign(el("div"),{id:"why"}));document.getElementById("why").style.display="none";
  facts(box,"inputs",t.inputs);flat(box,"state added",t.added,"add");flat(box,"state removed",t.removed,"del");facts(box,"outputs",t.outputs);facts(box,"views",t.views);load()}
async function why(f){const w=await (await fetch("/_ol/why?n="+cur+"&fact="+encodeURIComponent(f))).json();const box=document.getElementById("why");box.style.display="";box.textContent="";
  box.append(el("div",null,"why "+(w.fact||f)));
  if(w.input)box.append(el("div","rel","an input of this tick's event"));
  else if(w.before)box.append(el("div","rel","in the state before this tick"));
  else if(w.error)box.append(el("div","del",w.error));
  else if(!w.made.length)box.append(el("div","rel","no rule instance makes it (an initial fact, or kept from before)"));
  else for(const m of w.made){box.append(el("div","r","line "+m.line+": "+m.rule));for(const r of m.reads){const s=el("span","f","  "+r);if(!r.startsWith("no ")&&!r.startsWith("("))s.onclick=()=>why(r);box.append(s)}}
  box.scrollIntoView({block:"nearest"})}
document.getElementById("idle").onchange=e=>{idle=e.target.checked;load()};
load();setInterval(load,2000);
</script></body></html>|}
