module C = Oc_core
let require message yes = if not yes then failwith message
let vi n = C.VInt (Z.of_int n)
let decl name role = { C.rname = name; rcols = [ C.TInt ]; rrole = role }
let rule head body = C.mkRule head [] C.Now body
let pos name = C.LPos (name, [])
let neg name = C.LNeg (name, [])
let program extra rules = {
  C.decls = List.map (fun n -> decl n C.Output) Page_cache.relations @
    [ decl "state" C.State; decl "helper" C.Derived; decl "other" C.Derived ] @ extra;
  strata = [ rules ]; next_rules = [];
}
let p = program [] [ rule "text" [pos "helper"]; rule "helper" [pos "state"] ]
let state = [ "state", [vi 1] ]
let out = [ "text", [C.VStr "title"; vi 0; C.VStr "Music"] ]
let () =
  require "pure-state dependency chain" (Page_cache.state_only p);
  let clock = program [decl "now" C.Input]
    [rule "text" [pos "helper"]; rule "helper" [neg "other"]; rule "other" [pos "now"]] in
  require "clock through negation invalidates derivation reuse" (not (Page_cache.state_only clock));
  List.iter (fun input ->
    require (input ^ " is a page dependency")
      (not (Page_cache.state_only (program [decl input C.Input] [rule "attr" [pos input]]))))
    ["tick"; "viewer"; "host"; "tz"; "random"];
  let next_clock = { p with C.next_rules = [ { (rule "state" [pos "now"]) with C.rwhen = C.Next } ];
    decls = decl "now" C.Input :: p.C.decls } in
  require "next-state clock does not change the current page" (Page_cache.state_only next_clock);
  require "cycles terminate conservatively" (not (Page_cache.state_only (program [decl "now" C.Input]
    [rule "text" [pos "helper"]; rule "helper" [pos "other"]; rule "other" [pos "helper"; pos "now"]])));
  let cache = Page_cache.create () and evaluations = ref 0 in
  let compute () = incr evaluations; Some (out @ ["effect", [vi !evaluations]]) in
  let resolve prog state = Page_cache.resolve cache ~prog ~state ~compute in
  require "first page" (resolve p state = Some out);
  for _ = 1 to 100 do ignore (resolve p (List.map (fun (r, vs) -> (r, List.map Fun.id vs)) state)) done;
  require "100 identical-state ticks never derive the page again" (!evaluations = 1);
  ignore (resolve p ["state", [vi 2]]);
  require "state change derives page" (!evaluations = 2);
  let reloaded = { p with C.strata = List.map Fun.id p.C.strata } in
  ignore (resolve reloaded ["state", [vi 2]]);
  require "program reload invalidates cache" (!evaluations = 3);
  Page_cache.clear cache;
  ignore (resolve reloaded ["state", [vi 2]]);
  require "new document invalidates cache" (!evaluations = 4);
  ignore (resolve clock state); ignore (resolve clock state);
  require "clock page always reevaluates" (!evaluations = 6);
  let separate_window = Page_cache.create () in
  ignore (Page_cache.resolve separate_window ~prog:p ~state ~compute);
  require "windows do not share derivation caches" (!evaluations = 7);
  ignore (resolve p state);
  ignore (Page_cache.resolve ~check:true cache ~prog:p ~state ~compute);
  require "audit mode actually recomputes cache hits" (!evaluations = 9);
  let caught = try
    ignore (Page_cache.resolve ~check:true cache ~prog:p ~state ~compute:(fun () -> Some [])); false
    with Failure _ -> true in
  require "audit mode rejects a changed page on a cache hit" caught;
  ignore (Page_cache.resolve cache ~prog:p ~state:[] ~compute:(fun () -> None));
  ignore (resolve p state);
  require "failed evaluation does not poison the cache" (!evaluations = 10);
  print_endline "Page cache: dependency, no-op, reload, window and audit invariants passed"
