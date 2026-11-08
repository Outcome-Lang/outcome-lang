(* Parts of a page (part name(x: T) { ... }, used as <name x={...}/>) and
   {with}: a page written with them draws what the same page written out by
   hand draws; a part's variables are its own, even when the page uses the
   same names; parts use parts; and the mistakes are compile errors. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("parts: " ^ m); exit 1) fmt

let has s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let compile what text = try Elab.compile ~file:"p.ol" text with Ast.Error (pos, m) -> fail "%s: %s: %s" what (Ast.show_pos pos) m

let rejected what text needle =
  match Elab.compile ~file:"p.ol" text with
  | _ -> fail "%s: compiles" what
  | exception Ast.Error (_, m) -> if not (has m needle) then fail "%s: the error does not say %S:\n%s" what needle m

(* the page's facts after one tick *)
let page what text =
  let p = compile what text in
  match C.tick 1_000_000 p.Elab.prog p.Elab.init (C.add_facts [ (Lexer.intern "ev", [ C.VInt (Zint.z_of_int 1) ]) ] []) with
  | Some (_, out) ->
      List.sort compare
        (List.filter (fun (r, _) -> List.mem r [ Lexer.intern "node"; Lexer.intern "attr"; Lexer.intern "text" ]) out)
  | None -> fail "%s: the tick did not finish" what

let same what a b = if page (what ^ " (parts)") a <> page (what ^ " (by hand)") b then fail "%s: the pages differ" what

let base =
  {|input ev(rid: int)
state lst(id: int, name: str) { key id. }
state item(id: int, list: int, t: str, k: int) { key id. }
init lst(1, "home"). init lst(2, "work").
init item(1, 1, "milk", 2). init item(2, 1, "eggs", 1). init item(3, 2, "mail", 3).
state current(id: int) { key (). }
init current(2).
|}

let () =
  (* a part used for each list, with a part inside it; its variables (k, t)
     are the page's names too *)
  same "lists"
    (base
    ^ {|part item-row(i: int) {
  {for item(i, _, t, k)}
    <li #row[i] class={if k > 1 then "many" else "one"}>{t} ({show(k)})</li>
  {/for}
}
part list-box(l: int) {
  <section #box[l]>
    {for lst(l, k)}<h2 #title[l]>{k}</h2>{/for}
    <ul #rows[l]>
      {for item(i, l, _, _)}<item-row i={i}/>{/for}
    </ul>
  </section>
}
page {
  <main #main>
    {for lst(k, t)}<list-box l={k}/>{/for}
    {with current(c), lst(c, t)}<p #current class="cur">{t}</p>{/with}
  </main>
}
|})
    (base
    ^ {|page {
  <main #main>
    {for lst(l, _)}
      <section #box[l]>
        {for lst(l, k)}<h2 #title[l]>{k}</h2>{/for}
        <ul #rows[l]>
          {for item(i, l, _, _)}
            {for item(i, _, t, k)}
              <li #row[i] class={if k > 1 then "many" else "one"}>{t} ({show(k)})</li>
            {/for}
          {/for}
        </ul>
      </section>
    {/for}
    {for current(c), lst(c, t)}<p #current[0] class="cur">{t}</p>{/for}
  </main>
}
|});
  print_endline "parts: a page with parts (one inside another) draws what the page written out draws";
  (* a {with} that can match twice: two elements for one key *)
  rejected "a {with} over every lst"
    (base ^ {|page { <main #main>{with lst(l, t)}<p #name>{t}</p>{/with}</main> }
|})
    "key";
  rejected "an unknown part" (base ^ {|page { <main #main><no-such/></main> }
|}) "no part <no-such>";
  rejected "a part that uses itself"
    (base ^ {|part a-b(i: int) { <b-a i={i}/> }
part b-a(i: int) { <a-b i={i}/> }
page { <main #main><a-b i={1}/></main> }
|})
    "uses itself";
  rejected "a missing parameter" (base ^ {|part a-b(i: int, j: int) { <p #x[i]>{show(j)}</p> }
page { <main #main><a-b i={1}/></main> }
|}) "needs its parameter j";
  rejected "an unknown parameter" (base ^ {|part a-b(i: int) { <p #x[i]>x</p> }
page { <main #main><a-b i={1} z={2}/></main> }
|}) "has no parameter z";
  rejected "contents in a part's tag" (base ^ {|part a-b(i: int) { <p #x[i]>x</p> }
page { <main #main><a-b i={1}>text</a-b></main> }
|}) "takes its parameters";
  rejected "a part named like an HTML tag" (base ^ {|part box(i: int) { <p #x[i]>x</p> }
page { <main #main></main> }
|}) "has a - in it";
  rejected "two parts with one name" (base ^ {|part a-b(i: int) { <p #x[i]>x</p> }
part a-b(i: int) { <p #y[i]>y</p> }
page { <main #main><a-b i={1}/></main> }
|}) "already a part";
  (* with a widget, a tag with a - that names no part is one of its custom elements *)
  ignore
    (compile "a widget's element beside a part"
       (base ^ {|widget "w.js".
part a-b(i: int) { <p #x[i]>x</p> }
page { <main #main><a-b i={1}/><w-canvas #c data-n="1"></w-canvas></main> }
|}));
  print_endline "parts: a {with} that can match twice, unknown parts, recursion, wrong parameters, contents and plain names are compile errors"
