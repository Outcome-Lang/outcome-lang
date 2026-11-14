(* Typed tags of a page (<Row gap=8>, <Label color=muted>, <List row-height=44>:
   runtime/lang/uitags.ml): a page written with them draws what the page
   written out as HTML elements with those styles draws; a computed value
   picks its style on every tick; and an unknown tag, an unknown attribute and
   a value of the wrong type are compile errors. *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun m -> print_endline ("ui: " ^ m); exit 1) fmt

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

let same what a b = if page (what ^ " (typed)") a <> page (what ^ " (by hand)") b then fail "%s: the pages differ" what

let base =
  {|input ev(rid: int)
state item(id: int, t: str, k: int, st: str) { key id. }
init item(1, "milk", 2, "ok"). init item(2, "eggs", 14, "late"). init item(3, "mail", 3, "gone").
fn shade(st: str) = if st == "ok" then "ok" else if st == "late" then "warn" else "muted".
|}

let () =
  (* every kind of attribute: pixels, words, colours, flags, texts, a click, a
     list's rows, and values computed from the facts (a number, a colour
     through a function, a bool) *)
  same "a list of rows"
    (base
    ^ {|part item-row(i: int) {
  {with item(i, t, k, st)}
    <Row #row[i] gap=8 pad=6 align=center click>
      <Dot #dot[i] color={shade(st)}/>
      <Column #col[i] grow=1>
        <Label #name[i] weight=bold truncate>{t}</Label>
        <Label #n[i] tone=muted size=12>{show(k)} left</Label>
      </Column>
      <Box #bar[i] width={k * 4} height=4 bg=accent radius=2/>
      <Button #del[i] kind=plain label="Delete" disabled={k > 10}>x</Button>
    </Row>
  {/with}
}
page {
  <Column #main height=fill bg=#F3f4f6>
    <Form #new row gap=8 pad-x=12>
      <Field #title name="title" placeholder="What?" max-length=200 grow=1>
      <Button #add kind=primary submit>Add</Button>
    </Form>
    <Divider #line/>
    <List #rows row-height=44 grow=1>
      {for item(i, _, _, _)}<item-row i={i}/>{/for}
    </List>
  </Column>
}
|})
    (base
    ^ {|page {
  <div #main style="display:flex;flex-direction:column;min-width:0;height:100%;background:#f3f4f6">
    <form #new style="display:flex;flex-direction:column;margin:0;min-width:0;flex-direction:row;gap:8px;padding-left:12px;padding-right:12px">
      <input #title name="title" placeholder="What?" maxlength="200" style="font:inherit;min-width:0;flex-grow:1">
      <button #add type="submit" style="font:inherit;background:var(--ol-accent,#2563eb);color:var(--ol-on-accent,#ffffff);border:1px solid transparent;border-radius:6px;padding:4px 10px;cursor:pointer">Add</button>
    </form>
    <div #line style="flex:none;align-self:stretch;height:1px;background:var(--ol-line,#d1d5db)"></div>
    <div #rows style="display:flex;flex-direction:column;overflow-x:hidden;overflow-y:auto;min-height:0;min-width:0;flex-grow:1">
      {for item(i, t, k, st)}
        <div #row[i] data-click style="display:flex;flex-direction:row;min-width:0;flex:none;height:44px;overflow:hidden;content-visibility:auto;contain-intrinsic-size:auto 44px;gap:8px;padding:6px;align-items:center;cursor:pointer">
          <span #dot[i] style={"display:inline-block;flex:none;width:8px;height:8px;border-radius:50%;background:currentColor;" ++ (if st == "ok" then "color:var(--ol-ok,#16a34a)" else if st == "late" then "color:var(--ol-warn,#d97706)" else "color:var(--ol-muted,#6b7280)")}></span>
          <div #col[i] style="display:flex;flex-direction:column;min-width:0;flex-grow:1">
            <span #name[i] style="font-weight:700;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;min-width:0">{t}</span>
            <span #n[i] style="color:var(--ol-muted,#6b7280);font-size:12px">{show(k)} left</span>
          </div>
          <div #bar[i] style={"min-width:0;width:" ++ show(k * 4) ++ "px;height:4px;background:var(--ol-accent,#2563eb);border-radius:2px"}></div>
          <button #del[i] type="button" aria-label="Delete" disabled={if k > 10 then "true" else "false"} style="font:inherit;background:none;border:none;padding:0;color:inherit;text-align:inherit;cursor:pointer">x</button>
        </div>
      {/for}
    </div>
  </div>
}
|});
  print_endline "ui: a page of typed tags draws what the page written out with their styles draws";
  (* a computed word that is none of the attribute's has no style: nothing the
     program computes is written into the style *)
  let styles text =
    List.filter_map
      (function _, [ C.VStr "r"; _; C.VStr "style"; C.VStr v ] -> Some v | _ -> None)
      (page "a computed word" text)
  in
  (match styles (base ^ {|page { {for item(1, w, _, _)}<Row #r[1] align={w}><Label #l[1]>x</Label></Row>{/for} }
|}) with
   | [ v ] -> if has v "milk" || has v "align-items" then fail "a word that is not the attribute's reached the style: %s" v
   | l -> fail "expected one style, found %d" (List.length l));
  (match styles (base ^ {|page { {for item(1, _, _, w)}<Row #r[1] align={if w == "ok" then "center" else "end"}><Label #l[1]>x</Label></Row>{/for} }
|}) with
   | [ v ] -> if not (has v "align-items:center") then fail "the computed word's style is missing: %s" v
   | l -> fail "expected one style, found %d" (List.length l));
  print_endline "ui: a computed word picks its style from the table, and any other word picks none";
  let pg body = base ^ "page { " ^ body ^ " }\n" in
  rejected "an unknown typed tag" (pg {|<Colum #a></Colum>|}) "did you mean Column?";
  rejected "an unknown attribute" (pg {|<Row #a gab=8></Row>|}) "did you mean gap?";
  rejected "a number that is not one" (pg {|<Row #a gap=wide></Row>|}) "whole number";
  rejected "a word that is not the attribute's" (pg {|<Row #a align=middle></Row>|}) "is one of start, center, end";
  rejected "a computed word that is not the attribute's"
    (pg {|{for item(i, _, k, _)}<Row #a[i] align={if k > 2 then "center" else "middle"}></Row>{/for}|})
    "not \"middle\"";
  rejected "a function's word that is not a colour"
    (base ^ {|fn tint(k: int) = if k > 2 then "accent" else "pink".
page { {for item(i, _, k, _)}<Label #a[i] color={tint(k)}>x</Label>{/for} }
|})
    "not \"pink\"";
  rejected "a colour that is not one" (pg {|<Label #a color=#12>x</Label>|}) "is a colour";
  rejected "a text where a number goes" (pg {|{for item(i, t, _, _)}<Row #a[i] gap={t}></Row>{/for}|}) "int";
  rejected "a flag with a value" (pg {|<Label #a truncate="yes">x</Label>|}) "takes no value";
  rejected "an attribute twice" (pg {|<Row #a gap=8 gap=4></Row>|}) "twice";
  rejected "text in a container" (pg {|<Row #a>hello</Row>|}) "put the text in a <Label>";
  (* like <input>, a typed tag with nothing inside it needs no closing tag and has none *)
  rejected "a closed spacer" (pg {|<Row #a><Spacer #s></Spacer></Row>|}) "does not close anything";
  rejected "an image without its text" (pg {|<Image #a src="/a.png"/>|}) "needs alt";
  rejected "an HTML row of a list" (pg {|<List #a row-height=20><p #b>x</p></List>|}) "put <p> in a <Box>";
  rejected "a computed row height" (pg {|{for item(i, _, k, _)}<List #a[i] row-height={k}></List>{/for}|}) "written out";
  (* an HTML element keeps its attributes, now also with bare values *)
  same "an HTML element" (pg {|<div #a class=box data-n=3><Label #b>x</Label></div>|})
    (pg {|<div #a class="box" data-n="3"><span #b>x</span></div>|});
  print_endline "ui: unknown tags and attributes, wrong values, text in containers and loose rows are compile errors"
