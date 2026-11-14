// The todo list's page, in typed tags.
//
// A tag that starts with a capital letter (<Row>, <Label>, <List>) is one of
// a closed set, and each of its attributes has a type: gap=12 is a number of
// pixels, align=center one of a few words, color=muted a colour by name. A
// misspelt tag or attribute, or a value of the wrong type, is a compile
// error. The compiler writes each as an HTML element with its style, so the
// page needs no stylesheet and no class names, and it is still node, text and
// attr facts with the same proved keys (examples/todo_live is this page in
// HTML).

// ---------- the protocol (checked against the server's at compile time) ----------

to server add(title: str).
to server toggle(id: int).
to server remove(id: int).
to server clear_done().

// The server's todos, kept exactly in sync (theories/Replica.v), and their
// key, which `ol check` makes sure the server proves.
shared todo(id: int, title: str, done: bool)
key todo(id).

// ---------- what the page lets a user do: proved for every run ----------

// Only a real title is ever sent, and only todos that exist are toggled or
// removed (whatever the page reports clicking).
always add(rid, t) => t != "" && len(t) <= 200.
always toggle(rid, id) => todo(id: id, ..).
always remove(rid, id) => todo(id: id, ..).

// Every todo is on the page. (The page's own keys are proved too: one element
// per name and key, one text per element, one value per attribute.)
answers todo(id) by node(key).

// ---------- the page ----------

// Count facts directly; no intermediate list is needed. The empty case
// still has no aggregate fact, and is rendered explicitly below.
view open_count(n: int)
open_count(count()) :- todo(done: false, ..).

// A row of the list: a mark, the title, and a button to remove it.
part todo-row(i: int, t: str, d: bool) {
  <Row #row[i] gap=12 pad-x=14 align=center>
    <Button #check[i] kind=plain label={if d then "Mark as open" else "Mark as done"}>
      <Dot #mark[i] size=14 color={if d then "accent" else "line"}/>
    </Button>
    <Label #title[i] grow=1 truncate color={if d then "muted" else "text"}>{t}</Label>
    <Button #del[i] kind=plain color=muted size=20 label="Delete">×</Button>
  </Row>
}

page {
  <Column gap=16 pad-x=16 height=fill>
    <Column>
      <Label size=44 weight=bold>todo</Label>
      <Label size=14 color=muted>typed tags, drawn from facts</Label>
    </Column>

    <Form #new row gap=8>
      <Field name="title" placeholder="What needs doing?" max-length=200 autocomplete=off grow=1 pad=10>
      <Button kind=primary weight=bold submit>Add</Button>
    </Form>

    <List row-height=44 grow=1 bg=surface border=line radius=12>
      {for todo(i, t, d)}
        <todo-row i={i} t={t} d={d}/>
      {/for}
    </List>

    <Row justify=between align=center pad-y=8>
      <Label size=14 color=muted>
        {for open_count(n)}{show(n)} open{/for}
        {for not open_count(_)}nothing open{/for}
      </Label>
      <Button #clear kind=plain size=14 color=muted>Clear done</Button>
    </Row>
  </Column>
}

// ---------- what the user does ----------

add(rid, t) :- submitted(rid, "new", 0), field(rid, "title", t), t != "", len(t) <= 200.
toggle(rid, i) :- click(rid, "check", i), todo(id: i, ..).
remove(rid, i) :- click(rid, "del", i), todo(id: i, ..).
clear_done(rid) :- click(rid, "clear", 0).
