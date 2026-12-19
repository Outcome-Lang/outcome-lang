# outcome-lang: a first app

Run a todo list, read its contracts, then add an operation that deliberately
breaks a proof. The complete program is [examples/todo/todo.ol](../examples/todo/todo.ol).
Continue with the [example learning path](../examples/README.md);
[docs/language.md](language.md) is the full reference.

## Run and check

Install `ol` natively on Linux, macOS, or Windows ([docs/install.md](install.md)),
then run from the repository root:

```sh
ol check examples/todo/todo.ol --strict
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Open `http://127.0.0.1:8787`. Add a todo, toggle it, then clear completed todos.
Press `Ctrl+C` for a clean shutdown; the SQLite database survives a restart.
`check` proves the declared properties and outcomes; `--strict` refuses
output/state outcomes left to runtime monitoring.
(If you prefer running via Docker instead of a native install, replace `ol`
with `bash ol.sh` and set `OL_DOCKER_FLAGS="-p 8787:8787"`.)

Every request is a **tick**: old state and input facts determine outputs and next
state. Rules describe facts that hold together. Moving a rule above another rule
does not make it happen earlier. A rule reads current state, not another rule's
next-state write.

## Start with the contracts

```ol
refine Title = str where value != "" && len(value) <= 200.

state todo(id: int, title: str, done: bool) {
  key id.
  always title != "" && len(title) <= 200.
  always next todo(id, title, _) || form(id, "title", title).
  keep.
  prefer delete.
  init (1, "Formalize the core calculus in Rocq", true).
  // The source includes three more initial todos.
}
```

`key id` means one todo per id. `always` constrains every stored title. `keep`
retains facts untouched by a mutation; `prefer delete` gives an explicit policy
if an update and a delete meet on one key.

`always next` relates each new todo to the tick that produced it: its title is
unchanged, or came from the form of the request whose id names that todo. This is
stronger than a length check. It prevents an operation from silently renaming an
existing todo.

These declarations are proved, including the initial facts. A refinement is a
type whose constructor requires its condition to hold; `.value` is the underlying
string. `len` measures bytes, independently of an HTML input's character limit.

## Put an endpoint's rules together

```ol
route POST "/add" form(title: Title) {
  // Retain the raw form witness for the across-tick provenance property.
  add todo(rid, title.value, false) :- form(rid, "title", title.value).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "a title is 1 to 200 bytes").
}
```

The route decodes the form before its normal rules apply. An absent, empty, or
oversized title reaches `bad:` instead. `rid` and `title` are bound in every
normal rule. `rid` names the request uniquely; `add` inserts only if that id is
absent. The explicit `form` match gives the provenance proof its original fact,
even though decoding has already validated the value.

Routes also declare that valid and malformed requests each get one reply. The
final `otherwise` block answers unmatched requests. Do not add a separate
`answers request(...)` declaration when routes already provide that coverage.

Path parameters work the same way:

```ol
route POST "/toggle/{id: int}" as toggling {
  update todo(id, title, !done) :- todo(id, title, done).
  redirect(rid, "/").
  bad: response(rid, 404, "text/plain; charset=utf-8", "invalid todo id").
}
```

The body reads the old `done`; the head produces its opposite. `as toggling`
names the decoded request view `toggling(rid, id)` so other rules can refer to it.
A missing id changes nothing and redirects. A malformed integer or extra path
segment gets 404. Unknown POST paths also get 404; invalid additions get 400.

Named patterns make partial reads clear:

```ol
delete todo(id: id, ..) :- todo(id: id, done: true, ..).
```

Inside `/clear`, this deletes completed todos. `..` explicitly ignores the other
columns. A head creating a fact must supply every column; deletion needs the key.

## Render from facts

```ol
type TodoRow = (id: int, done: bool, body: html).
view items(rid: int, rows: list<TodoRow>)
items(rid, collect((id: id, done: done, body: row(id, title, done)))) :-
  home(rid), todo(id, title, done).

fn render(rows: list<TodoRow>) =
  join(fold rows from nil<html> with (row, rendered) => row.body :: rendered).
```

`home` is the view named by `route GET "/" as home`. `collect` sorts records by
their fields, so `id` first determines the order. `fold` is a right fold: it starts
at the last element. Prepending bodies preserves the order, then `join` assembles
the list once. Named fields keep these functions readable as the record grows.

An aggregate over no matches produces **no fact**. The home route also handles
`not items(rid, _)` and renders `nil<TodoRow>`. Always account for this case.

The response body is `html`. Dynamic strings enter it through `text(title)` or
`text(show(id))`, which escape them. `raw(css())` explicitly trusts the program's
own stylesheet. User content never needs `raw`.

## Change the behavior and its proof

Add this route before the stylesheet:

```ol
route POST "/rename/{id: int}" form(title: Title) {
  update todo(id, title.value, done) :-
    todo(id, _, done), form(rid, "title", title.value), not toggling(_, id).
  redirect(rid, "/") :- todo(id: id, ..).
  response(rid, 404, "text/plain; charset=utf-8", "no such todo") :- not todo(id: id, ..).
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid id or title").
}
```

`not toggling(_, id)` makes competing updates visibly exclusive to the state-key
checker. HTTP route shapes differ, but that checker sees their decoded views and
needs this condition to rule out two different updates of the same todo.

Run `check`. The across-tick property fails: request 120 could rename todo 104,
but the property requires either the old title or `form(104, "title", ...)`.
The rename request supplies `form(120, "title", ...)` instead.

Change the property to permit a title submitted by any request in this tick:

```ol
  always next todo(id, title, _) || form(_, "title", title).
```

Now it proves. The rule still requires an existing todo and a validated title;
the property describes the new behavior. Try an existing id:

```sh
curl -d title=renamed http://localhost:8787/rename/4
```

The automated example checks exercise both the rejected and corrected versions.
That is the development loop: state the intended behavior, write rules, then use
a failed proof to distinguish a faulty rule from an outdated contract.

## Continue learning

- [shop](../examples/shop/shop.ol): money, typed form decoding, aggregation.
- [notes](../examples/notes/notes.ol): sessions and ownership across requests.
- [todo_live](../examples/todo_live/todo_live.ol): typed messages, shared state,
  and a checked client whose page is derived from facts.
- [range](../examples/range/nearby.ol): contracts rejecting an invalid input batch
  before any rule runs, and spatial joins.
- [ports](../examples/ports/words.ol): asynchronous replies and a proved deadline.
- [All examples](../examples/README.md): modules, partitions, egress, record folds,
  custom widgets, and desktop application structure.
