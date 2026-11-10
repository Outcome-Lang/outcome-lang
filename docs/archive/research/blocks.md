# Blocks: keeping an event's rules, and a relation's outcomes, together

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Status: built on the `body-or` branch (with `&&`, `||`, `not (...)` in bodies and
`answers ... by A || B`): the parser writes blocks out (`runtime/lang/parser.ml`,
`block_rules`, `route_block`, `relation_block`), `runtime/test/block_checks.ml` checks that
a program with blocks means its flat form request for request, and LANGUAGE.md
("Blocks", "Routes"), GUIDE.md, the tour and the examples use them. The editor
extension reads `on`, `otherwise` and relation blocks; it does not read routes at all
yet, so route blocks are not in it either. The list comprehension used in the last
example is still only a proposal.

## The problem

An ol program is a flat list of rules, and the rules that answer one request are spread
through it, tied together only by the name of a view nobody declared:

```
route POST "/notes/{id: int}/pin" => pin.
...
update note(id, t, !p) :- pin(_, id), note(id, t, p).
redirect(rid, "/") :- pin(rid, id), note(id, _, _).
response(rid, 404, "text/plain", "no such note") :- pin(rid, id), not note(id, _, _).
response(rid, 404, "text/plain", "no such note") :- pin#bad(rid).
```

A reader has to know that `=> pin` declared `pin(rid, id)` (its columns follow from the
path), `pin#bad(rid)` and `unrouted(rid)`, find every rule that reads them, and keep the
column order in mind. Likewise a relation's guarantees (`key note(id). keep note.`, its
properties, its limit) sit wherever they were written, apart from its columns.

## The proposal

Two kinds of block, and no others:

1. **Event blocks**, `on A { rules }`: rules that hold for each `A` fact, such as a request,
   a client message or a clock tick. Route blocks are event blocks with path decoding and a
   case for requests that do not decode.
2. **Relation blocks**, `state R(cols) { outcomes }`: a relation's key, retention, limit,
   properties and so on, next to its columns. They never contain rules.

Both are sugar. Each turns into the flat program one writes today before anything else
reads it, so what is checked, proved and run does not change, and nothing new is trusted.

### Why only these two

A program can be grouped by event (what happens when this arrives) or by relation
(everything about `note`). Most rules belong to both: `update note(...)` in the pin
handler writes `note`. If rules could go in both kinds of block, every rule would have two
homes. So rules go only in event blocks, and relation blocks hold only declarations about
the relation.

## Event blocks

```
on say(rid, conn, room, text) {
  add line(room, rid, text) :- member(conn, room).
  heard(rid, c, room, text) :- member(c, room).
}

on clock(rid) {
  delete waiting(id, _) :- late(id).
}
```

### Meaning

`on A { R1 ... Rn }` is `R1 ... Rn` with the atom `A` added at the start of each rule's
body:

| inside the block | the rule it stands for |
|---|---|
| `H :- B.` | `H :- A, B.` |
| `H.` | `H :- A.` |
| `add H :- B.` (`update`, `upsert`, `delete`) | `add H :- A, B.` |
| `next H :- B.` | `next H :- A, B.` |

- `A` is one atom of a declared relation: an input, a message, a view or state. Its
  arguments are variables, `_` or constants, as in a body.
- **The variables of `A` are in scope in every rule of the block**, like a function's
  parameters, and they are written once, in the header. Inside a rule, a name the header
  binds means the header's value (it joins); every other name is local to its rule, as
  today.
- `A` comes first, so it binds before anything in the rule (bodies bind left to right).
- A rule's head is written in full, with `rid` and every column. The block adds nothing
  to heads, so no column of a fact is filled in where the reader cannot see it.
- Allowed inside: rules and `add`/`update`/`upsert`/`delete` rules, with `//` comments.
  Not allowed: declarations (`state`, `view`, `fn`, `key`, `init`, properties, routes, other
  blocks). Blocks do not nest, so a rule has at most one hidden literal, always at the top
  of the block it is in.

### Blocks do not run in order

Braces look like a handler that runs statement by statement. Inside a block the rules are
still unordered and are all evaluated together, exactly as at the top level, and a rule
inside a block can read what a rule outside it makes and the other way round. LANGUAGE.md
says this where blocks are introduced. Keeping every rule complete (a full head, and `:-`
for its conditions) helps it read that way.

## Route blocks

```
route GET "/" {
  response(rid, 200, "text/html", page(rs))               :- rows(rid, rs).
  response(rid, 200, "text/html", page(nil<(int, html)>)) :- not rows(rid, _).
}

route POST "/notes" form(text: Text) {
  add note(rid, text, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "a note is 1 to 280 characters").
}

route POST "/notes/{id: int}/pin" {
  update note(id, t, !p) :- note(id, t, p).
  redirect(rid, "/")                               :- note(id, _, _).
  response(rid, 404, "text/plain", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain", "no such note").
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}
```

(`rows` is the view of today's notes example, which reads the route: `rows(rid,
collect(...)) :- home(rid), note(id, t, p).` With a block, `route GET "/" as home { ... }`
names the view so that `rows` can read it.)

### Meaning

`route METHOD "PATH" [form(...)] [as NAME] { ... }` declares the route as `route ... =>
NAME.` does, and is the event block `on NAME(rid, P1, ..., Pk, F1, ..., Fm) { ... }`. The
`Pi` are the path's values in order and the `Fj` the form's fields: the columns of the
route's view as `expand_routes` makes it today.

- **In scope:** `rid`, every `{name: type}` of the path, and every form field, with their
  decoded types.
- **`bad:`** (or `bad { ... }` for several rules) holds for requests of the route's method
  and shape whose values do not decode. It is the event block on `NAME#bad(rid, S1, ...,
  Sj)`, where the `Si` are the path's `str` values, the ones that decode from any
  segment. Only `rid` and those are in scope in it; using another name the header binds is
  a compile error that says why ("id did not decode; only rid and the path's str values
  are known here").
- **`otherwise { ... }`** is the event block on `unrouted(rid)`: a request of no route's
  shape. There is at most one, and it may appear anywhere in the file.
- **`as NAME`** names the view, for rules, properties or tests outside the block that read
  it. Without it the view is named after the method and path, `route_post_notes_id_pin`
  (a second route of the same name gets `_2`). A name made up and hidden would hide more;
  this one can be read off the route. Messages quote a block's rules as written, followed
  by `(in route POST /notes/{id: int}/pin)`.
- The flat form `route ... => NAME.` stays. The docs and examples move to blocks, and the
  flat form is for a rule that reads several routes.

### What stays the same, and what gets better

- The view, its `#bad` view and `unrouted` are the ones today's `expand_routes` makes, and
  each rule reads them the way a hand-written rule would. The proofs that every request
  gets exactly one reply, that two routes never answer one request, and that every key
  holds go through unchanged, and `route_exclusions` sees the same rules.
- Messages and `ol check --report` can name the route ("POST /notes/{id: int}/pin: a
  request whose id names no note gets no reply") instead of a view the reader never
  declared. The requirements report already lists each route's `answers`, and it can
  list a route's rules under it.
- The platform relations a route reads (`request`, `segment`, `form`) still have to be
  declared. Making routes declare them is a separate question (see the end).

## Relation blocks

```
state note(id: int, text: Text, pinned: bool) {
  key id.
  keep.
  limit 10000.
  share.
  always text.value != "".
  init (1, "welcome", false).
}

input request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).
}

view gmode(m: int) {
  key ().
}
```

### Meaning

Each line stands for one of today's declarations, with the relation's name filled in:

| in the block of `R(c1, ..., cn)` | today |
|---|---|
| `key a, b.` / `key ().` | `key R(a, b).` / `key R().` |
| `checked key a.` | `checked key R(a).` |
| `keep.` / `rebuild.` | `keep R.` / `rebuild R.` |
| `prefer delete.` / `prefer update.` | `prefer delete R.` / `prefer update R.` |
| `limit N.` | `limit R N.` |
| `share.` / `share to V by c.` | `share R.` / `share R to V by c.` |
| `partition by c.` | `partition R by c.` (several `partition` declarations share one spec, so this is the same as listing the relations in one) |
| `own by T(k).` / `own (c) by T(k).` | `own R(k) by T(k).` / `own R(c) by T(k).` |
| `answers c by A(d) \|\| B(e).` | `answers R(c) by A(d) \|\| B(e).` |
| `always COND.` | `always R(c1, ..., cn) => COND.` |
| `always next COND.` | `always next R(c1, ..., cn) => COND.` |
| `init (v1, ..., vn).` | `init R(v1, ..., vn).` |

- **In a property, the column names are its variables**, as in `always note(id, text,
  pinned) => ...` written out. They are declared right above, so this is not a hidden
  binding. To name them differently, write the flat `always` instead.
- Relation blocks hold no rules. A rule in one is a compile error that says to put it in
  an event block or at the top level.
- The flat forms stay.

## The example, all together

The notes server with route and relation blocks. It also uses the list comprehension
proposed alongside (`[e for body by key]`). Without it, the `rows` view stays as it is
today.

```
input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) { key rid. }
output redirect(rid: int, location: str)

refine Text = str where length(value) > 0 && length(value) <= 280.
state note(id: int, text: Text, pinned: bool) {
  key id.
  keep.
}

fn row(t: Text, pinned: bool) =
  "<li>" ++ text(t.value) ++ (if pinned then " (pinned)" else "") ++ "</li>".
fn page(rows: list<html>) = "<!doctype html><ul>" ++ join(rows) ++ "</ul>".

route GET "/" {
  response(rid, 200, "text/html", page(rows)) :-
    rows = [row(t, p) for note(id, t, p) by id].   // [] when there are no notes: one rule
}

route POST "/notes" form(text: Text) {
  add note(rid, text, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "a note is 1 to 280 characters").
}

route POST "/notes/{id: int}/pin" {
  update note(id, t, !p) :- note(id, t, p).
  redirect(rid, "/")                               :- note(id, _, _).
  response(rid, 404, "text/plain", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain", "no such note").
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}
```

## How it is built

- **Parser.** `on`, `route ... {`, `otherwise {` and a relation declaration followed by `{`
  start blocks. `on` is not a keyword: like `key`, `route` and `share`, it is recognized
  only at the start of a declaration and followed by an atom (it already appears after
  `eventually ... by deadline on clock`), so a relation named `on` keeps working. `page { ... }` templates are unaffected: `page`
  starts them, and they lex their insides on their own.
- **Expansion.** In the parser itself, so nothing after it sees a block: every later
  pass, checker and report sees flat rules. Route blocks become a `DRoute` plus rules
  that read its view, `#bad` view or `unrouted`, and each line of a relation block is
  read as the declaration of the table above (its tokens with the relation's name and
  columns put in).
- **Positions and messages.** Each expanded rule keeps its own position and text, so
  messages quote the rule as written, followed by `(in route POST /notes/{id: int}/pin)`
  or `(in on say(...))`. Anonymous route views map back to the route's method and path
  wherever a message would show their name.
- **Editor.** The extension's parser and checker learn blocks the same way (an expansion
  before checking), and parity cases go into `editors/vscode/test/run.ts`. Folding ranges
  and the outline show blocks.
- **Tests.** For each example converted to blocks, the block form and the flat form must
  give the same core program (`Elab.compile` and compare the rules, keys, answers and
  properties), and the errors above must be compile errors with their messages.

## Milestones

Each can be merged on its own:

1. `on A { }` blocks: parser, expansion, messages, editor, tests.
2. Route blocks, `bad:` / `bad { }`, `otherwise { }`, `as NAME`, route names in messages.
3. Relation blocks.
4. Docs and examples: LANGUAGE.md (a "Blocks" section, and the reference program at its
   top), GUIDE.md, the tour, the examples, and the llm_eval reference programs. Converting
   the examples then also shows whether blocks read better in programs larger than the
   notes server.

## Open questions

1. **An event block's header: one atom, or a short body?** `on pin(rid, id), note(id, t,
   p) { ... }` would let a block share a lookup too. It is cheap to allow, but it hides more
   of each rule. The proposal starts with one atom.
2. **`bad:` labels or `bad { }` blocks, or both?** A label is lighter for one rule, and a
   block reads better for several. The proposal allows both.
3. **Route names: optional `as NAME` (proposed), or always required?** Required names keep
   messages and outside rules simple, but they bring back a name one has to make up.
4. **Should routes declare the platform relations they read?** That would remove three
   lines of boilerplate, but hide what the program depends on. Leaning no.
5. **Warnings for the flat forms?** Leaning no: the flat forms stay first-class, and only
   the docs and examples prefer blocks.
