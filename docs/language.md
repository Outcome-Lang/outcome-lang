# outcome-lang: the reference

This is the reference: every construct, the platform's relations, the tools, and what is
trusted. New to the language? Start with [docs/guide.md](guide.md), which runs the todo app
and changes it. The [example learning path](../examples/README.md) maps the rest of
the collection and its verification commands. See also the [feature map](features.md),
[standard modules](library.md), and [development commands](development.md).

A program declares relations and states rules about them. Each HTTP request is one
*tick*: the platform adds facts about the request, the rules say what is true of the
response and of the next state, and the verified core computes it.

## Writing a server: start here

Most programs are HTTP servers, and this shape proves as written: every request
answered, one reply each, keys and properties of the state. Start from it. (It is
[examples/notes/server.ol](../examples/notes/server.ol).)

```
// Typed routes and refinements: the smallest complete HTTP example.
// Read the state contract, then the GET and POST blocks below.

input  request(rid: int, method: str, path: str)
input  segment(rid: int, pos: int, seg: str)
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html) {
  key rid.
}
output redirect(rid: int, location: str)

// A note's text: checked where a note is made, and then proved of every note.
refine Text = str where length(value) > 0 && length(value) <= 280.
state note(id: int, text: Text, pinned: bool) {
  key id.
  keep.
}

// Each route block holds the rules for the requests it decodes: rid and the
// path's and form's values are known in every rule inside it. A bad: rule is for
// a request of the route's shape whose values do not decode, and otherwise for a
// request of no route's shape. The compiler proves each request gets one reply.

type NoteRow = (id: int, body: html).

fn page(rows: list<NoteRow>) =
  "<!doctype html><title>notes</title><ul>" ++ join(fold rows from nil<html> with (r, acc) => r.body :: acc) ++ "</ul>"
  ++ '<form method="post" action="/notes"><input name="text"><button>add</button></form>'.

// The rows of the home page, one per note. home(rid) is the view of GET / requests,
// named by `as home` on the route below.
view rows(rid: int, rows: list<NoteRow>)
rows(rid, collect((id: id, body: "<li>" ++ text(t.value) ++ (if p then " (pinned)" else "") ++ "</li>"))) :-
  home(rid), note(id, t, p).

// GET /: a collect has no fact when there is nothing to collect, so the empty page
// is its own rule.
route GET "/" as home {
  response(rid, 200, "text/html; charset=utf-8", page(rs))                :- rows(rid, rs).
  response(rid, 200, "text/html; charset=utf-8", page(nil<NoteRow>)) :- not rows(rid, _).
}

// The new note's id is the request's id, which no note has yet.
route POST "/notes" form(text: Text) {
  add note(rid, text, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain; charset=utf-8", "invalid note").
}

route POST "/notes/{id: int}/pin" {
  update note(id, t, !p) :- note(id, t, p).
  redirect(rid, "/")                                              :- note(id, _, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such note").
}

route POST "/notes/{id: int}/delete" {
  delete note(id: id, ..).
  redirect(rid, "/")                                              :- note(id, _, _).
  response(rid, 404, "text/plain; charset=utf-8", "no such note") :- not note(id, _, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such note").
}

// Anything else: 404, or 405 for a method no route uses. The method test is a view, read
// once with not and once without, so the checker sees the two rules never meet.
view odd_method(rid: int)
odd_method(rid) :- request(rid, m, _), m != "GET", m != "POST".
otherwise {
  response(rid, 404, "text/plain; charset=utf-8", "not found")          :- not odd_method(rid).
  response(rid, 405, "text/plain; charset=utf-8", "method not allowed") :- odd_method(rid).
}
```

What makes it prove:

- **Declare the platform's relations** you use (`input request(...)`, `output
  response(...)`, ...; the table is in "The HTTP platform"). They exist only when declared.
- **One `route` block per endpoint** ("Blocks" below). A route decodes a request into
  its values: in its block `rid`, the path's `{name: type}` values and the form's fields
  are known in every rule. `bad:` is for a request of the route's shape whose values do
  not decode (only `rid` and the path's `str` values are known there, so a reply can
  still look up what it names), and `otherwise { }` for a request of no route's shape.
  The compiler proves each gets a reply. Do not also write `answers request(...)`: the
  routes' answers say it. Rules of different routes are proved never to answer one
  request twice. Matching `segment(rid, 0, "notes")` by hand instead leaves that proof to
  you: each reply rule must then restate its whole route, since a rule that reads a view
  sees only the view's columns.
- **`add`, `update`, `delete`, and `keep` in the state's block,** for keyed state: no
  `next` rules to write, and the key proves from their shape. A new entity's id is the
  request's `rid`.
- **A `refine`d type** for checked input (`Text`): the property holds of every column of
  that type, proved.
- **The empty case of a `collect` is its own rule** (`not rows(rid, _)`).
- **Replies that split on a stored fact read it the same way.** Rules that read
  `room(name, cap, n)` (with `name` the request's) and split on its columns prove every
  request answered: `... room(name, cap, n), n < cap.` for 200 and `... room(name, cap,
  n), n >= cap.` for 409, plus `not room(name, _, _)` for 404. Write the split as
  conditions on the same pattern (`ticket(id, _, s), s == Open` and `ticket(id, _, s), s
  != Open`), not as a constant in one rule and a condition in the other.
- **405 in `otherwise`**: rules inside `otherwise { ... }` may split directly on
  `method`, `path`, or `request(rid, m, p)` (the compiler proves `always unrouted(rid) =>
  request(rid, _, _)` and binds `request(rid, method, path)` automatically when referenced),
  so splitting 404 vs. 405 no longer requires an auxiliary `odd_method` view.
- **`some(n) = int(s)`** to read a number from text yourself (routes do it for
  `{id: int}`): `int(s)` is `none` unless `s` is a number written plainly.

## Running a program, and where its state lives

```sh
ol check examples/todo/todo.ol --strict
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Pass `--bind ADDR` (`127.0.0.1`, `::1`, `::`, `0.0.0.0`) to select IPv4/IPv6
interfaces, and `--tls-cert FILE --tls-key FILE` for native TLS 1.2/1.3
(HTTPS and WSS). `GET /_ol/healthz` reports server readiness, and
`SIGINT`/`SIGTERM`/Windows `Ctrl+C` perform a graceful shutdown (draining
in-flight ticks, closing WebSockets, stopping child ports, and checkpointing
SQLite WAL). See [docs/cli.md](cli.md) and [docs/install.md](install.md) for
all options and native installation.

State persists in SQLite (WAL checkpointed on clean close; a write waits up to 5 seconds,
or `OL_SQLITE_BUSY_MS`, for another program that holds the database): one table per `state` relation (one column per declared
column, primary key over all of them), so `sqlite3 todo.sqlite 'select * from todo'`
shows it. After each tick only the facts that changed are written, and nothing the tick
sends (its response, messages, replica updates, port requests) goes out before they are
stored. Ticks that wait together share one transaction (group commit, up to 64 ticks,
each tick's writes a savepoint of its own), so a burst of writes costs one sync; if that
commit fails, every tick in it is rolled back and answered with a 500.
`OL_GROUP_COMMIT=0` gives each tick a transaction of its own. The database uses SQLite's
WAL journal with full sync: every commit is synced before the tick's sends go out, with
one fsync per commit. The database is then three files (`todo.sqlite`, `-wal`, `-shm`):
back it up with `sqlite3 todo.sqlite ".backup copy.sqlite"` (or copy all three with the
server stopped), delete all three together, and don't open it read-only.
**One server per database.** A server keeps the whole state in memory, so two on one
database would write over each other's. While it runs, `ol run` holds an operating
system lock on `todo.sqlite.lock`, and a second one does not start. The lock goes with the
process, however it ends; the file stays, and may be deleted when no server runs. On a file
system without locks the server says so and starts, and every write checks that the
database is still as this server left it: if not, the tick is answered with a 500 and
nothing is written. `OL_DB_LOCK=off` leaves the lock out.
**A damaged database stops the start.** If a table cannot be read whole, has a value that is
not of its column's type, or is missing, `ol run` names it and exits, and changes nothing in
the file: a server with part of its state would answer from it and store what follows.
Restore a backup, or read out what can be read with
`sqlite3 todo.sqlite .recover | sqlite3 recovered.sqlite`; `OL_DB_ACCEPT_LOSS=1` starts
without the facts that are lost.
`OL_SQLITE_MODE=delete` uses the rollback journal with full sync instead, for network or
read-only filesystems, or when another machine opens the database while the server runs
(such as the Windows side of a Docker Desktop bind mount, where WAL's shared-memory index
is not coherent). `OL_SQLITE_MODE=walnormal` skips the sync at commit: a process crash
still loses nothing, but a power or OS crash can lose the last acknowledged ticks.
A new database starts from the program's `init` facts. A database written for a different
schema is refused rather than misread (unless the program says how to migrate it: see "Migrations"), except one that only lacks relations the program adds:
those start empty, and nothing stored is touched. A state relation cannot be called `ol_meta`
or `sqlite_...`, nor differ from another only in case, since SQLite would mix their tables.

The whole state is also in memory, and must fit there. SQLite is where it is kept, not
where ticks read it. A tick is a function of the whole state (that is what the proofs
are about), and the server evaluates it on the facts in memory. A fact like
`todo(id, title, done)` with a 20-byte title takes about 200 bytes of heap. So a million
such facts take about 200 MB, and the server needs headroom beyond that for the facts a
tick derives (`runtime/bench/statemem.ml` measures it). Keeping cold relations only in
SQLite and paging them in would need to know which facts a tick can read before running
it, which is what incremental evaluation provides. Until then, the limit is the
machine's memory.

The incremental interpreter reads the literals of a rule in an order of its own
when the written order would scan a relation it can look up instead: in
`bought(r, o, n) :- purchase(o, c, p), product(p, n), customer(c, _), lookup(r, c)`
it reads the request `lookup` first, then `customer` by its key and `purchase` by
the customer column, rather than every purchase for each request. It moves a
literal only when the new order reads fewer relations by a scan (an input, a
first-key lookup of an indexed relation and a lookup of a state relation by a
bound column count as cheap), needs no index the rule's stratum does not build,
and type-checks; the order never changes a rule's facts (`NextOrder.sord_rule_iff`).
Next rules and view, output and response rules outside recursion are reordered
on every tick but the first after a start or restore; recursive rules, the
first tick, sandboxes (which run on relation names) and the WebAssembly backend
read bodies as written.

The incremental interpreter can automatically cache secondary equality indexes
for repeated reads of state relations. No source annotation is required. It waits
for nine encounters with unchanged rows, skips tables below 128 rows, and keeps
an index only when its column has at least four distinct values. It retains at
most one column per relation and eight relations per evaluator, with a default
budget of 1,048,576 indexed row references in total. An index refers to each
row of its relation once, so the budget only matters for a relation of more
than about a million rows; below it, the indexes cost a fraction of the state:
rows and values are shared, and the bucket lists and tree nodes take about 24
bytes per indexed row when the column has few distinct values and 72 bytes when
every value is distinct, against about 130 to 200 bytes for the fact itself (an
index of a million purchases by customer holds 27.5 MiB beside 307 MiB of live heap).
Building an index is a one-time pause on the tenth encounter: 37 ms for 100,000
rows and 0.46 s for a million in `bench/apps/join_good.ol`
(`bench/apps/secondary-budget-2026-11-16.md`). This is a row budget, not a byte
or process-memory limit. Retained snapshots and separate evaluators can each
retain their own caches.

A tick that adds or removes at most 64 rows of an indexed relation edits the
index instead of dropping it, and the count of encounters carries across such
writes; a larger write drops the index. When the step right after an indexed
scan is a guard that bounds an integer column of the scanned relation from
above by a value known before the scan (`due <= now`, `due < now`), the index
also lists each bucket's rows in that column's order once eight such reads have
asked for it, and the scan then visits only the rows within the bound. That
ordering refers to each indexed row once more, outside the row budget's count;
a write drops it, and each drop doubles the reads needed before it is built
again. Recursive rules read each relation through a retained first-key index
of its rows (at most 64 relations, within the same row budget; a relation under
16 rows is kept only while its rows stay unchanged), reused for as long as the
relation's rows are unchanged.

Set `OL_SECONDARY_INDEX_ROWS=0` to disable these indexes in the server, or a
nonnegative integer to change its row budget (lower it when many evaluators
share a machine with large states, or when a pause of half a second to build an
index of a million rows matters more than the reads it speeds up). This setting does not change
results or SQLite persistence. Writes to an indexed relation discard its index;
repeated reads can rebuild it later. Frequently changed tables therefore stay
on the scan path. The initial implementation covers one equality column in
nonrecursive state reads, not composite or range indexes or the generated Wasm
executor. The browser interpreter keeps a budget of 65,536 per instance.

## Relations

```
input  request(rid: int, method: str, path: str)   // filled by the platform
state  todo(id: int, title: str, done: bool)       // carried between ticks
view   item(id: int, html: str)                    // derived inside a tick
output response(rid: int, status: int, ctype: str, body: str)  // read by the platform
```

A declaration may end with `.` like a rule does (`state todo(id: int, title: str, done: bool).`),
and may be followed by a block of what is true of the relation (`state todo(id: int, title:
str, done: bool) { key id. keep. }`; "Blocks", under "Rules").

Types: `int`, `str`, `bool`, `unit`, `list<T>`, tuples `(T, U)`, records, enums and
`option<T>`. Longer tuples nest to the right: `(a, b, c)` is `(a, (b, c))`, so its parts
are `.0`, `.1.0`, `.1.1`.

**Records** name their parts: `(id: int, title: str)` is a type, `(id: 1, title: "x")` a
value, and `r.title` a part of one (written right after it, with no space). A record is
only equal, as a type, to a record with the same fields in the same order.
`r with (title: "y")` is the record `r` with some of its fields changed (the others are
`r`'s; `r` is evaluated once). `type cursor = (x: int, y: int).` names a type, from there
to the end of the file, so functions can say `fn right(c: cursor) = c with (x: c.x + 1).`
Both are only notation: the core sees records built field by field.

**Enums** are types with a fixed set of cases:

```
enum action = Toggle | Delete | Clear.
view target(act: action, id: int)
target(Toggle, id) :- request(rid, "POST", _), segment(rid, 0, "toggle"), ...
next todo(id, t, !d) :- todo(id, t, d), target(Toggle, id).
```

Cases start with a capital letter and variables do not, so a mistyped case
(`target(Toggel, id)`) is a compile error, not a new variable that matches anything. A
case is a constant everywhere, inside another case's pattern too (`seat(i, Taken(Admin))`),
so it cannot name a value: `Toggle = act` is a compile error (`act == Toggle` tests it),
and so is a case as a parameter, a `let`, `fold` or `match` name, or a property's column.
Cases of one enum only compare with each other. In SQLite a case is stored as its name, and the
stored schema lists the cases, so a database written when the enum had other cases is
refused. Inputs cannot have enum columns (a decoder could hand the program any string).
The compiler guesses, for every column of an enum type, that it holds one of the cases,
and the checker proves it like any inferred lemma; so properties can split on the cases
(`always open_out(rid, id, a) => a == Toggle || a == Delete` after `a != Clear`).

**Options**: `option<T>` is `none<T>` or `some(x)`. `match o with none => a | some(x) => b`
takes one apart in an expression, and the body literal `some(x) = e` has a solution only
when `e` is `some(v)`, binding `x` to `v`.

**Newtypes** keep values of one base type apart:

```
newtype UserId = int.
newtype NoteId = int.
state note(id: NoteId, owner: UserId, text: str)
next note(NoteId(rid), UserId(u), t) :- ...
```

`UserId(n)` makes one from an `int` and `u.value` is its `int` again. A `UserId` is not an
`int` and not a `NoteId`: passing one where the other goes, or adding 1 to it, is a type
error. In the core, and in SQLite, it is its base value.

**Refinements** are a base type and a condition on its `value`:

```
refine Title = str where len(value) > 0 && len(value) <= 200.
```

`Title(t)` is allowed only where the checker can prove the condition of `t`, from the
rule's body (`t != "", len(t) <= 200`); otherwise it is a compile error. The compiler
then proves `always R(..., x, ...) => <the condition of x>` for every column of type
`Title` — including values wrapped inside `option<Title>`, `list<Title>`,
`result<Title, E>`, pairs, and records — so the rest of the program can rely on it. A
refinement cannot be an input column (a decoder could hand the program anything; decode
into one with a rule). Passing a refined value where its base type is expected coerces
read-only without writing `.value` (while opaque `newtype`s still require `.value`
explicitly).

**Enums with values**: cases may carry fields.

```
enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.
fn area(s: shape) = match s with Circle(r) => 3 * r * r | Rect(w, h) => w * h | Empty => 0.
```

In a rule body, a case is also a pattern: an atom's argument `Circle(r)` matches only
facts with that case, and binds its values (or compares them, when a name is bound
already or a value is a constant; `_` leaves one). A case without values is a constant.

```
enum screen = Home | Project(id: int).
state win(id: int, shows: screen) { key id. keep. }

home(w) :- win(w, Home).
in_project(w, p) :- win(w, Project(p)).
any_project(w) :- win(w, Project(_)).
```

It is only notation: the compiler writes `win(w, Project(p))` as `win(w, s)`,
`match s with Project(_) => true | _ => false`, and `p = match s with Project(x) => x | _ => 0`
(each value its own match of the column, so the checker sees two rules reading the same
`s` get the same `p`; for a value with no simple default, `some(p) = match ...`). Under
`not`, a case gives every value, each bound already; to say no fact has the case at all,
use a view.

The checker also proves symbolic constructor disjointness across enum cases (including
cases with payloads), `none`/`some`, `ok`/`err`, and `nil`/`cons`, so keys and
disjointness proofs over views carrying different enum constructors (`Home` vs.
`Project(p)`) discharge automatically.

**Results**: `result<T, E>` is `ok<E>(x)` or `err<T>(e)` (the type argument names the
other side), taken apart with `match r with ok(x) => ... | err(e) => ...`.

**Matches are exhaustive**: a `match` that misses a case of its enum, option or result is
a compile error naming the case (or the cases) it misses, as is a case matched twice, a
case of another enum, a wrong number of fields, or an `_ => ...` that no case reaches.
So adding a case to an enum breaks every match that does not handle it, at compile time.

## Rules

```
head(args) :- literal, literal, ... .
next state_rel(args) :- ... .          // what the next tick's state contains
```

Body literals:

| literal | meaning |
|---|---|
| `todo(id, t, false)` | join: a fact matches; names bind, `_` matches anything, constants filter |
| `form(rid, "title", t)` | literal arguments must equal the column |
| `todo(id + 1, _, _)` | an expression argument is computed first, then joined on |
| `todo(id: i, done: true, ..)` | columns by name; `..` matches the others (see "Columns by name") |
| `win(w, Project(p))` | a case as a pattern: only that case, its values bound (see "Enums with values") |
| `not touched(id)` | no such fact (variables must already be bound) |
| `html = "<li>" ++ t` | bind a new name to a value |
| `some(n) = int(s)` | `int(s)` is `some(v)`: bind `n` to `v` (no solution if it is `none`) |
| `t != ""` | a condition |
| `pin(rid, id) \|\| star(rid, id)` | either fact matches (see "Combining facts" below) |
| `todo(id, t, d) && d` | the same as `todo(id, t, d), d` |
| `not (owns(p, t), banned(t))` | no values make the group hold (here: `p` owns nothing banned) |

### Combining facts: `&&`, `||` and `not`

A literal can combine facts, and conditions, with `&&`, `||`, `not` and parentheses,
the operators conditions already use:

```
ok(x)     :- a(x) || b(x), c(x).                 // a or b, and c
ok(x)     :- a(x) && c(x) || b(x) && c(x).       // && binds tighter than ||
ok(x)     :- (a(x), c(x)) || (b(x), x > 3).      // a comma inside parentheses is &&
clean(p)  :- owner(p), not (owns(p, t), banned(t)).   // p owns nothing banned
quiet(x)  :- c(x), not (a(x) || b(x)).           // neither a nor b
```

- **`&&` is the comma.** Between literals the comma binds loosest, so `a(x), b(x) ||
  c(x)` is `a(x), (b(x) || c(x))`; inside a literal `&&` binds tighter than `||`, as for
  values. (Prolog reads `a, b ; c` the other way, as `(a, b) ; c`; write `a(x) && b(x) ||
  c(x)` for that.)
- **Variables bind left to right**, as in any body, and each side of an `||` must bind
  the variables the rest of the rule reads: `o(y) :- a(x) || b(y).` is a compile error
  naming `y`.
- **A part that names no facts stays one condition**: `c(x), x < 2 || x > 3` tests `x`.
- **`not`** of one fact is the negated literal of the table; `not (A || B)` is `not A,
  not B`; `not` of a group holds when no values make the whole group hold. The group's
  variables that are bound earlier in the rule are fixed; the others (`t` above) range
  over anything. `!` stays for conditions: `!a(x)` is a compile error that suggests
  `not`, and `not (x > 3)` one that suggests `!`.
- Facts combine only through `&&`, `||`, `not` and parentheses: a fact inside an `if`, or
  as another fact's argument, is a compile error.

The compiler turns these into the rules you would otherwise write, before anything is
checked, so what is proved and how does not change:

- a rule whose body has alternatives becomes one rule per alternative (an `update`, one
  update each), and `key`, `answers` and properties are proved over those rules. A rule
  has at most 64 alternatives;
- `not` of a group reads a view `HEAD#notN` made of the group, whose columns are the
  group's variables bound before the `not` (when the group does not bind them itself,
  the view's rules start with the literals before it);
- a head with `collect` or an aggregate reads a view `HEAD#orN` of the alternatives, so
  it still makes one group fact: `n(count()) :- a(x) || b(x).` counts the distinct `x`
  in either.

Messages and `ol check --report` name these views.

### Columns by name: `automation(id: a, prio: p, ..)`

An atom of a declared relation can give its columns by name, and end with `..` for the
columns it does not name, which then match anything:

```
state automation(id: int, name: str, trigger: str, cond: str, act: str, prio: str, on: bool)

// the same rule, by position and by name
add pending(i, pr, ms) :- new_tab(i, _, _, _, _, _), automation(a, _, _, _, _, pr, _), clock(ms).
add pending(i, pr, ms) :- new_tab(i, ..), automation(id: a, prio: pr, ..), clock(ms).
```

- Positional arguments come first, then `col: e` in any order, then `..` last:
  `new_tab(i, ..)` gives the first column and matches the rest.
- Without `..` every column must be given: `automation(id: a, prio: pr)` is an error that
  lists the missing columns. The `..` says, where a reader sees it, that some are left out.
- A head makes a fact, so it gives every column and cannot end with `..` (a `delete`,
  which names only the key, can: `delete s(k: k, ..) :- ...`). An aggregate is the last
  column, named like the others: `o(rid, n: count()) :- ...`.
- It works wherever an atom does: bodies, `not`, heads, `init`, `always`, `eventually`
  and an `on` block's fact. Functions take their arguments by position.
- A column that does not exist, or one given twice, is an error that names the
  relation's columns (and the closest one, for a typo).

It is only notation: the compiler puts each argument in its column's place, `_` for the
columns `..` covers, before anything is checked, so the core, the proofs and messages'
facts are those of the positional rule. When a column is added to a relation, an atom
ending with `..` still compiles and means what it did; a positional one stops compiling.

### Blocks: an event's rules, a relation's outcomes

Two kinds of block keep things that belong together in one place. Both are written out
into the flat declarations they stand for before anything is checked, so a program
means and proves the same either way, and the flat forms stay. (Design:
[docs/archive/research/blocks.md](archive/research/blocks.md).)

**An event block**, `on A { rules }`, holds the rules for each `A` fact: a message, a
clock tick, a request. Each rule inside gets `A` first in its body, so `A`'s names are
known in all of them, like a function's parameters:

```
on say(rid, conn, room, text) {
  add line(room, rid, text) :- member(conn, room).
  heard(rid, c, room, text) :- member(c, room).
  nope(rid, conn, "join the room first") :- not member(conn, room).
}
```

is

```
add line(room, rid, text) :- say(rid, conn, room, text), member(conn, room).
heard(rid, c, room, text) :- say(rid, conn, room, text), member(c, room).
nope(rid, conn, "join the room first") :- say(rid, conn, room, text), not member(conn, room).
```

- `A` is one fact of a declared relation, with names, `_` or constants as arguments.
- A rule inside names `A`'s names to mean `A`'s values (they join); its other names are
  its own, as anywhere. A rule with no condition of its own is written without `:-`
  (`redirect(rid, "/").` holds for every `A`).
- Heads are written in full: the block adds nothing to them.
- `on` blocks may hold rules (`next`, `add`, `update`, `upsert`, `delete`) and nested `on` blocks (`route`/`otherwise`/`first` do not nest).
- **The rules of a block do not run in order**, any more than other rules do: they hold
  together, with every other rule of the program, in each tick.

A **route block** (`route GET "/" { ... }`) is an event block on the route's requests,
with a case for those whose values do not decode; see "Routes".

**A relation block** follows a relation's declaration and holds what is true of it:

```
state note(id: int, owner: str, text: str) {
  key id.
  always owner != "" && len(text) <= 500.
  always next note(id, owner, text) || written(id, owner, text).
  keep.
  limit 10000.
  init (1, "ada", "welcome").
}
```

Each line is the declaration it stands for, with the relation's name filled in:

| in the block of `R(c1, ..., cn)` | stands for |
|---|---|
| `key a, b.` / `key ().` | `key R(a, b).` / `key R().` |
| `checked key a.` | `checked key R(a).` |
| `checked COND.` (input blocks) | `checked R(c1, ..., cn) => COND.` |
| `keep.` / `rebuild.` | `keep R.` / `rebuild R.` (relations using `add`/`update`/`upsert`/`delete` keep by default unless `rebuild.` is written) |
| `transient.` | `transient R.` (in-memory state only: skipped by SQLite persistence and re-seeded from `init` on reopen) |
| `prefer delete.` / `prefer update.` | `prefer delete R.` / `prefer update R.` (warns rather than erroring if only one side is present) |
| `limit N.` | `limit R N.` |
| `share.` / `share to V by c.` | `share R.` / `share R to V by c.` |
| `partition by c.` | `partition R by c.` |
| `own by T(k).` / `own (c) by T(k).` | `own R(k) by T(k).` / `own R(c) by T(k).` |
| `answers c by A(d) \|\| B(e).` | `answers R(c) by A(d) \|\| B(e).` |
| `foreign c references T(d).` / `promise c => next T(d).` | `foreign R(c) references T(d).` / `promise R(c) => next T(d).` |
| `always COND.` / `always next COND.` | `always R(c1, ..., cn) => COND.` / `always next R(c1, ..., cn) => COND.` |
| `init (v1, ..., vn).` | `init R(v1, ..., vn).` |

In a property the relation's column names are its names, as in `always note(id, owner,
text) => ...` written out; to name them otherwise, write the flat `always`. A relation
block holds no rules.

Nothing persists by accident: state is exactly what the `next` rules derive. Keeping,
updating and deleting are all rules:

```
next todo(id, t, d)  :- todo(id, t, d), not touched(id).     // keep
next todo(id, t, !d) :- todo(id, t, d), target("toggle", id). // flip
// deleted todos: no rule carries them over
```

New entities are named by the id of the request that created them:
`next todo(rid, t, false) :- request(rid, "POST", "/add"), form(rid, "title", t).`

For a state relation with a key, the usual rules can be written as what they do:

```
key todo(id).
add todo(rid, t, false) :- request(rid, "POST", "/add"), form(rid, "title", t), t != "".
update todo(id, t, !d) :- todo(id, t, d), target(Toggle, id).
delete todo(id, _, _) :- target(Delete, id).
prefer delete todo.
keep todo.
```

| written | does |
|---|---|
| `add R(...) :- body.` | makes the fact, only for a key no fact has |
| `update R(...) :- body.` | replaces the fact of a key that has one (a key with none: nothing) |
| `upsert R(...) :- body.` | replaces the fact of a key, or makes it if the key has none |
| `delete R(...) :- body.` | drops the fact of a key |
| `keep R.` | carries every fact nothing updated or deleted over to the next state |
| `rebuild R.` | carries nothing over: the next state of `R` is only what its rules make |
| `prefer delete R.` / `prefer update R.` | which applies when an update and a delete meet on a key |

They expand to ordinary rules, proved like any: `keep` is `next todo(id, t, d) :- todo(id,
t, d), not todo#updated(id), not todo#deleted(id).`, with the views `todo#updated` and
`todo#deleted` made by the update and delete rules, and each update rule also reads its own
`todo#updated` fact (which its body implies anyway). So no fact is both carried over and
changed, an added fact has a new key, and the key's proof follows from the rules' shape:
only two updates of one key, or two adds, can still clash.

Mistakes these catch at compile time:

- A relation written with `add`/`update`/`upsert`/`delete` keeps untouched facts by default
  (equivalent to `keep R.`); write `rebuild R.` when unrelated ticks should drop them.
- It cannot also have `next R` rules of its own (a migration's, from an input `from stored
  R`, is the exception; `keep` then carries over only while that input is empty).
- An update and a delete of one key in one tick: the compiler proves their conditions
  cannot both hold (as the key of a view `R#op` made from both bodies), or the program says
  which wins with `prefer`. Otherwise it is a compile error showing a tick where both
  apply. `change`, which made the fact when the key had none, is now `update` or `upsert`.

`ol check` reports `proved: keep todo` when the compiled program has the copy rule above:
the verified `Keep.keep_rule` finds it, and `Keep.tick_keeps` says what it guarantees. For
a well-formed program, every fact of `todo` in the old state is in the next state unless
the tick has a `todo#updated` or `todo#deleted` fact for its key. So a tick in which nothing
updates or deletes a key keeps its fact, whatever else the program does.

The program can read what was accepted and what was not, to answer truthfully:
`todo#updated(id)`, `todo#deleted(id)`, `todo#missing(id)` (an update or delete of a key
with no fact) and `todo#exists(id)` (an add of a key that has one). For example
`response(rid, 404, "text/plain", "no such todo") :- target(rid, Toggle, id),
todo#missing(id).` The last two views are made only when the program reads them.
Programs only read such views (every name with a `#`: these, `O#next` below, a route's
`NAME#bad`). Declaring one, starting one with `init`, or writing a rule for one is a compile
error, in the program and in its modules, also through a module's parameter: what is proved
with these views is about the rules the compiler writes for them.
`runtime/test/mutation_checks.ml` runs random ticks against all of this.

#### Ownership: `own R(cols) by O(key)`

Facts that belong to another fact (an editor tab's text, a session's title) should go
when it goes. Rather than a delete rule for each, say who owns them:

```
state tab(id: int, name: str)
key tab(id).
add tab(rid, n) :- open(rid, n).
delete tab(i, _) :- close(_, i).
keep tab.

state buf(id: int, text: str)
key buf(id).
own buf(id) by tab(id).
add buf(i, "") :- open(i, _), tab#next(i).
upsert buf(i, t) :- edited(_, i, t), tab#next(i).
keep buf.
```

`own R(c1, ...) by O(k1, ...).` says that each fact of `R` belongs to the fact of `O` whose
key `k1, ...` is the `R` fact's columns `c1, ...`, column by column. The named columns of
`O` must be its declared key (in any order), the types must match, and `R` must be written
with `add`, `update`, `upsert` and `delete` (`keep R.` or `rebuild R.`). The columns of `R`
need not be its key: `own showing(id) by ptab(id).` makes the page tab a project shows go
with that page tab. A relation can have several owners (each one must stay), and an owner
can itself be owned.

What it means: **an `R` fact is in the next state only while its owner is.** When the owner's
fact goes (deleted, or no longer carried over), the facts it owns go in the same tick,
with no delete rule. What is proved, by the verified checker like any `always next`
property: every new `R` fact has its owner in the new state,

```
always next buf(id, text) => tab#next(id).
```

where `O#next(k)` is a view of the tick: `O` has a fact with key `k` in the next state (it
stays, or this tick makes it). So no state reached from the initial one has an `R` fact
without its owner. The initial facts are checked too: an `init` of `R` needs an `init` of
its owner.

It expands to ordinary rules, proved like any:

- `O#next(k)` has one rule for each of `O`'s next rules (after `keep`, `update` and the
  others are expanded): that rule's body, with the key of its head. So it holds exactly
  when one of `O`'s next rules makes a fact with key `k`.
- The carry-over rule of `keep R.` and every `update R` rule also read `O#next` of the
  fact's key: a fact whose owner goes is not carried over, and an update does not bring
  it back. (So `ol check` reports `R`'s retention as "keep while its owner stays", not
  `Keep.tick_keeps`, which is about a carry-over rule with only `not` literals.)
- `add` and `upsert` rules are not changed: each must show that the owner is there after
  the tick, and the simplest way is to read `O#next` of the key. One that does not is a
  compile error at the rule, the bug this is meant to catch: a fact made for an owner that
  is not there, or that goes in this very tick. Reading `tab(i, _)` is not enough, since
  the tab may be closing in the same tick:

```
own.ol:10:1: cannot prove this property:
    own buf(id) by tab(id).  [every new buf fact has its tab after the tick: always next buf(id, text) => tab#next(id)]
  The rule at line 11 produces buf facts:
    add buf(id, "") :- ev(_, "edit", id), tab(id, _).
  ...
  Suggested fix (tab#next(...) holds when the tab has this key after the tick: it stays, or this tick makes it; `ol check --fix` applies it):
    line 11: add `tab#next(id)`
```

Also compile errors: an owner that is not a state relation or does not exist, an owner
without a key or columns that are not its key, a column `R` does not have, columns of
different types, an owned relation not written with `keep` or `rebuild`, and an initial
fact without its owner's. `runtime/test/own_checks.ml` runs random ticks (opens, closes,
updates, chains of owners) and checks on every state that each owned fact has its owner,
that owned facts go with their owner, and that facts nothing touches stay.

### Aggregation

`collect(e)` as the last head argument groups the body's solutions by the other head
arguments, and gives each group the sorted, duplicate-free list of `e` values:

```
view items(rid: int, rows: list<(int, str)>)
items(rid, collect((id, title))) :- request(rid, "GET", "/"), todo(id, title, _).
```

An empty group produces no fact, so handle "nothing found" with `not items(rid, _)`.
When you want a total aggregate that still emits an empty/zero fact (`nil<T>` or `0`)
for every group bound in the prefix, use **`collect0(e)`**, **`count0()`**, or
**`sum0(e)`** instead (for example `items(rid, collect0((id, title))) :- home(rid), todo(id, title, _).`).

Because the list has no duplicates, `collect(price)` over two orders of the same price
holds that price once. To count or add things up, use `count()`, `sum(e)`, `min(e)` or
`max(e)` (of ints) as the last head argument. These count every solution of the body,
so equal values from different facts all count:

```
view total(rid: int, t: int)
total(rid, sum(price)) :- request(rid, "GET", "/cart"), line(_, _, price).
view open(n: int)
open(count()) :- todo(_, _, false).
```

Two solutions are different when any variable of the body differs, and a `_` in a
positive atom counts as a variable here. So `sum(price)` above adds one price per `line`
fact. As with `collect`, a group exists only when something matches. A `count()` or
`sum(...)` with no group columns (`open` above) is 0 when nothing matches, so it always
has a fact.

The compiler writes each of these as `collect` over one tuple per solution (the value,
then every variable of the body), and then a `fold` over that list
(`Elab.expand_aggregates`). So what runs, and what the checker sees, is the verified
`collect`. The group columns are a key without being declared. The checker proves the
sign of an aggregate (`Props.agg_fold_ok`, `fold_rule_ok`): a `count()` is never
negative, and a `sum(e)` is not when `e` is not, for every solution of the body (from
its conditions and the properties of the facts it reads). So
`always total(rid, t) => t >= 0` is proved when `always line(id, item, price) => price
>= 0` is. Beyond the sign, the checker cannot see into the `fold`: the existence of a
group-less count, or that a sum equals some other sum, is not proved. When a response
depends on one, answer the empty case with its own rule. `runtime/test/aggregates_agree.ml`
compares the four aggregates with direct counts over the matching facts on random data.

Between ticks, the incremental evaluator keeps such an aggregate up to date instead of
recomputing it (`theories/AggMaint.v`, `AggTick.v`): when the collect's body is one atom
of a state relation followed by negations of state relations, guards and `x = e`
bindings, a store counts, for every group and value, the facts that give it, with each
group's count, sum and extremes. A tick's writes change only the groups they touch
(removing and adding the pairs of the facts that came, left, or are reached through a
negated atom), and the collect and fold strata are then answered from the store. Their
answers are not listed either: the collect and fold relations' rows are built only when a
rule scans them, whether they changed is read off the groups the writes touched since they
were last listed, and a fold relation with one group column keeps its first-key index,
patched in place, for the rules that look it up by group (`AggRows.v`, `AggIndex.v`). A
read after a one-row change then costs a few map operations whatever the number or size of
the groups. That is proved to give exactly the facts the evaluation would; any other
aggregate is evaluated as before. The stores hold at most 16 times
`OL_SECONDARY_INDEX_ROWS` values in all.

**Pages.** There is no `limit`: a page is a window of positions of a collected list,
read with `enumerate` (below) and two guards on the position:

```
view newest(rid: int, rows: list<(int, int, str)>)
newest(r, collect((0 - t, p, s))) :- page(r, _), post(p, t, s).
entry(r, k, p, s) :- page(r, g), newest(r, xs), (k, o, p, s) in enumerate(xs),
  k >= 20 * g, k < 20 * g + 20.
```

The meaning is the one above: the whole sorted list, then the positions `20g` to
`20g + 19`. The incremental evaluator computes the same facts without sorting the posts
on each page when two things hold. The collected expression reads only the last atom of
the body (`post`), and the group columns only the literals before it (`page`), so every
group gets the same list: it is kept for that relation's rows and reused while they are
unchanged. And the list is read only where it is enumerated with a lower and an upper
bound on the position (`<` or `<=`, by an expression of values bound before the list):
only the positions inside the bounds are read, and none when the page starts past the
end. When the collected value determines the row (every column of the atom is a
variable or a constant, and each variable can be read back from the value, as from
`(0 - t, p, s)`), a write to the relation patches the kept list instead of dropping it.
For a relation of the state, such a list is kept without the rows (the carried state says
it is of the relation's facts), so the page right after a write reads neither the rows
nor the whole list, only the list up to the positions the write changed (the front, for
newest first) and the page itself.
Both are proved to give exactly the facts of the ordinary evaluation (`TopK.v`,
`topk_plan_out_eq`, `tk_patch_ok`); `runtime/test/topk_pages.ml` compares them with the reference
evaluator on pages at the start, middle and end, past the end, with ties and duplicates.
Other shapes (a window bound on one side only, the enumerated list built some other way,
several groups in one tick) are evaluated as written. A program with such a page and
aggregates keeps both: its aggregates are answered from their stores and its pages from the
kept lists in the same tick (`TopK.citick_go_aggtk`, [blog.ol](../bench/apps/blog.ol)).

### Recursion and strata

Rules may be recursive (reachability, role hierarchies), and the compiler orders them
into strata automatically. It rejects recursion *through* negation, aggregation or a
computed value, since those have no well-defined meaning. The verified checker re-checks
the strata the compiler picks.

### One solution per element: `x in e`

`x in e` in a rule's body gives one solution per element of the list `e`. `(k, x) in e`
names the parts of each element when they are tuples or records. With `enumerate(l)`,
whose elements are `(position, element)` pairs counted from 0, and `lines(s)` from
`std/text.ol`, a program can turn a block of text into a fact per line:

```
use "std/text.ol".
new_repo(rid * 100 + k, p, x) :- scanned(rid, p, out), (k, x) in enumerate(lines(out)).
```

This is not recursion, so there is nothing to prove about it stopping: a list is finite.
It is a body literal of the verified core (`Rules.LIn`), and the evaluator, the type
checker and the checkers all handle it:

- Evaluation is sound and complete against `x in e`'s declarative meaning (some
  element equals `x`: `Semantics.eval_body_sound`, `eval_body_complete`).
- A rule with it makes values, like `x = e` does, so recursion through it is rejected.
  `n(y) :- n(x), y in [x + 1]` would never stop, and is a compile error.
- For data flow (`to net` contracts), the list must be public, like a guard's condition,
  because how many solutions there are depends on it (`Flow.body_ni`).

The checker knows nothing about an element beyond its type, with one exception: in
`enumerate`, a position determines its element. Two solutions of `(k, x) in
enumerate(e)` that read the same list (the variables `e` reads are equal) and have the
same position `k` have the same element, so the same `x` (and the same parts of it, as in
`(k, a, b) in enumerate(pairs)`). That is what makes a key like this one provable, with
`scanned` and `tick` keyed `()`:

```
new_repo(rid * 100 + k, p, x) :- scanned(p, out), (k, x) in enumerate(lines(out)),
  k >= 0, k < 100, tick(rid), rid > 0, x != "", not repo(rid * 100 + k, _, _).
key new_repo(id).
```

Equal ids give equal `rid` and `k`, and the same `out`, so the same line `x`. The key
checker proves it (`Static.same_pos_hyps_hold`, from `enum_shape_unique`: the positions
in a list `enumerate` makes are distinct). Over any other list, two elements may agree on
a part and differ on the rest: `(k, x) in pairs` gives no key on `k`. So a property or
key that depends on an element's value otherwise is not proved from the rule alone:
state a property of the facts the elements come from, or of a view built from them.
`runtime/test/in_agrees.ml` checks lines, `enumerate` and lists of numbers against direct
computations on random states, and that keys on positions in `enumerate` are proved and
ambiguous ones are not.

## Expressions

Pure and total: every expression terminates.

- Arithmetic `+ - * / %`, comparisons `== != < <= > >=`, `&& || !`, string `++`.
  Division rounds down, and `x / 0` is `0` and `x % 0` is `x` (as in Lean, Isabelle and
  Rocq): every expression has a value. Since that can quietly make a number the program
  did not mean, the compiler proves each divisor nonzero where it is divided by: from
  the rule's body (`d != 0`, `d > 0`) and the `if`s, `let`s and `match` cases on the way
  to the division, with functions inlined (`if n == 0 then 0 else 100 / n` is fine). A
  division it cannot prove is a `WARNING` naming its line, and `--strict` rejects it.
  `safe_div(x, d)` and `safe_mod(x, d)` are `option<int>`: `none` when `d` is 0, so the
  program says what that means. For explicit Wasm 62-bit range safety (`[-2^62, 2^62 - 1]`),
  `checked_add(a, b)`, `checked_sub(a, b)`, `checked_mul(a, b)`, and `checked_neg(a)`
  return `option<int>` (`none` on overflow), and `ol check --check-overflow` statically
  checks all integer arithmetic against the 62-bit bound.
- `if c then a else b`, `let x = e in body`, `match e with ...`, `fold`/`foldl` may appear directly as operands without outer parentheses: `"<b>" ++ if done then "yes" else "no" ++ "</b>"`.
- `fold list from init with (x, acc) => body`: a right fold, so
  `fold rows from "" with (r, s) => r ++ s` keeps the order.
- `foldl list from init with (x, acc) => body`: a left fold (element first, accumulator
  second, matching `fold`), equivalent to `fold rev(list) from init with (x, acc) => body`.
- Strings `"..."` or `'...'` (the same string either way) take the escapes `\n`, `\t`, `\r`,
  `\e` (escape, for terminal sequences), `\"`, `\'` and `\\`. Single quotes suit HTML, whose
  attributes use double quotes: `'<a href="/n/' ++ show(id) ++ '">'`.
  `"""..."""` is raw (no escapes, any lines), handy for embedding a page or script.
- Lists `[a, b]`, `x :: xs`, empty list `[]` (or `nil<T>`), tuples `(a, b)` with `.0` / `.1`.
  `[]`, `none`, `ok(x)` and `err(e)` infer their missing type parameters from surrounding
  annotations (return types, relation columns, sibling branches, or fold seeds); in rule
  bodies `some(pat) = e`, `ok(pat) = e` and `err(pat) = e` unwrap options/results and
  support tuple/wildcard patterns. Contextual keywords (`from`, `by`, `match`, `state`,
  `input`, `output`, `view`, `next`, etc.) may be used as column, record, form, and
  variable identifiers.
- Builtins: `show(int)`, `escape(str)` (HTML-escapes; proved never to output `<`),
  `len(str)` (and `len(list<T>)`), `starts_with(s, prefix)`, `join(list<str>)`, `int(str)` (an `option<int>`:
  `some(n)` only when the text is `n` written out, as `show(n)` writes it, so `"12x"`,
  `"007"`, `"-0"` and `""` are `none`; `some(n) = int(s)` also tells the checker
  `s == show(n)`; in a sandbox, whose Wasm holds the integers from -2^62 to 2^62 - 1, a
  number past them is `none` too, in `int(s)` as in a route's `{id: int}`), `chars(str)` (the
  string's bytes, each as a one-character string, for string processing with `fold`),
  `lower(str)` and `upper(str)` (ASCII letters only), and `length(str)`: the number of
  characters (code points), where `len(str)` is the number of bytes. Every string a
  program receives is UTF-8 (`Platform.text_ok`: an input fact whose text is not is no
  fact, and a request whose text is not gets a 400), so `length(name) <= 16` limits a
  name to 16 characters however they are written.
- Byte strings, for parsing text without a `fold` over `chars` (which builds strings a
  byte at a time). Positions count bytes from 0; every one gives a value for every input:
  - `slice(s, i, n)`: the bytes at positions `i` to `i + n - 1` that `s` has (the window
    cut down to the string), so `slice("hello", 1, 3)` is `"ell"`, `slice("hi", 1, 9)` is
    `"i"`, `slice("hi", -1, 2)` is `"h"`, and a window outside the string, or `n <= 0`, is
    `""`. Slices of neighbouring windows join up: `slice(s, i, n) ++ slice(s, i + n, m)` is
    `slice(s, i, n + m)` for `n, m >= 0`.
  - `slice_chars(s, i, n)`: the same, counted in characters as `length` counts them (a
    byte that does not continue a UTF-8 sequence, with the continuation bytes after
    it), for splicing text at columns: on valid UTF-8 it never cuts a character in half.
    Stray continuation bytes before the first character belong to none and are dropped.
  - `byte(s, i)`: the byte at `i`, from 0 to 255, or `-1` if there is none (negative `i`,
    or at or past the end); `from_byte(n)`: the one-byte string of `n` for 0 to 255, and
    `""` for any other number. `byte(s, 0) == 27` tests for an escape, as `"\e"` does.
  - `find(s, sub, from)`: the first position `p >= from` at which `sub` occurs in `s`, or
    `-1`; `find(s, sub)` is `find(s, sub, 0)`. A negative `from` searches from 0. The empty
    string occurs at every position from 0 to `len(s)` (the end included), so
    `find(s, "", k)` is `k` for `0 <= k <= len(s)`.
  - `split(s, sep)`: the pieces between the occurrences of `sep`, taken left to right
    without overlapping: one more piece than there are occurrences, so
    `split("a,,b,", ",")` is `["a", "", "b", ""]` and `split("", ",")` is `[""]`. An empty
    separator does not split: `split(s, "")` is `[s]`. Joining the pieces with `sep` gives
    back `s` (`Expr.split_l_join`, proved).
  - `repeat(s, n)`: `s`, `n` times; `""` for `n <= 0` (for padding: `repeat(" ", w -
    len(s))`). Its result is `n` times as long as `s`, so bound `n` when it comes from
    outside.
  - `rev(list)`: a list reversed (any element type, linear). `fold` takes a list from its
    last element; `fold rev(l) ...` takes it from its first, for a pass that carries state
    left to right (a parser's state, a line number), and `rev` of the list it built puts
    that back in order. `examples/textproc/csi.ol` parses `ESC [ row ; col H` sequences and
    the fields of lines this way.

  These names are built in: a program's function cannot take one. The property checker
  treats them as opaque (it knows `byte` and `find` give integers, and evaluates them on
  constants).
- Crypto, as lower-case hex: `sha256(s)` (64 digits), `hmac_sha256(key, msg)`
  (HMAC-SHA256), and `password_hash(password, salt)` (PBKDF2-HMAC-SHA256 with 210000
  iterations, a 32-byte key: for storing passwords; give each its own salt, such as
  the id of the tick that sets it). They are defined in `theories/Crypto.v` (FIPS 180-4,
  RFC 2104, RFC 8018) and computed by digestif. Like any expression they are opaque to the
  property checker, which only knows that equal inputs give equal outputs. A
  `password_hash` takes about a third of a second, so hash a password once (when it is
  set, and when someone logs in), not on every tick; for a session, store
  `sha256(token)` and compare that.
- Build big strings with `join`, not repeated `++` (strings are immutable, so a `++`
  chain inside a fold copies the growing string every step):
  `join(fold rows from nil<str> with (r, acc) => r.1 :: acc)`.
- Functions: `fn name(x: T, ...) = expr.` and generic functions `fn name<T, U>(x: T, y: list<U>) = expr.`
  Type parameters are inferred at each call site and monomorphized by inlining; functions
  may call other functions and may not recurse.
- A constant is a function without parameters: `fn admin() = "admin".`, read as `admin()`.
  In a rule or a property its bare name is a compile error (`role(u, admin)` would name
  each role, not compare it), unless the rule takes the constant first (`admin = admin()`).
  The same holds for a module's value parameter, inside the module.
- `u8_at([3, 7, 255], i)` indexes an immutable table of literal bytes. Index 0
  returns 3. Any index outside the table returns -1. Write an
  empty table as `nil<int>`. Packing happens at compile time. Each Wasm lookup
  checks the index before narrowing it to a memory address and reads at most
  one byte. The operation preserves the instance's memory and allocation pointer.
- `bounded_iter(limit, initial, accumulator, done, next)` evaluates `initial`
  once. It binds `accumulator` in the last two expressions. If `done` is true,
  it returns the current value immediately. Otherwise it evaluates `next` and
  continues. After `limit` advances it returns the last value. The limit is
  an integer literal from 1 through 64. The accumulator can be a record.

  This binary search returns the first index whose entry is at least `target`,
  or 8 when all eight bytes are smaller. Each advance halves the remaining
  range. Four advances suffice even for a target smaller than the first byte.

  ```ol
  fn lower_bound(target: int) =
    let r = bounded_iter(4, (lo: 0, hi: 8), a, a.lo == a.hi,
      let m = (a.lo + a.hi) / 2 in
      if u8_at([3, 7, 7, 19, 33, 81, 128, 255], m) < target
      then (lo: m + 1, hi: a.hi) else (lo: a.lo, hi: m)) in
    r.lo.
  ```

  The compiler expands small iterations to existing `let` and `if` expressions
  and limits their combined source expansion to 65,536 tokens per parser input.
  The sandbox verifier recomputes the reference tick-cost bound, including
  the cost of evaluating the guard and the step body. The Wasm host enforces
  the configured linear-memory ceiling at runtime. See [artifact certificates](artifact-certificates.md).
- A `stack` expression gives an inline function private, fixed-size integer
  storage. This example counts votes for choices A through J in eight bytes
  of a string. `count_votes("/ABBCJBBB", 1, 1)` counts votes for B and returns 5.

  ```ol
  fn choice_at(s: str, i: int) = byte(s, i) - 65.
  fn count_votes(s: str, start: int, choice: int) = stack bins[10] {
    for i in 8 {
      let option = choice_at(s, start + i).
      bins[option] = bins[option] + 1.
    }
    return bins[choice].
  }.
  ```

  All cells start at zero. Indices start at zero too. An out-of-range read
  yields zero. An out-of-range write evaluates its integer value once and
  leaves the cells unchanged. This lets the histogram ignore unknown choices and
  positions past the end of the string. See the [complete HTTP example](../examples/algorithms/histogram.ol).

  The capacity and each `for` limit are integer literals from 1 through 64.
  `for i in 8` visits 0 through 7 in order. Loops may nest. A `let` inside
  a loop belongs to that iteration. Use `if condition return value.` to
  leave the entire stack block early. Finish the block with `return value.`
  The result may have any OL type. The scratch array itself has no address
  and cannot be returned. Stack expressions may call ordinary OL functions.

  Scratch storage uses scalar Wasm locals. For arrays with computed writes,
  the compiler can keep a history of index/value pairs. Each write adds one
  pair. A read searches the earlier writes newest first and returns zero if
  no valid entry matches. The compiler also supports one local per cell.
  In that layout, literal indices select a cell directly and computed reads
  on arrays of eight or more cells check the bounds and then use binary
  search. Computed writes in that layout visit every cell.

  Loops are unrolled. The compiler chooses the write history when its
  estimated expansion fits within the cost of the per-cell layout. Neither
  layout uses Wasm linear memory for scratch storage.
  Strings, lists, and other values used by the function follow their
  usual allocation rules. The compiler limits each block to 4,096 expansion
  units and charges it against the same 65,536-unit budget as `bounded_iter`.
  Sandbox admission counts the lowered code in the reference tick bound.
  When checking a key on deeply nested expressions, the prover first tries
  to establish that equal inputs give equal output columns. It tries the
  full value equations when that check needs more information. Artifact
  issuance applies its usual proof and
  [certificate limits](artifact-certificates.md).
- **HTML** is a type of its own, `html`, so a page cannot take text from outside without
  escaping it. An `html` value is made from text the program itself writes (string
  literals, joined with `++` or chosen by `if`), `text(s)` (`s` escaped), `raw(s)` (`s`
  as it is: HTML the program says it trusts, in plain sight for a reviewer), and `++`
  and `join` of `html` values. `"<li>" ++ title`, with `title` a `str`, is a type error
  that says to write `text(title)`. Declare a reply's body as `html`
  (`output response(rid: int, status: int, ctype: str, body: html)`, as
  `examples/todo/todo.ol` does) and every page it sends is built this way. In the core an
  `html` value is a string; inputs cannot have `html` columns.

### What is written out, and its limits

Types, `fn` calls, one-rule views and the parts of a page are written out where they
are used, so a few lines that each use the line before twice double at every level. The
compiler stops with an error instead of running out of memory. The limits are ten times
or more what the largest programs so far need:

| what | limit |
| --- | --- |
| a type, with the types, newtypes and enums it names | 10,000 parts, and it cannot contain itself |
| the expressions of a rule, with its `fn` calls | 1,000,000 nodes, and 25,000,000 for a program |
| a condition of a property, with its `fn` calls and `let` values | 20,000 nodes |
| a value the compiler works out (`init`, constants) | 100,000,000 steps or bytes |
| views made for one rule's `not (...)` groups | 1,000 |
| uses of parts in a page, counting parts inside parts | 20,000 |

What helps is to keep the result of a part in a view, and read the view. A rule whose
cost bound is too long to write out is compiled with a warning; its bound still holds.

## Properties

A program states what is true of its relations, and the compiler proves it. A property
that cannot be proved is a compile error, like a type error. Nothing is checked or
rolled back at run time.

```
always cell(x, y, z, k) =>
  x >= -48 && x < 48 && z >= -48 && z < 48 && y >= 1 && y < 40 && k >= 0 && k <= 8.
always ws_send(rid, c, text) => player(c, _) || joined(rid, c, _).
always todo(id, title, done) => title != "" && len(title) <= 200.
```

`always R(x, ...) => ...` says every `R` fact satisfies the right-hand side:

- **Conditions** on its columns: any boolean expression, including function calls.
- **Facts that must exist** in the same tick, like `player(c, _)`. Their arguments are the
  property's columns, constants or `_`.

The two kinds combine with `&&` and `||`. A required fact cannot be negated. A property
of a `state` relation can only constrain its own columns, because state is kept for the
next tick and the other facts of this tick are not.

There are no assumptions. The platform's input facts are computed inside the verified
core from the raw event (see the platform section below), and their properties are
theorems: for example, every `ws_arg` has `0 <= pos < 64` and a non-empty word.
`ol check` lists the ones that apply to a program, and proofs may use them. A program
cannot state properties of an input relation itself.

**What is proved.** `Platform.reach_ev_props` and `Platform.reach_ev_outputs` cover every
run that starts from the initial facts, through any sequence of events from any client:

- every state satisfies every property;
- every fact of every tick, the outputs included, satisfies every property.

The required facts are looked up in that tick: the theorems name the facts the tick
actually computes from the state and the event's inputs, not just some set that contains
the outputs.

**How it is proved.** The verified checker `props_ok` works one rule at a time. For each
rule that produces `R` facts, it shows that the facts satisfy `R`'s properties. It uses:

- the rule's conditions;
- the patterns it matches;
- the `always` properties of the facts it reads (for state, the property
  carried over from the previous tick: induction over ticks);
- the property itself, for a recursive rule (induction over the derivation).
- what the platform proves about the inputs it reads.

A required fact must be one the rule reads. The reasoning is a decision procedure for
`&&`, `||`, `!`, `if`, equalities, congruence (`a == b` gives `len(a) == len(b)`, and
`f(a, b) == f(c, d)` when `a == c` and `b == d`, by congruence closure:
`Props.theory_cc_sound`) and linear integer arithmetic. Fourier-Motzkin elimination is sound over the integers; it
is complete only over the rationals. Known remainders also propagate through
addition, subtraction, multiplication and negation for a fixed nonzero modulus
(`Props.mod_eval_ok`). For example, `always n % 2 == 0` is preserved by updates
to `n + 2`, `n - 2`, or `n * 2`. Nonzero residues and negative moduli work too.
This is partial modular reasoning, not a complete solver for division or
arbitrary modular equations; an unresolved remainder is reported as a checker
limitation rather than evidence of a reachable counterexample.

An expression it cannot take apart (a `fold`, a `match`, a list, a function that uses
them) is an opaque term to it: the expression, applied to the values of its variables.
It knows two things about one:

- the same expression of equal values is equal. That holds across a rule and a property,
  though the compiler names an inlined function's variables differently in each
  (`Props.anorm`: bound variables are compared by position);
- once its values are known constants, it is computed.

So a rule with the condition `visible(n) > 0` (`std/text.ol`: how many characters are
not white space) proves `always visible(name) > 0` of the facts it makes, and that
property rules out `name == ""`, since `visible("")` is `0`. What it does not know is
how two different expressions relate: that `squash(s) != ""` implies `visible(s) > 0`
needs a condition that says so.

The compiler also checks the `init` facts directly. When the server opens an existing
database, it checks the stored state against the properties as well. That state may
have been written by an earlier version of the program, and the server refuses to
start if it breaks them.

**When a property is not proved,** the compiler names the rule and the case it cannot
rule out. Here, an edit with `k == 9` would be stored:

```
voxel.ol:54:1: cannot prove this property:
    always edit(rid, x, y, z, k) => in_world(x, y, z) && k >= 0 && k <= 8.
  The rule at line 127 produces edit facts:
    edit(rid, x, y, z, k) :- cmd(rid, c, "set"), ..., num(rid, 4, k), in_world(x, y, z), k >= 0.
  and nothing rules out a case where:
    k == num#4.n
    0 <= k
    edit.k == k
    edit.k > 8
```

There are two fixes. Add the missing condition to the rule, or state a property of
something the rule reads.

**Lemmas about views are inferred.** Before checking, the compiler guesses a property
for each view from its rules: the conditions each rule puts on the head's columns, and
what is known of the facts it reads. The verified checker then proves each guess like
any stated property; guesses it cannot prove are dropped. `ol check` lists the ones it
proved under "inferred". Stating a property of a view by hand is only needed when the
inferred one is too weak.

State the bounds themselves in a property rather than calling the function that
enforces them: a property that says `in_world(x, y, z)` changes whenever `in_world`
does.

`ol check` lists every property with the number of rules that prove it.

### The cost of proving

Each proof is a case split, and it can grow quickly: a relation written by many rules,
properties with `||` of the facts a rule reads, and many `not` literals all multiply
the cases. The checker has a budget of steps per proof (1000000 by default, counted over the whole case split). A proof that
runs out is never treated as proved, and the compiler says that it gave up rather than
showing a case:

```
cannot prove key cell(x, y, z): gave up proving it for the rules at lines 129 and 129 after 60 steps:
  the case split grew too large. Raise the budget with --check-budget N, or make the proof
  smaller: split the relation, or state narrower properties of what it reads.
```

Two kinds of program that used to make the case split explode no longer do:

- **Arithmetic over values with `||` properties.** Suppose `always s(x) => x == 1 || x
  == 2 || x == 3` holds for six relations and a rule adds their values up. The checker
  once split into every combination (3^6) and gave up after a minute. It now first takes
  in the bounds each disjunction implies, whichever option holds (here `1 <= x` and
  `x <= 3`: `Props.new_bounds`). Comparisons with constants usually settle the
  arithmetic with no split at all. Twelve such values take 0.3 s.
- **Many rules writing one relation.** A key proof for two rules used to take in every
  one-atom rule in the program reading the same facts, so each pair's proof grew with
  the number of rules. It now takes only the rules that make a relation the two rules
  negate (`Static.key_pair`), since only those can matter. 60 rules for one reply went
  from 45 s to 0.2 s, and 150 from giving up to 2 s. A key is symmetric, so each pair of
  rules is checked in one order only (`Static.tri_ok`). Each pair's obligation also
  carries only those rules (`Cache.pair_ob`), so its key in the proof cache stays small.
  The 150 rules now take 0.3 s.
- **Differences.** `y == z || y == z + 2` bounds the difference `y - z` (to 0..2), the
  same way bounds of a value are taken in (`Props.diff_bound`). For `==` this is done
  only when the checker knows the sides are ints. Ten such values summed went from 2.5 s
  to under 1 s.
- **Independent parts.** Before splitting, the checker sets aside the disjunctions that
  share no terms with the one it is about to split, and searches each group on its own
  (`Props.split_comp`). Properties of facts a proof does not need then add to its cost
  instead of multiplying it.
- **In parallel.** Batches of 32 or more proofs (the pairs of a key with many rules, the
  properties of many rules) are computed on worker domains first, and the checks after
  them find the results in the proof cache. `OL_PROOF_WORKERS=1` turns this off. It only
  pays off for large batches. A single heavy proof gains nothing, and runs slower on
  another domain, so smaller batches stay on one.

Fourier–Motzkin elimination, which decides the arithmetic, is what remains costly in
the hardest searches. Choosing at each step the variable whose elimination adds the
fewest constraints was tried, and measured slower overall: choosing costs more than it
saves.

`ol check` also predicts what each proof will cost before any runs, from the program's
shape (`Elab.estimate_costs`):
- the pairs of rules writing a relation, and their `not`s;
- the `||` alternatives of what each rule reads;
- the values one expression ties together, when their alternatives are ones the bounds
  above cannot settle (`x == y || x == y + 2`);
- the size of each rule.

It warns, before proving, about a proof predicted to take 2 s or more (`OL_WARN_SECS`),
or one with a rule of 5000 or more expression nodes (`OL_WARN_NODES`):

```
WARNING: likely slow to prove: property at line 45 (rule at line 44) (45:1), predicted 2.56 s of CPU;
  from properties of s0 with 2 cases (||); ...; arithmetic over 10 values with || properties (line 44)
```

`ol check FILE --estimate` proves nothing and lists every proof by its predicted time,
next to the time it took the last time it ran (from `.ol-cache/FILE.costs`). The
predictions are calibrated on programs built to make each kind of proof grow, and come
within about 2× of the measured times, but they are only predictions.

When it can, the message names the largest sources ("18 rules write response", "3
properties of player with ||"). If an inferred lemma about a view was dropped for lack of
steps, later failures say so, since that lemma may be what was missing.

`ol check` reports the CPU time all proofs took and the slowest one, and warns about any
single proof that takes 2 seconds or more (`OL_SLOW_SECS` changes the threshold), so a
proof that is growing gets noticed before it gives up. It also keeps each proof's time in
`.ol-cache/FILE.costs` and warns about one that now takes at least 0.5 s
(`OL_GROW_SECS`) and four times as long as it did the last time it ran: a refactor that
made a cheap proof's case split much larger shows up on the compile it happened in. `--check-budget N` on `ol check`
or `ol run` sets the budget: lower it in CI to fail fast, raise it for a hard proof.

Steps bound the size of a case split, not its time: one step can be slow when the rules are
large (a page template of hundreds of elements, big inlined functions), so each proof also
has a wall-clock limit of 60 seconds, and so does each search for an example that explains a
failed one. A proof that runs out of time is not proved, like one that runs out of steps,
and the message says which proof gave up and after how long:

```
cannot prove key node(kind, key): gave up looking for an example of why after 60 s (the time
  limit; OL_PROOF_SECS or --proof-secs N gives it longer)
```

`--proof-secs N` (or `OL_PROOF_SECS`) changes the limit; 0 turns it off. Explaining a key
that is not proved only looks at pairs of rules that could make the same key (rules that
write different constants in its columns cannot), as the verified check does.

Time limits make the result depend on the machine: a proof that finishes in 50 seconds
on a quiet workstation can run out on a loaded CI runner. `--deterministic` (or
`OL_DETERMINISTIC=1`), on `ol check` or `ol run`, drops every time limit: the one above,
and the CPU limit of the search for `eventually` certificates (`OL_LIVE_SECS`). Only the
step budgets bound the proofs, so the same program and the same proof cache give the same
result anywhere. Use it in CI, with `--fresh` when the cache is not part of the build. (A
proof the cache remembers was proved by this build's checker, possibly with a larger
`--check-budget`; failures are only reused under the budget they were found with.)

A proof can also run out of memory long before its time is up, a case split or an
elimination that doubles at every step. So the compiler watches its heap: over 3072 MB
(`--check-mb N` or `OL_CHECK_MB`; 0 turns it off) a proof gives up like one out of time,
and the message says which:

```
cannot prove this property: gave up proving it for the rule at line 180: it needed more
  than 3072 MB (the memory limit; OL_CHECK_MB or --check-mb N allows more)
```

A rule's cost bound that would need more is left out with a warning (`working out this
rule's cost bound needed more than 3072 MB`), and anywhere else the check stops and says
what it was working on, instead of being killed by the system with no message.

A key that fails often takes others with it: views read by many rules, and the keys of
state, are proved assuming each other. So the compiler shows in full only the keys that
fail even when every other declared key holds (the root causes), and lists the others
after them in one line:

```
cascade.ol:4:1: cannot prove key user(id): two user facts could agree on it and still differ.
  ...
and 2 more keys that would be proved if the one above were: uname(id), greet(rid, id)
```

Fix the ones shown in full. (When every failure depends on another, they form a cycle,
and all are shown.)

`OL_TRACE=1 ol check ...` shows on stderr what the checker works on: every proof as it
starts, the lemmas it guessed about views (kept and dropped), and for a key that takes
more than 5 seconds, the pairs of rules that took longest. Guessed lemmas and guessed
"at most one per tick" keys are optional, so they get a smaller budget
(`OL_INFER_BUDGET`, 5000 by default).

What keeps proofs cheap, in practice:

- **Name what a rule reacts to.** A rule that reads a view sees only the view's columns
  and properties, not its body. When two rules must not both fire, give each a fact that
  says why: the message it handles (`said(rid, c, "join")` from `ws_msg` and
  `ws_arg(rid, 0, name)`, one per tick), or the absence of what it creates
  (`not lobby(l, _, _)` beside a new lobby).

  The compiler does this for the common case itself: a view made of one rule (no
  `collect`, its head's arguments distinct names), read by a reply or a `next` rule, is
  unfolded there, so `adding(rid)` in a reply rule reads as the `request(rid, "POST",
  "/notes")` it stands for. A view read under `not`, named by a property, or read by
  another view keeps its name, since the checker relates those uses by it. Likewise
  next to `request(x, ...)`, `segment(x, ...)` and `form(x, ...)` the compiler adds
  `tick(x)` (the platform makes one `tick` per tick, with the request's id), so two rules
  that read requests are known to read the same one. `OL_NO_UNFOLD=1` and `OL_NO_TIE=1`
  turn these off. Neither is trusted: the checker proves the program they produce.
- **Bind computed values** (`nm = squash(n)`) and put conditions on the name: the checker
  knows two bindings of the same expression to equal variables are equal, even when it
  cannot see into the expression. A condition on the expression itself works too
  (`visible(basename(x)) > 0` with `basename(x)` a column): the compiler names the
  column, and the checker knows the expression is equal to itself.
- **Declare keys of small views** (`key gmode().`, `key mstate(mid).`): a rule that reads a
  view with a key gets equal facts for free instead of a case split over the view's
  lemma.
- **One aggregate rule per aggregate view.** Two `collect` rules for one view have no key;
  collect over a helper view instead.

### Properties across ticks

`always next` relates a new state fact to the tick that made it:

```
always next cell(x, y, z, k) => cell(x, y, z, k) || edit(_, x, y, z, k).
always next todo(id, title, done) => todo(id, title, _) || form(id, "title", title).
```

The left side is a fact of the next state. The right side is read in the tick that
produced it: the old state, the inputs and every view. The first line says a cell only
changes through an `edit`; the second says a todo's title never changes once set. Each
`@next` rule writing the relation is checked against the property, with the same
decision procedure and the same `always` facts as above (`theories/Temporal.v`,
`reach_next`).

## Outcomes: keys and answers

```
key todo(id).                                    // at most one todo per id
key response(rid).                               // at most one response per request
answers request(rid) by response(rid) || redirect(rid).   // every request is answered
```

In the relations' blocks ("Blocks"), the same reads `state todo(...) { key id. }`,
`output response(...) { key rid. }` and `input request(...) { answers rid by
response(rid) || redirect(rid). }`.

`key R(cols)` says no two `R` facts agree on `cols`. `answers S(c) by T(d) || U(e) ...`
says every `S` fact of a tick has a fact of one of the targets in the same tick with the
same value in that column. (A comma between the targets, the older spelling, still works
but is a warning: next to rule bodies it reads as "and".)

**A default answer.** `answers ... else` names the fact for a request no rule answers:

```
answers request(rid) by response(rid) || redirect(rid)
  else response(rid, 404, "text/plain; charset=utf-8", "not found").
```

Then every request is answered by construction, there is no catch-all rule to keep in
step with the routes, and routes can be written however reads best. The compiler routes
the program's own `response` and `redirect` rules through views (`answer_response`,
`answer_redirect`: their keys are `key response(rid)`'s, and messages name them), and the
default answers a request that has none. What is left to prove is that no two of the
program's rules answer one request differently.

Like properties, they are proved at compile time, and one that cannot be proved is a
compile error that shows two facts that could share the key, or a request no rule
answers. To keep an unproved one as a run-time check instead, say so:

```
checked key note(id).
```

An input can check a condition on each received fact:

```
input num(rid: int, n: int)
checked num(n) => n > 0 && n < 100.
```

Or put the checks in its declaration:

```
input num(rid: int, n: int) {
  checked n > 0 && n < 100.
}
```

The flat form can name all columns (`checked num(_, n) => ...`) or select fewer
columns by their declared names (`num(n)`). A block uses its declared column names.
Several `checked` lines all apply; `checked key rid.` can also enforce at most one
distinct fact per tick. `checked always COND.` is an alias in an input block.

These are **input contracts**: the host checks every condition and input key on
the decoded facts before evaluating any rule. One invalid fact rejects the entire
tick, including a batch with valid facts: no rules run, state changes, or outputs
are produced. Conditions are boolean expressions over that input's own columns.
The compiler uses the validated properties and keys as premises of its proofs:

```
input num(rid: int, n: int) {
  checked key rid.
  checked n >= 1 && n <= 99.
}
input instruction(rid: int, instr: str) { checked key rid. }
output out(rid: int, n: int) { key rid. always n >= 0 && n <= 100. }
out(r,n+1) :- num(r,n), instruction(r,i), i == "+".
out(r,n-1) :- num(r,n), instruction(r,i), i == "-".
```

Both output guarantees are proved without repeating the input range in the rules.
The contracts travel with the compiled program, including browser plans and server
artifacts. The entry checker is extracted from Rocq; `input_contracts_ok_sound`
proves that acceptance establishes every condition and key. Plain `always` on
arbitrary inputs remains an error. Existing port filters keep their filtering
behavior, but explicit input contracts reject a failing event before that filtering.

A `checked` outcome on derived facts or state is proved if it can be; otherwise extracted, verified monitors check
it on every tick, and if it fails the tick is rolled back and the client gets a 500
naming it. A server's client (`serve client`) runs the same checks in the browser: a
client tick that breaks a `checked` outcome is not applied.

To prove a key of a view or an output, the checker reads the rules that make it, and,
for a key the program declares, also the rules read through the views they read
(`Static.unfold_rules`, proved: `unfold_consequence`): a rule that reads `toggle(rid,
id)`, a view made from `request(rid, "POST", _), segment(rid, 0, "toggle"), ...`, is seen
to need that request. So two replies made by rules that read different routes' views
are seen never to meet.

A state relation can have a limit on how many facts the state holds of it:

```
limit todo 1000.                                 // at most 1000 todos
```

A limit is checked on what every tick commits. Outside a sandbox, a tick that would go
past it is rolled back, like one that breaks a `checked` outcome. In a sandbox it is part
of the state's quota (below). A sandboxed server's tick bound counts the relation's facts
as at most the limit, not the whole quota, so a limit lowers the bound. A program can
stay under its limit in its own rules: `count(count()) :-
line(_, _).` and `full() :- count(n), n >= 500.`, and a new line only when `not full()`.

Two outcomes are about the next state, and are checked on every tick (the static
checker reads the tick's facts, not the state the tick makes):

```
foreign tag(todo) references todo(id).   // every tag of the next state has its todo
promise add(rid) => next todo(id).       // every add makes the todo it names
```

`foreign S(c) references T(d).` says every `S` fact of the next state has a `T` fact with
its `c` as `d`. `promise R(c) => next T(d).` says every `R` fact of a tick has a `T` fact
in the state it makes: so a command that answers "done" and writes nothing is caught,
and its tick rolled back.

`ol check --report` lists the requirements: for each state relation, what keeps its
facts across ticks (`keep`, proved; `rebuild`; or `next` rules written by hand), what wins
when an update and a delete meet, its key, and the properties about it; for each request
or route, whether it is answered, and the properties about who may run it; for each
output, its key. Each is proved, checked on every tick, or NOT DECLARED, and `ol check`
warns about the undeclared ones (a state relation nothing carries over, requests
nothing says get a reply). Who may do what is whatever the program states as properties:
the report lists them, and says "anyone who sends the request" when there are none.

```
requirements (proved, checked on every tick, or NOT DECLARED):
  state todo: retention: keep (proved: ...); key todo(id): proved; an update and a delete of one key: prefer delete; properties: line 23, proved: ...
  route POST /toggle/{id: TodoId} => toggle: answers toggle(rid) by response(rid) || redirect(rid): proved; malformed: ...: proved; who may run it: no property stated (anyone who sends the request)
  requests of no route's shape: answers unrouted(rid) by response(rid) || redirect(rid): proved
  output response: key response(rid): proved
```

`runtime/test/requirements_checks.ml` breaks `todo`, `notes` and `shop` on purpose (no
retention policy, an unanswered request, another user's notes shown, deleted or written,
a negative price, ...) and checks that each break is caught. `ol check` lists every outcome as proved or as checked on every tick, and
warns when any is not proved. `ol check --strict` and `ol run --strict` reject such a
program, for deployments where everything must be proved.

`checked` is never added by the compiler: it cannot tell in general whether a failing
case can really happen. Instead, every "cannot prove" message (for properties too) says
which kind of failure it looks like:

- the case only involves what the checker reasons about completely (equalities,
  constants, facts present or absent, linear arithmetic): it can most likely really
  happen, so it is a bug to fix;
- or it names what the checker cannot see into: an expression it cannot translate (a
  fold, a template), the contents of an aggregate, a rule the answer checker cannot use,
  or multiplication of two variables. Then the case may be impossible for reasons the
  checker misses; state a property that rules it out, or mark the outcome `checked`.

Legitimate uses of `checked` are mostly the second kind, plus facts true for reasons
outside the program (an upstream service's unique ids). Even then, handling the case in
the rules is usually better: `not todo(rid, _, _)` turns a possible id collision into a
defined outcome instead of a 500.

**Keys** (`theories/Static.v`). For two rules that make `R` facts, the checker assumes
two solutions with equal key columns and derives that the facts are equal. It uses:

- everything the property checker uses;
- the keys of the inputs, proved from how the platform builds them
  (`platform_keys_hold`): each event makes one `request`, `ws_open`, ...;
  `segment(rid, pos)` and `ws_arg(rid, pos)` have one fact per position; `form(rid, key)`
  has one fact per field, because the first value of a repeated field counts;
- the keys already proved, and which facts must be absent (`not` literals);
- that a column computed by the same expression in both rules, from equal variables, is
  equal, even when the expression is opaque to it (a fold, a page template).

An aggregate's group columns are a key by construction. The checker also proves "at most
one fact per tick" for views where it can. Keys of state are proved by induction over
ticks (`tick_keys` for one tick, `reach_keys` for every run: the initial state is
checked and each tick keeps them), so a server also checks them on the state it loads
from its database.

A common shape for state that a request replaces: compute the new fact in a view, then
carry the old one over only if there is no new one:

```
view new_score(n: int, geo: int)
new_score(n, g) :- request(rid, "POST", _), segment(rid, 0, "score"), segment(rid, 1, sn), segment(rid, 2, sg),
  some(n) = int(sn), some(g) = int(sg).
next score(n, g) :- new_score(n, g).
next score(n, g) :- score(n, g), not new_score(n, _).
```

**Answers** (`theories/Answers.v`, `tick_answers`; `reach_answers` for every run). For a request fact, the checker
writes down when each target rule fires for it:

- the rule's pattern matched against the request, its conditions, and its `not`
  literals as facts that must be absent;
- the other facts it reads, as facts that must exist, and its conditions on their
  columns: for each fact asked about, the checker takes the first that answers it (its
  witness), and a rule whose conditions hold of the witnesses fires with them, so
  `room(name, cap, n), n < cap` is a condition on the room the request names
  (`room.n < room.cap` in messages). A variable the request does not give may appear in
  one fact only (two facts joined on it are not checked);
- for a rule that does not read the request, its head's key variable equal to the
  request's column.

It then proves that one of these conditions always holds. In the todo app:

```
response(...) :- items(rid, rows).                                   // GET /, some todos
response(...) :- request(rid, "GET", "/"), not items(rid, _).        // GET /, none
response(...) :- request(rid, "GET", p), p != "/".                   // 404
response(...) :- request(rid, m, _), m != "GET", m != "POST".        // 405
redirect(rid, "/") :- request(rid, "POST", _).
```

`items(rid, _)` either exists or not, and every method is GET, POST or something else.
When the proof fails, `ol check` names a request no rule answers. For an earlier version
of the epochs tracker, which had no 405 rule:

```
not proved, checked on every tick instead: answers request(rid) by response(rid) || redirect(rid)
  no rule answers a request where: method != "POST", method != "GET"
```

## Eventually: what must happen

Keys, properties and `answers` say what is true in every tick. `eventually` says what must
happen later, by a deadline:

```
eventually waiting(id, since) => words(id, _) || uncounted(id) by since + 10000 on clock.
```

Whenever the state has a fact `waiting(id, since)`, a `words(id, _)` or `uncounted(id)`
fact is made no later than the first `clock` tick whose time (`time(rid, ms)`) is at least
`since + 10000` and that commits (`eventually_met` is about the ticks that happen; it does
not make one happen). The platform sends a clock tick every second to a program that
declares `input clock(rid: int)`, so while those ticks commit, that is within about a
second of the deadline. Without `on clock`, the deadline is met by the first tick of any
kind at or after it that commits, and nothing makes such a tick come: with no events, a
goal may never be made. A tick that is rolled back (a `checked` outcome that fails, out of
fuel, a failed write) makes nothing, so it does not count.

The form is `eventually R(xs), conditions => G1(...) || G2(...) by DEADLINE [on EVENT].`:

- `R` is a state relation; its columns are named (a constant or `_` works too), and the
  conditions are about them.
- Each goal is a fact of the tick (a view, an output) or of the next state (for a state
  relation). Its columns are expressions of `R`'s columns, or `_`.
- The deadline is a time in milliseconds, computed from `R`'s columns, and is compared
  with the time of a tick (`time(rid, ms)`), not its id. The program must
  declare `input tick(rid: int)` and `input time(rid: int, ms: int)` (as `std/ws.ol` does).

The compiler proves two things about every tick, then `theories/Live.v` composes them over
any run of ticks (`eventually_met`):

1. **Persistence:** a tick from a state with `R(xs)` keeps `R(xs)` in the next state, or
   makes a goal.
2. **Deadline:** a tick at or after the deadline (and of the event named) makes a goal.

So a goal is made by the first tick at or after the deadline (of the event named) that
commits; `eventually_met` assumes such a tick comes, which `on clock` is for.

Each is shown by a certificate, a proof by cases about the tick's facts, which a small
checker verified in Rocq (`lcheck`) accepts or rejects. A certificate can:
- split on a condition;
- split on whether a fact like a pattern exists;
- derive a fact by a rule whose body holds (the tick's facts are closed under its rules,
  and the next state holds every consequence of the next rules);
- use the properties of a known fact (its required facts are false when known absent);
- ask which rule made a view fact (the tick's facts are the least model of its rules, so
  every view fact was made by some rule).

The compiler finds the certificates. It searches by cases, first trying the rules closest
to firing, and gives up after `OL_LIVE_SECS` seconds of CPU (20 by default). The search is
not trusted: only the verified check decides.

When it cannot prove one, it shows the case it could not close:

```
cannot prove this:
    eventually waiting(id, s) => words(id, _) || uncounted(id) by s + 10000 on clock.
  keeping it until a goal is made: in a tick where
    waiting(id, s)
    answered(answered#5.id)
    no words(id, _)
    no uncounted(id)
    no note(id, _)
    ...
  no rule could be shown to make words or uncounted.
```

In this case a count arrived for a waiting note that does not exist. `answered` then
stopped the waiting, but `words` (which required the note) was not made, and nor was
`uncounted`. Making `words` depend on `waiting` instead of `note` fixed it.

What helps a proof go through:

- **A timeout for everything that waits.** A port's handler, or a client, may never answer.
  A timer (`clock` and a deadline in the state) that ends the wait with a fallback outcome
  is what makes "eventually" true.
- **State the bounds the time arithmetic needs.** `always waiting(id, since) => since >= 0`
  lets the checker compute with the deadline.
- **Make the outcome depend on what is being waited for**, not on facts that only usually
  exist.

Examples:
- `examples/deadlines/jobs.ol`: every queued job either completes or times out within
  10 s on the host clock.
- In a multi-room lobby app: every lobby's results screen moves on by its deadline
  (`eventually stage(l, "results", r, e), e > 0 => go(l, _) || closing(l) by e on clock.`).

### Stuck states, tested: `ol fuzz` and `stuck_` views

What no `eventually` states yet (a desktop app's host has no `time`; a stuck state may be
a fact that should go, rather than one that should come) can be tested instead. A view
whose name starts with `stuck_` is a monitor: it must be empty once the app has been left
alone for a while.

```
// a tab shown working while its output has been quiet for two minutes
view stuck_working(id: int)
stuck_working(i) :- working(i, _), last_out(i, t), clock(ms), ms - t > 120000.
// a ping for a tab that is gone
view stuck_ping(id: int)
stuck_ping(i) :- unseen(i, _, _), not tab(i, _, _, _, _, _).
```

`ol fuzz FILE` compiles the program and runs seeded random sequences of events through it,
one event per tick as the host gives them, on the verified incremental tick. A few times
per sequence it forks a quiet period: no one acts and no process prints; the host only
finishes what the program asked of it (every command it ran ends, every process it stopped
reports so) and its clock ticks (`--quiet 40` ticks `--quiet-ms 5000` apart: 200 s). Then
every `stuck_` view must be empty. A monitor that is not, or a tick that runs out of fuel,
is reported with its events, shrunk (delta debugging) to a short sequence that still does
it, and the seed that reproduces it (`--seed N --runs 1`; `--watch rel1,rel2` shows how
those relations change along the shrunk sequence).

The events follow the program: the page is drawn and what it shows is acted on (buttons and
`data-click` elements, forms with their named fields, `data-keys`, `data-edit`,
`data-drag-out` and `data-drop`), now and then on the page as drawn a tick earlier; the
processes (`pty` facts) print, report, exit and stop; commands, files and folder pickers
are answered later, in any order, sometimes failing; windows open and close; and the app
quits and starts again now and then (`boot`: nothing it was waiting for survives, see
`--no-restart`). Strings come from the program's own constants and a few paths and words,
numbers from the state. `-v` says how often each event came and which state relations no
run reached (the parts of the program the runs did not explore). Because monitors are
checked only after a quiet period, they can be plain: `stuck_wt(w) :- wt_state(w,
Creating, _).` says that a worktree is never still being created once git has long
finished.

A fuzzed sequence is no proof: a monitor that stays empty says only that these runs did
not get stuck. One that can be stated with `eventually` is better proved.

## The HTTP platform

The runtime hands the verified core one raw event per tick: the request's method, target,
content type and body, or a WebSocket message, opening or closing. The core
(`Platform.inputs_of`) computes the input facts: it splits and percent-decodes the path,
parses the query string and url-encoded body, and splits messages into words. Only
reading and writing bytes, HTTP headers, and WebSocket framing stay outside it.

The server waits on its connections with epoll (Linux), so it holds as many as the
system allows, and a message costs the same with ten thousand connections open as with
a hundred (0.14 ms against 0.12 ms, one after another on one connection). It never waits
on one client: a request is read as its bytes come, and handled once it is whole; a
reply is written as the socket takes it. Connections stay open between requests
(HTTP/1.1 keep-alive) unless a request or reply says `Connection: close`. Limits: a
request's head is at most 64 KiB (431), its body `OL_MAX_BODY` bytes (8 MiB by default;
413); a request has at most `OL_MAX_FIELDS` (2000) form fields, its query's and its body's
together (413), and as many headers and cookies (431); it must arrive within 10 s of its
first byte (408); an idle connection lasts 30 s, and a reply must be taken within 30 s; at
most `OL_MAX_CONNS` connections (10000) are open, and fewer if the process may not open that
many files (`ulimit -n`, less some for the database and the ports). Past that a new
connection takes the place of the one that has waited longest for its client, of the address
that has most of those; if none waits, the new one is closed. `OL_MAX_CONNS_PER_ADDR` limits the
connections of one address (or IPv6 /64); it is off by default, since behind a proxy every
client has the proxy's address.
A WebSocket message is at most 1 MiB and must come whole within `OL_WS_MESSAGE_SECS` (30;
0 for no limit). Unfinished requests and messages together hold at most
`OL_MAX_TOTAL_INBUF` bytes (256 MiB).

| relation | role | contents |
|---|---|---|
| `request(rid: int, method: str, path: str)` | input | one per HTTP request; `rid` is unique forever |
| `segment(rid: int, pos: int, seg: str)` | input | non-empty path segments, from 0 |
| `form(rid: int, key: str, value: str)` | input | query string and url-encoded body fields; a field given twice keeps its first value |
| `header(rid: int, name: str, value: str)` | input | the request's headers, by lower-case name; a header given twice keeps its first value |
| `cookie(rid: int, name: str, value: str)` | input | the cookies of its `Cookie` headers (`name=value`, separated by `;`); the first value of a name counts |
| `random(rid: int, hex: str)` | input | 128 bits the platform draws for the request (32 hex digits), for session tokens; part of the event, so a replay sees the same bits |
| `response(rid: int, status: int, ctype: str, body: str)` | output | the reply |
| `redirect(rid: int, location: str)` | output | a 303 redirect |
| `response_header(rid: int, name: str, value: str)` | output | a header to add to the reply (`Set-Cookie`, `Cache-Control`, ...); several of one name are sent as several lines |

A request with no reply gets a 500, and so does one with several replies. `Platform.v`
computes `header`, `cookie` and `random` from the event, and `platform_keys_hold` proves
their keys: one value per header name and per cookie name, one `random` per tick. A
reply may not set the headers the platform sets itself (its length, type, location,
framing, `X-Content-Type-Options: nosniff`, which every reply has, and the sandbox's
policy); outside a sandbox it may set a `Content-Security-Policy` of its own. A header that breaks this, or whose value is not one
line, makes the reply a 500. A status is 200 to 599. A 500 of the platform's own does not
say why to the client, since the reason can name outcomes and facts: it gives the
request's number, and the reason is in the server's log under it (with `--dev`, in the
reply too). In a sandbox, a program may only add headers
that cannot send anything elsewhere: `set-cookie`, `cache-control`, `expires`, `vary`,
`content-language`, `content-disposition`, `last-modified`, `x-frame-options`,
`permissions-policy` and `etag` (no CORS, `Refresh` or `Link`). Like any input, a header or
cookie is a source a `to net` contract has to list to let it leave
(`header.value[name = "authorization"]`, `cookie.value[name = "sid"]`).

**Requests from other sites.** A form on any site can post to this server with the
visitor's cookies. So a request that is not a `GET`, `HEAD` or `OPTIONS` and comes from a page
of another site is refused (403) before the program sees it. Browsers say so in
`Sec-Fetch-Site`, or in an `Origin` that is not this server's; requests with neither
(`curl`, webhooks, other servers) pass. `ol run --allow-cross-origin-post` (or
`OL_ALLOW_CROSS_ORIGIN_POST=1`) lets them in, for an API that pages of other sites call.
A proxy in front of the server should pass on the `Host` it was asked for. A `GET` that changes
state is not protected.

`OL_HOSTS=app.example,www.app.example` names the hosts the server goes by: a request for
any other gets a 421 (except `/_ol/healthz`). Without it, a page of someone else's domain
that they point at the server's address can read the server as its own; set it for a server
that only its network's address protects, such as one on `localhost` or a LAN.

`examples/notes/notes.ol` keeps a session per browser: signing in stores
`session(token, user)` with a fresh `random` token, set as an `HttpOnly` cookie, and
`viewer(rid, user)` is the session a request's cookie names. Its properties prove that a
page only shows its viewer's notes, that no request changes or adds another user's, and
that only a note's owner removes it:

```
always shown(rid, id, owner, text) => viewer(rid, owner) && note(id, owner, text).
always next note(id, owner, text) => note(id, owner, text) || written(id, owner, text).
always removed(rid, id, owner) => viewer(rid, owner) && note(id, owner, _).
```

### Routes

A route decodes a request into its values, and its block holds the rules for those
requests:

```
newtype TodoId = int.
refine Title = str where len(value) > 0 && len(value) <= 200.

route POST "/add" form(title: Title) {
  add todo(TodoId(rid), title, false).
  redirect(rid, "/").
  bad: response(rid, 400, "text/plain", "a title is 1 to 200 characters").
}

route POST "/toggle/{id: TodoId}" {
  update todo(id, t, !d)                           :- todo(id, t, d).
  redirect(rid, "/")                               :- todo(id, _, _).
  response(rid, 404, "text/plain", "no such todo") :- not todo(id, _, _).
  bad: response(rid, 400, "text/plain", "bad request").
}

otherwise {
  response(rid, 404, "text/plain", "not found").
}
```

A request of the route's method and path whose values decode is one of its requests:
an `int` is its own decimal text (`int(s)`, so `/toggle/007` is not `7`), a `str` any
segment, and a newtype or refinement its base, with the refinement's condition. In the
block, `rid`, the path's `{name: type}` values and the form's fields are known in every
rule, decoded.

- **`bad:`** (one rule) or **`bad { ... }`** (several) is for a request of the route's
  method and shape whose values do not decode: a missing form field, a value that is not
  an int, a title too long. Only `rid` and the path's `str` values, which decode from any
  segment, are known there, so a reply can still look up what the request names:

  ```
  route POST "/items/{name: str}/add/{n: int}" {
    update item(name, q + n) :- item(name, q).
    response(rid, 404, "text/plain", "no such item") :- not item(name, _).
    bad {
      response(rid, 404, "text/plain", "no such item")   :- not item(name, _).
      response(rid, 400, "text/plain", "invalid amount") :- item(name, _).
    }
  }
  ```

  Naming another of the route's values there is a compile error that says it did not
  decode; use **`raw_<param>`** (e.g. `raw_id` for a path parameter `{id: int}`, or
  `raw_title` for a form field `form(title: Title)`) to access the raw unvalidated string
  (`""` if a form field was omitted) in `bad:` error responses. A route with nothing to
  decode has no `bad`.
- **`otherwise { ... }`** is for a request of no route's shape (another path, or another
  method). Rules inside `otherwise` can reference `method` and `path` directly (or read
  `request(rid, m, p)`), because the compiler proves `always unrouted(rid) => request(rid, _, _)`.
- Rules are a route's own as in any event block ("Blocks"): heads are written in full,
  and the rules of a block hold together with every other rule.

Behind a route block is a view of its requests, with the request's `rid` and the decoded
values, and a `#bad` view: `route_post_toggle_id(rid, id)` and
`route_post_toggle_id#bad(rid)`, named after the method and path; `unrouted(rid)` is
`otherwise`'s. Rules elsewhere can read them, and `route POST "/toggle/{id: TodoId}" as
toggle { ... }` names the view `toggle` (and `toggle#bad`) instead. A route can also be
declared on its own, `route POST "/toggle/{id: TodoId}" => toggle.`, with its rules written
at the top level reading `toggle(rid, id)`, `toggle#bad(rid)` and `unrouted(rid)`; that is
what a route block is written out to.

Each route's view has the keys `rid` and `()` (at most one fact a tick, since a tick has
one request), proved; so `update item(name, q + n) :- item(name, q).` in the route's block
proves its key. When the program declares its replies (`output response(...)`, and
`redirect` if it has one), the compiler adds `answers toggle(rid) by response(rid) ||
redirect(rid).` for each route's view, its `#bad` view (when it has a value to decode)
and `unrouted`, proved like any. So every command, every malformed request and every
unknown route has its reply, and the compiler says which one is missing. A route reads `request`, `segment` and (with
`form(...)`) `form`, which the program declares as inputs. `runtime/test/route_checks.ml`
sends requests of every kind through one.

### WebSockets

In a sandbox, browser upgrades must supply exactly one `Origin` matching the request's `Host`,
including its port, with an HTTP or HTTPS scheme. Foreign origins, `null`, paths,
user information and duplicate Origin/Host fields are rejected. Native clients may
omit Origin. This is an origin check, not client authentication.

A GET with `Upgrade: websocket` (any path) opens a connection, if the program declares
`ws_msg`. Each event on a connection is one tick, and the connection is named by the id
of the tick that opened it:

| relation | role | contents |
|---|---|---|
| `ws_open(rid: int, conn: int)` | input | a connection opened (`rid = conn`) |
| `ws_msg(rid: int, conn: int, text: str)` | input | a text message |
| `ws_arg(rid: int, pos: int, arg: str)` | input | the message split on spaces, from 0 |
| `ws_close(rid: int, conn: int)` | input | the connection ended |
| `ws_send(rid: int, conn: int, text: str)` | output | a message to deliver, after the tick's state is stored |
| `boot(rid: int)` | input | the first tick after the server starts (no connection survives a restart) |
| `tick(rid: int)` | input | every tick, whatever the event: one fact, so rules of different events can share it |
| `time(rid: int, ms: int)` | input | every tick: the platform's clock, in milliseconds, when the event arrived |
| `clock(rid: int)` | input | a tick every second, if declared |

A tick's `rid` names it: ids count up by one (from the clock's milliseconds when the state was
first made, so they never meet the small ids `init` facts use), so
they are unique forever: with `--db`, a restarted server goes on past every id the last one
can have given out, which leaves a gap of up to a few thousand. But they are not the time and do not say when what they name
was made. The time is `time(rid, ms)` (one per tick; `Platform.ev_time`), and several
ticks can share one. Timers are rules: store a deadline (a time), and compare it with
the time of a `clock` tick (`late(id) :- clock(r), time(r, t), waiting(id, s), t >= s + 10000.`).

### Typed messages

Rather than parsing text, a program declares its protocol:

```
from client set(x: int, y: int, z: int, kind: int).
to client placed(x: int, y: int, z: int, kind: int).
```

A `from client` message is an input relation `set(rid: int, conn: int, x: int, ...)`.
It has one fact per well-formed message the client sends. A `to client` message is an
output relation `placed(rid: int, conn: int, ...)`, and each of its facts is sent to
connection `conn`. Fields are `int`, `str` or `bool`. An `on` block ("Blocks") holds a
message's rules together:

```
on set(rid, conn, x, y, z, kind) {
  upsert cell(x, y, z, kind) :- player(conn, _).
  placed(rid, c, x, y, z, kind) :- player(c, _).
}
```

On the wire a message is its name, then each field after one space:
- an integer in canonical decimal (`-12`, never `012` or `-0`);
- a boolean as `t` or `f`;
- a string as its length in bytes, a colon, and the bytes (`5:alice`).

So strings can hold spaces or anything else. `theories/Protocol.v` proves:

- **`decode_encode`:** decoding an encoded message gives the same message back.
- **`encode_decode`:** whatever the decoder accepts is exactly the encoding of what it
  returns. Every message has one spelling, and malformed text (`set 1 2 x 4`,
  `set 01 2 3 4`, a missing or extra field, an unknown name) is no message at all: the
  program never sees it.
- **`decode_typed`:** decoded fields have the declared types.

`Platform.client_message` ties this to the program: a client that sends a declared
message makes the program see exactly that fact. A program can still read the raw
text through `ws_msg` and `ws_arg`, but typed messages are the way to write one.

### Client programs

A server can serve a client program, written in ol too:

```
serve client "voxel_client.ol".
```

The client declares the other side of the protocol: `to server hello(name: str).` and
`from server placed(...)`, with no `conn` column. Its other inputs are what the player
does, and its outputs are what the page should draw. `ol check` and `ol run` compile the
client and prove its properties exactly as they do for the server. They also check that
the two agree on every message: the same names, and the same field types in both
directions.

Proving is part of compiling, and only happens there: `ol check` and `ol run` compile
the client and prove its properties once. The browser gets the result, the verified
core's program (rules, strata, declarations, initial facts) at `/client.olc`
(`runtime/artifact/olart.ml`), and runs it on `ol.js`: the extracted verified core (tick,
message codec, replicas) compiled to JavaScript by js_of_ocaml, with no parser, compiler
or checker in it. `ol.js` is about 150 KB (46 KB gzipped, served compressed); each file
has an ETag, so a reload only revalidates. The program's rules never see these requests.
The page loads the client and drives it:

```
const prog = OL.load(await (await fetch("/client.olc")).text());
handle(prog.tick({ dig: [[x, y, z]] }));   // { out: {...}, send: [...] }
ws.onmessage = e => handle(prog.receive(e.data));
prog.state("other")                        // rows of a state relation
```

`send` holds the messages to the server, already encoded by the verified codec, and
`receive` decodes with it. So both ends of the wire run the code `Protocol.v` proves.
The page's own JavaScript is left with drawing and with reading the mouse and keyboard.

Integers keep their exact meaning on the way in and out. An `int` comes back as a
JavaScript number when it is a safe integer (below 2^53 in size), and as a `BigInt`
beyond that. Going in, an `int` can be a safe-integer number, a `BigInt`, or a decimal
string. Anything else (`1.5`, `2 ** 60` as a double, `NaN`) throws instead of being
rounded to some other integer.

The voxel client proves, for example, that every request it makes is one the server
accepts: edits inside the world, names of 1 to 16 bytes, chat of 1 to 300 bytes, and
only once it is in the game. A server must still check everything itself, because
anyone can send it anything; the client's proofs are about this client behaving well.

### Pages drawn from facts

A client program can draw its whole page as facts, so what the page shows and what a
click does are part of the program, and its properties cover them:

```
output node(kind: str, key: int, parent: str, pkey: int, pos: int, tag: str)
output text(kind: str, key: int, value: str)
output attr(kind: str, key: int, name: str, value: str)
input  click(rid: int, kind: str, key: int)
input  submitted(rid: int, kind: str, key: int)
input  field(rid: int, name: str, value: str)
```

An element is named by `(kind, key)` and sits under the element `(parent, pkey)`, or
under `"root"`; `pos` orders it among its siblings. `text` is the element's text, before
its children. Rules derive these facts from state every tick, so the page is a function
of the state:

```
node("row", i, "list", 0, i, "li") :- todo(i, _, _).
attr("row", i, "class", if d then "done" else "open") :- todo(i, _, d).
text("label", i, t) :- todo(i, t, _).
toggle(rid, i) :- click(rid, "check", i), todo(i, _, _).
```

Writing those rules by hand is tedious, so a page is usually a template, which the
compiler turns into exactly such rules:

```
page {
  <main>
    <h1>todo</h1>
    <form #new class="add">
      <input name="title" placeholder="What needs doing?" maxlength="200">
      <button>Add</button>
    </form>
    <ul>
      {for todo(i, t, d)}
        <li #row[i] class={if d then "done" else "open"}>
          <button #check[i] class="check">{if d then "✓" else ""}</button>
          <span class="title">{t}</span>
        </li>
      {/for}
    </ul>
    <footer>
      <span>
        {for open_ids(ids)}{show(count(ids))} open{/for}
        {for not open_ids(_)}nothing open{/for}
      </span>
    </footer>
  </main>
}
```

- `#name` gives an element its kind, the name rules use for it (`click(rid, "check", i)`);
  `#name[expr]` also gives it a key. An unnamed element gets a kind from its place in
  the file and its parent's key.
- `{for literals} ... {/for}` puts a rule body in front of everything inside it: atoms,
  `not`, and conditions, as after `:-`. `{if cond} ... {else if cond2} ... {else} ... {/if}`
  adds conditional branches (with `then` after the condition, `{if c then a else b}` is an
  ordinary expression; the condition may itself hold one, as in `{if if a then b else c}`).
  Single-quoted strings `'...'` work inside `{...}` interpolations, and bare `<` in text
  (such as `<p>x < 5</p>`) is treated as literal text unless followed by a tag name or `/`.
  An element repeated by a `{for}` must have a key, and the compiler says so if it has none;
  an `{if}` repeats nothing, so what it holds needs no key of its own.
- `{with literals} ... {/with}` is a `{for}` that draws what it holds at most once, with
  the values the literals bind: `{with here(w, p), project(p, name, _)}`. What it holds
  keeps the key from above, as under an `{if}`. If the literals could match twice, the
  page would have two elements with one kind and key, and the page's key proof refuses
  the program, so a `{with}` says, where a reader sees it, that nothing repeats there.
- `attr="text"` or `attr={expression}`; an attribute with no value is `""`.
- Text and `{expression}`s inside an element are its text: runs of white space are one
  space, the ends are trimmed, and white space across a line break is layout. Text under
  a `{for}` is a text fact of its own, so alternatives like the two in the footer are
  fine as long as the checker can tell they never hold at once (here: a fact exists, or
  it does not).
- A program with a `page` block gets the six page relations declared for it.

The template is only a shorthand: the rules it makes go through the compiler and the
verified checker like any others, and errors point back into the template.

#### Parts

A page can be built from parts, each declared where its feature is, in any file the
program uses:

```
// app/changes.ol
part changes-tab(p: int, g: int) {
  <section #changes[p] class="changes">
    <header #chhead[p]>{for group(g, label: l, ..)}{l}{/for}</header>
    {for drow(g, k, ..)}<div #drow[k]>...</div>{/for}
  </section>
}

// app/page.ol
page {
  <main class="main">
    {for showing(p, t), ptab(t, kind: ChangesTab, g: g, ..)}<changes-tab p={p} g={g}/>{/for}
  </main>
}
```

- A part's name has a `-` in it, as a custom element's does, so it is never taken for
  an HTML tag. `<changes-tab p={p} g={g}/>` draws the part there: its elements, under the
  element that holds the tag, in the tag's place among its siblings.
- Its parameters are bound to the tag's values (`p={...}`, or `p="text"`); every one
  must be given, and the tag takes nothing else. A part reads the program's facts with
  its own `{for}` and `{with}`, like the page.
- Its variables are its own: a part that names `k` inside does not see the page's `k`.
- Parts use parts; a part that uses itself, directly or through others, is an error.
- With a widget (`widget "x.js".`), a tag with a `-` that names no part is one of the
  widget's custom elements, as before; without one, it is an error (no such part).
- It is only notation: each use is written out into the page's rules before anything is
  checked. A part used in several places gives its elements keys that tell the uses
  apart (inside a `{for}`), or the page's key proof says which ones it cannot.

The renderer, `ol-dom.js` (served with `ol.js`), makes the DOM match the facts and
reports a click on a button, link, checkbox or `[data-click]` element as `click`, and a
form's submission as `submitted` plus a `field` for each named field (a form with
`data-native` is left to the browser: a file upload to the blobs port). A link with an
`href` is followed like any link (unless it has `data-click`). It holds no application
logic: a page needs no JavaScript of its own.

A client program that declares them also gets, on every tick:

| relation | contents |
|---|---|
| `tick(rid: int)` | the tick, once |
| `now(rid: int, ms: int)` | the browser's clock (the page then ticks every second) |
| `param(rid: int, name: str, value: str)` | the page URL's query parameters (the first value of each) |
| `stored(rid: int, key: str, value: str)` | what the program saved in this browser, with `output store(rid: int, key: str, value: str)` (an empty value forgets the key) |
| `random(rid: int, hex: str)` | 128 fresh random bits from the browser's crypto |
| `connected(rid: int)` | the connection to the server opened, or reopened |

For editors, a program can also follow text fields, keys and files:

| relation | contents |
|---|---|
| `edited(rid: int, kind: str, key: int, value: str, start: int, end: int)` | the text and selection of a field drawn with `data-edit`, after a pause in typing (150 ms) and always before any other event, so a tick never sees stale text |
| `keydown(rid: int, kind: str, key: int, combo: str)` | a key the element lists in `data-keys` (`"mod+b enter shift+tab"`; `mod` is Ctrl, or Cmd on a Mac). The key does nothing else, and the tick also has the element's `edited` fact |
| `file(rid: int, kind: str, key: int, name: str, data: str, w: int, h: int)` | a file chosen in an `<input type=file>`, or pasted or dropped on a `[data-files]` element, as a `data:` URL; with `data-max-px="N"`, an image larger than N pixels (or 500 kB) is scaled down to a JPEG. `w` and `h` are an image's size, 0 otherwise |
| `output set_text(rid: int, kind: str, key: int, value: str, start: int, end: int)` | replace a field's text and selection; only the part that differs is replaced, through the browser's own editing, so undo still works |

Selections are byte offsets into the UTF-8 text, the way `sub`-style folds over `chars`
count, not JavaScript's UTF-16 indices.

The browser runtime gives at most one `tick`, `click`, `submitted`, `now`, `connected`,
`random`, `edited`, `keydown` and `file` fact per tick, and one `param` or `stored` value
per name; the checker uses these as keys of the inputs. When a tick changes the program's own state (a toggle, a
selection), the page draws the next tick at once.

Standalone programs in the browser playground use these same input keys, even
without messages to a server. Rules for `click(_, "up", _)` and
`click(_, "down", _)` therefore cannot fire in one tick; no negated click guard
is needed. Rapid clicks are separate ticks. Both `OLPlay.load` and `OL.load`
check the browser input keys before evaluating every tick, including direct calls
to `prog.tick` and the extra inputs to `prog.receive`: a conflicting batch is
refused without changing state or sending outputs. This also covers text and
precompiled-plan loads, text fallback when a plan is rejected, and `prog.fresh()`.
The compiler and runtime share the browser contract table; existing artifacts
need no format migration. Declared incoming messages use their platform keys too. This does
not limit a tick to one input fact overall: a form submission can include its
distinct fields, and a key press can include the edited text. Plain server
compilation does not acquire browser assumptions.

A link the program draws to its own page with other query parameters (`<a href="?screen=settings">`) is
followed in place: the URL changes, the program sees its new `param` facts, and nothing loads again. So
is a link to a sibling instance's page (`../other/`, when the page's `ol-base` is relative, as on
Cloudflare): the program starts afresh, connected to that instance. Back and forward do the same. Any
other link is the browser's, as is one opened with a modifier key, in another target, or a download.

A field with `data-submit` submits its form when it changes (a `<select>` that filters a
list needs no button). An `<iframe>` shows an `http(s)` page or a path on this server,
always sandboxed by ol-dom (the program cannot set `sandbox` or `srcdoc`).

An attribute the browser reads by presence (`checked`, `selected`, `disabled`, `open`,
`autofocus`, `required`, `multiple`, `readonly`, `hidden`, ...) is absent when its value
is `"false"` and present otherwise, so `selected={pressed(cur, "x")}` marks one option.

Siblings are in the order of the template, and the elements one place in it repeats
follow their keys; `order={e}` (0 to 999999) orders them otherwise, for example by rank.
So `{for item(i, t)}<dt #term[i]>...</dt><dd #def[i]>...</dd>{/for}` draws every `dt`,
then every `dd`: to keep each pair together, put it in one element (`<div #pair[i]>`).

What the compiler proves about a page:

- its keys, required whenever these relations are declared: one element per
  `(kind, key)`, one text per element, one value per attribute. A constant kind per rule
  keeps them easy to prove;
- the program's own properties of what the page does, for example
  `always toggle(rid, id) => todo(id, _, _)` (only todos that exist are toggled, whatever
  the page reports) or `answers todo(id) by node(key)` (every todo is on the page).

What the renderer guarantees by construction: text is never parsed as HTML; event
handler attributes, `javascript:` URLs and script-like elements are refused; elements
whose parents do not lead to the root are not shown.

The renderer retains one effective page per root. Repeating the same `node`, `text`
and `attr` facts (even in a different order) is a DOM no-op: no element, attribute,
text or form-property writes, and no post-render callback. When the page changes,
unchanged elements keep their contents and widget instances. Explicit `set_text`
commands still run, including repeated commands on an otherwise unchanged page;
nested terminal pages have independent caches. This is an enforced, browser-tested
invariant of the trusted renderer, not a Rocq theorem about browser painting or
CSS animations. (The native desktop renderer, page cache, and regression tests live
in [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop).)

The desktop host also retains one page derivation per window for a program whose
page depends only on stored state. `runtime/desktop/page_cache.ml` follows positive
and negative dependencies of the current page through derived relations. A page
depending on any input (including `now`, `tick` or `viewer`) is reevaluated; identical
page output is still not sent again. Program/state changes invalidate derivation
reuse, and `--watch` app reloads clear the cache. `OL_DESKTOP_PAGE_CACHE=check` recomputes
cache hits and fails on disagreement. This dependency check and cache are trusted
host code. No application events, state transitions or effect commands are skipped.

A client may state a key of its copy of shared state (`key todo(id).` next to
`shared todo(...)`); it uses it like an input's key, and `ol check` makes sure the server
proves the same key of its state. `examples/todo_live` is a todo list built this way:
the server shares `todo`, and two open pages see each other's changes at once.

#### Grids and boards

A board (chess, go, a seating plan) is a few facts and two folds
([examples/grid/board.ol](../examples/grid/board.ol)):

```
refine Coord = int where value >= 1 && value <= 8.

state stone(x: Coord, y: Coord, color: str) {
  key x, y.
  keep.
}

view stones(rid: int, all: list<(int, int, str)>)
stones(rid, collect((x.value, y.value, c))) :- home(rid), stone(x, y, c).

fn cell(all: list<(int, int, str)>, x: int, y: int) =
  (fold all from "." with (s, acc) => if s.0 == x && s.1.0 == y then s.1.1 else acc).

fn row(all: list<(int, int, str)>, y: int) =
  join(fold [1, 2, 3, 4, 5, 6, 7, 8] from nil<str> with (x, acc) => ("<td>" ++ cell(all, x, y) ++ "</td>") :: acc).

fn board(all: list<(int, int, str)>) =
  "<table>" ++ join(fold [8, 7, 6, 5, 4, 3, 2, 1] from nil<str> with (y, acc) => ("<tr>" ++ row(all, y) ++ "</tr>") :: acc)
  ++ "</table>".

route POST "/place/{x: Coord}/{y: Coord}" {
  add stone(x, y, "o")                                     :- not stone(x, y, _).
  redirect(rid, "/")                                        :- not stone(x, y, _).
  response(rid, 409, "text/plain; charset=utf-8", "taken") :- stone(x, y, _).
  bad: response(rid, 404, "text/plain; charset=utf-8", "no such square").
}
```

- **Coordinates as a refinement**: `Coord` makes "every stone is on the board" a fact
  the compiler proves for every column of that type, with no `always` to write, and a
  path value outside 1..8 goes to `bad:`.
- **Order**: `fold` takes a list from its last element, so each cell goes in front of
  the rest (`... :: acc`) and the board reads rank 8 at the top, file 1 at the left.
  `acc ++ cell` would draw it mirrored.
- **Move rules** (which squares a piece reaches, what is in between, whether a king is
  attacked) are views over the board's facts, with `square(x, y)` facts for the squares
  where a rule needs every square. A property such as
  `always move(g, fx, fy, tx, ty) => tx >= 1 && tx <= 8 && ...` follows from the `square`
  and piece facts the rule reads.

### Shared state

A server can share a state relation with all its clients, or with each only the facts it
should see:

```
share cell.                       // every connection sees every cell
share player to viewer by lobby.  // a connection sees the players of the lobbies it views
```

With `to viewer by lobby`, `viewer(conn: int, lobby: T)` must be a state relation, and a
connection sees exactly the `player` facts whose `lobby` column holds a value it has a
`viewer` fact for. The program decides who views what (when a connection joins, leaves or
switches lobby); the platform sends each connection the facts that came into or left its
view. `Replica.scoped_correct` proves that each connection's copy is exactly its view of
the server's state, and `Replica.scoped_props` that it satisfies the server's
properties. Relations that are not shared, such as secrets, are never sent. The server
diffs each shared relation once per tick and routes the changes to the connections whose
scope they are in (`Share.share_all_correct`: exactly the same messages), so with many
lobbies a tick's sharing costs about one pass over the state, not one per connection.

A client keeps a copy:

```
share cell.                                         // server
shared cell(x: int, y: int, z: int, kind: int)     // client
```

The platform sends a client every `cell` fact when it connects, then after each
committed tick exactly what changed: `-cell ...` for each fact removed and `+cell ...`
for each fact added, in the verified wire format. In the browser, `ol.js` applies them
to the copy, and every tick of the client program sees the copy as the input relation
`cell`. `theories/Replica.v` proves the following for any program and any sequence of
events:

- **`replica_correct`:** a client that receives its messages in order holds exactly the
  server's current `cell` facts.
- **`replica_props`:** every fact of the copy satisfies the server's proved properties
  of `cell`.
- **`replica_set_correct`:** `ol.js` keeps the copy as a set of facts (`apply_set`, a
  red-black tree) and holds the same rows: each message costs `log n` steps, and a tick
  gets the copy's facts already sorted, so filling a copy of `n` rows costs about
  `n log n`, not `n^2`.

So a client may state properties of its copy:

```
always cell(x, y, z, k) => x >= -48 && x < 48 && ... && k <= 8.
```

That is not an assumption. `ol check` proves it from the server's own properties of
`cell` (`Replica.import_sound`), and a claim the server does not guarantee is rejected.
For example, the client cannot claim `k >= 1`, because dug-out cells have kind 0.
`Replica.client_tick` closes the chain: with its copy and the page's inputs, every tick
keeps the client's properties.

### Checking a server and its client together

`ol check` on a server that serves a client also checks the pair:

- the protocol: the same messages, with the same field types, both ways;
- the shared relations: the same columns;
- the client's properties of its copies, proved from the server's;
- the sender's properties decide every condition the receiving program's rules put on a
  message's fields. Each condition must be **met** by every message the sender can send
  (the server only accepts `set` when `in_world(x, y, z)`, `k >= 0` and `k <= 8`, and the
  client's properties of `set` imply each), or **never met** (a rejection the sender never
  triggers: a client's page never sends a payload the server refuses for its fields), or
  **dispatched**: every message meets it or another rule's condition (a client handling
  one kind of error one way and the rest another). The verified property checker proves
  each.

Any failure is an error, and it names the rule whose condition the sender's properties
decide neither way.

`examples/todo_live/todo_live.ol` is a live multi-tab todo app built this way: state
persists in SQLite, every open page receives an exact replica of `todo`, and the browser
client is embedded in the program. Run it with
`ol run examples/todo_live/todo_live.ol --port 8790 --db todo_live.sqlite`.

## Developing

### When a proof fails

A failed key, property or `answers` shows the case the checker could not rule out. When it
can, the compiler finds concrete facts for that case and runs the rules on them, so the
message is an example rather than a list of conditions:

```
cannot prove key health(l, pid): two health facts could agree on it and still differ.
  One made by line 959: next health(l, p, ...) :- damage(l, p, d), go(l, "results"), health(l, p, h), ...
  and one by line 961: next health(l, p, h) :- health(l, p, h), not go(l, "cancel"), not out(l, p).
  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):
    damage("a", 1, 2)
    go("a", "results")
    health("a", 1, 1)
    no go("a", "cancel")
    no out("a", 1)
  the rule at line 959 makes health("a", 1, 0)
  the rule at line 961 makes health("a", 1, 1)
  Suggested fix (with it, the checker proves these two rules agree on the key; `ol check --fix` applies it):
    line 961: add `not damage(l, p, _)`
```

The example meets every key and property the proof assumes (for a state key, the key
itself in the current state), and is cut down to the facts it needs. When a whole tick of
the program on just the example's input and state facts does the same, the message says
so: then it is a bug unless the program can never reach that state. When it does not,
the case needs views to be as the example shows, which the program may never make: state
a property of those views.

The search for the facts solves linear integer conditions (equalities exactly, by
elimination, then the bounds the inequalities leave), works back through `++`, `len`,
`int(...)`, `lower` and `upper`, and tries values of every type: pairs, enums and lists
too. When the case reads views, the compiler works back to input and state facts a whole
tick makes those views from, through as many levels of rules as it takes (an aggregate's
list by finding that many different solutions of its body), and shows those facts
instead, with the views they make.

**Traces.** When the case needs state, the compiler also looks for events that get there
from the program's initial state. It tries the events that make the state facts the case
needs (working back through the next rules that make them) and the events each rule
reacts to. A trace is shown only after every tick of it has run on the verified tick, on
the input facts the platform makes of each event (`Platform.inputs_of`), from the initial
facts, with a `boot` tick first if the program declares `boot`. So it is a run the
program can really have, and the failure in its last tick is a bug:

```
  It happens: the program gets there from its initial state with these events (found by the
  compiler, and confirmed by running each tick of them with the verified tick):
    1. tick 1001: POST /add, form title=a
    2. tick 1002: POST /bump/1001
    3. tick 1003: POST /bump/1001
    4. tick 1004: GET /
  In the last tick, the rule at line 13 makes hot(1001, 2), which breaks it: a bug.
```

Tick ids start above every number in the initial facts, as the runtime's do, and an event
names what an earlier one made by that tick's id. The search is shrunk to the events the
failure needs. It is bounded (`OL_CEX_SECS` seconds per failure, 2 by default;
`OL_CEX_DEBUG=1` prints what it tried), so a message without a trace means none was
found, not that none exists. Like the facts, a trace is untrusted: it only explains a
failure the verified checker has already reported.

**Suggested fixes** are found by trying small edits (`not` the fact one rule reacts to in
the other rule; `not R(key, _)` in a rule that creates `R` facts; the failing part of a
property as a condition) and keeping one only if the verified checker proves the failing
case with it. `ol check FILE --fix` applies them to the file and checks again, until it
passes or has nothing more to suggest. A fix is still an edit to read: it can make a rule
fire less often than intended (`n + 10 <= 100` keeps scores in bounds by not adding to
high ones).

**Stopgaps: `--stopgap`.** A running program that does something it should not can be
patched before the real fix is worked out. `ol check FILE --stopgap` also suggests, for a
failing property, an input contract that rules the case out. It takes the failing part of
the property as a condition on the columns of one input fact the rule reads, guarded by
the rule's own conditions on that fact, so it rejects only the events the rule would turn
into a fact that breaks the property:

```
  Stopgap (with it, the checker proves the property for this rule; `ol check --fix --stopgap` adds it):
    line 2: add `checked ev(a, b) => !(500 < a && 2000 < b && (a + b) == 3337) || (((a * 3) + b) < 4000).`
```

It is suggested only when the verified checker proves the property with it (input
contracts are premises of the proofs), and `ol check FILE --fix --stopgap` adds it in
place of the rule fix. It changes no rule or state, only which events are accepted: the
host rejects a whole event that breaks it before any rule runs. When the case needs state
or more than one input fact, no condition on one input rules it out, and the message says
so. A stopgap hides the bug rather than fixing it, which is why it is off by default:
without the flag, the suggestions are only fixes to the rules. Fix the rule or state a
property of what it reads, then remove the stopgap. A sandboxed program takes no input
contracts, so it gets no stopgaps.

### What was proved: `--show-core`

The verified checkers prove what the compiler hands them, and the compiler is not
verified. So a proof is about the compiler's translation of a property, key or
`eventually`, not about its text. `ol check FILE --show-core` prints that translation
exactly, as the checkers got it:

```
core: properties (props_ok checks each of the program's, and assumes the others)
  # line 20: always todo(id, title, done) => title != "" && len(title) <= 200.
  always todo(id, title, done) => (!(title == "") && (len(title) <= 200))
  # inferred lemma
  always target(%target.0, %target.1) => !(%target.0 == "")
core: keys, proved (tick_keys)
  key todo(id)
core: answers, proved (tick_answers)
  answers request(rid) by response(rid) || redirect(rid)
core: rules
  # line 102
  next todo(id, t, d) :- todo(id, t, d), not touched(id).
```

Each entry says where it came from: a line of the program, a platform theorem, an
inferred lemma, a port's contract or a client's property of its copy. Then come the keys
assumed of inputs, the keys and `answers` proved, every `eventually` with its goals, and
every core rule (templates and typed messages included) with its line. Nothing is
shortened, every operation is parenthesized, and variables keep their core names (one
the compiler made for an expression starts with `%`). The output depends only on the
program, so it can be kept beside it and diffed when the compiler changes.

### Watching a running server

`ol run FILE --metrics` answers `GET /_ol/metrics`, to clients on the same machine only
(anyone else's request for that path is the program's, like any other), with the
server's counters in Prometheus's text format: ticks by kind (`http`, `ws_msg`,
`clock`, ...) and outcome, a histogram of how long they took, replies by status class,
commits and the time they took, batches, ticks run again or brought up to date, open
HTTP and WebSocket connections, and the state's size. `OL_LOG=json` writes the log as
one JSON object per tick (`{"tick":2,"kind":"http","what":"POST /login","status":303,"ms":0.171,...}`)
instead of a line of text.

### Migrations: when the state changes shape

A database is written for the shape of the program's state relations, and a program
whose state has another shape (a new column, a renamed one, a relation split in two)
says how to make the new state from the old:

```
// the stored table todo, read in its old shape
input old_todo(id: int, title: str, done: bool) from stored todo
always old_todo(id, title, done) => title != "" && len(title) <= 200.
key old_todo(id).

state todo(id: int, title: str, done: bool, prio: int)
next todo(id, t, d, 0) :- old_todo(id, t, d).
next todo(id, t, d, p) :- todo(id, t, d, p), not touched(id), not old_todo(id, _, _).
```

An input `from stored T` reads the stored table `T` in its old shape (declare it with
exactly the stored columns). When `ol run --db` opens a database whose schema differs, it
runs one tick: the state is the relations whose shape did not change, the inputs are the
old facts, and the program's `next` rules make the new state. In every other tick these
inputs have no facts, so those rules never fire. What the program says of an old input
(`always`, `key`) is assumed by the proofs and checked on the stored facts before
anything is migrated; the new state is then checked like any stored state, and written,
with the new schema, in one transaction (a crash leaves the old database as it was).

So the migration is proved like any rule: a migration that breaks a property or a key is
a compile error (`next todo(id, t, d, -1) :- old_todo(id, t, d).` breaks a `prio >= 0`).
The carry-over rule needs `not old_todo(id, _, _)` for the key to be proved, since the
checker cannot know the new relation is empty when the old one is read; `ol check` suggests
it. A stored table whose shape changed and that no input reads is refused, as before, and
so are stored facts that break what the program says of them. `runtime/test/migrate_checks.ml`
checks all of this.

A desktop app migrates its saved state the same way: when the host loads a state saved
with another shape of a relation an input reads `from stored`, it checks the saved facts
against what the program says of that input, runs the one tick (with `tick` and `now`
when the app declares them), and the new state is checked and saved like any other. If
the saved facts break what the program says of them, or the tick does not finish, the
saved state is set aside (`state.olstate.rejected-DATE-TIME`) and the app starts from the
copy before it, or from its initial facts.

The saved state is written to a file beside it, flushed to the disk, and only then
renamed over `state.olstate`, so a crash or power cut leaves the old file or the new
one, never a part of one. At most once a minute (and on a run's first save) the file a
save replaces is kept as `state.olstate.prev`. A start sets an unreadable or rejected
saved state aside (`.unreadable-DATE-TIME`, `.rejected-DATE-TIME`) and, when the saved
state is set aside or missing, loads the `.prev` copy; it starts from the initial facts
only when neither can be used, and it never saves over a file it could not set aside (it
does not start). What each terminal printed is written the same way, and only when it
changed. `ol-desktop APP.olapp --load-only [--show R]` loads (and migrates) the saved state
without opening a window or saving anything, and prints how many facts each state relation
has (and R's facts). With `--save` it then writes the loaded state as a save would, so a
saved state can be brought to the app's version without opening it.

**Transient state.** Everything in a `state` relation is saved, so a desktop app that
shows something it must not leave on the disk (decrypted messages, a document opened
with a password) says so:

```
state msg(id: int, room: int, body: str) {
  key id.
  keep.
  transient.
  init (0, 0, "").
}
```

`transient R.` (or `transient.` in R's block) changes nothing about a tick: `keep` still
carries R's facts from one tick to the next, and R's keys and properties are proved as
before. It changes what the host saves. R's facts are in no save, and a start never
reads them from a saved state: R starts every run with its initial facts, as a relation
new to the app does. The first save of a run also takes R's facts out of a
`state.olstate` and `state.olstate.prev` written before R was transient (files set aside
earlier, `.rejected-...` and `.unreadable-...`, are left as they are). `transient` is a
compile error outside a desktop app, on a relation that is not state, and on one an
input reads `from stored`.

A saved state is checked against the app's properties after R's initial facts are put
in. So a property that ties a saved relation to a transient one (the open room is a
known room, say, with the rooms transient) must hold when the transient relation has
only its initial facts, or the saved state is set aside as rejected. Keep such a
reference transient too, or have the property allow the empty case. What the app sends
to its page, and what the OS swaps or a debugger reads from the running process, is not
covered: `transient` is about the saved state only. `ol-desktop APP.olapp --render-json FILE` exports the current
page as the same `{"out": ...}` JSON the native renderer receives, without opening
a window, running effects or committing a tick. Combine it with `--data DIR` to
inspect an isolated state folder.

### The proof cache

Every proof the compiler needs is an obligation that carries only the part of the program
it reads: the declarations, properties and keys of the relations its rules mention, and
the rules a closure may use (for a pair of rules writing a key, only the rules writing
something the pair negates that start by reading something the pair reads; so the pairs of
the hundreds of rules drawing a page do not depend on one another). `theories/Cache.v` proves the result of each one is the same
on that slice as on the whole program, and that the whole-program checks computed with a
cache imply the original ones, assuming only that the cache never says an obligation
holds when it does not.

So proofs are remembered: within a compile (the compiler's own per-item proofs and the
verified whole-program checks share them), and from one compile to the next in
`.ol-cache/FILE.proofs` beside the program, keyed by a hash (SHA-256) of the checker's
build and the obligation. Editing one rule re-proves only what that rule, or a property or key it
relies on, is part of: in a large multiplayer server/client app, a cold check proves
hundreds of server and client obligations; after an edit, a handful. `ol check` reports it
(`628 proofs reused from earlier compiles, 0 checked now`). `--fresh` proves everything again; `OL_NO_CACHE=1`
neither reads nor writes the cache.

A source tree can come from anyone, with a proof file in it, so a proof file is believed
only if your own `ol` wrote it. It ends with an HMAC of its contents, under a key kept
outside the tree: made the first time in `ol/proofcache.key` under `$XDG_CONFIG_HOME`,
`~/.config` or `%APPDATA%`, or at `OL_CACHE_KEY_FILE`, or given as `OL_CACHE_KEY` (at least
32 characters, for machines that share a cache). A file with no signature or another's is
ignored, everything in it is proved again, and it is replaced. Where no key can be read or
made, nothing is cached on disk. A signature only says who wrote the file: a CI job whose
result matters should use `ol check --strict --fresh`.

`--sandbox` also neither reads nor writes proof cache files. It starts each compile
with no remembered proofs and rechecks every obligation, including the client's:
a proof file supplied alongside an untrusted program cannot vouch for that program.

### Dev mode

`ol run FILE --dev` starts serving at once, before anything is proved: every declared key
and `answers`, and the properties about a fact's own columns, are checked on every tick
instead, and a separate `ol check` proves the program in the background. When it is
done, the server switches to the proved version (which checks less on every tick).

The server watches the program, its client, its modules and its widgets. On a change it
compiles the new version (without proving), runs it at once with the state it has
(relations whose declaration changed start empty; with `--db`, their tables are dropped
and re-created, and the log says how many facts went), tells every page to reload, and
proves the new version in the background. A page in dev mode shows a small badge with
the proof's progress; a failure shows its whole message, with its example and fix.

### Dev tools: what happened, and why

In dev mode, `/_ol/debug` lists the recent ticks (idle clock ticks hidden). A tick shows
its input facts, the state facts it added and removed, its outputs, and every view's facts
in it. Click a fact to see **why** it holds: the rule that made it and the facts that rule
read, each of which can be asked why in turn. This costs nothing at run time: a tick is a
function of the state before it and its inputs, so the server keeps only those two
(shared with the live state) and recomputes the rest with the verified core when asked.

These pages show and change everything the program knows, so only a browser on this machine
gets them, at a name of this machine (`localhost`, `127.0.0.1`, `[::1]`) or one in
`OL_HOSTS`. A request a proxy passed on (it has `X-Forwarded-For`, `Forwarded` or `Via`)
is refused, since the proxy's clients may be anywhere. `/_ol/metrics` has the same rule.

**Go back** sets the live state to the state before any recent tick (stored too, with
`--db`), and reloads the pages: replay a bug from just before it happened.

**Recordings.** `ol run FILE --record LOG` writes every event to LOG (and the state it
started from). `ol replay FILE LOG` runs them through FILE again and reports any tick
that fails; `ol replay NEW.ol LOG --against OLD.ol` runs both versions on the same events
and lists the ticks whose outputs differ: real traffic as a regression test.

### Project source policies

A project's `codestyles.ol` expresses conventions about its OL source. The native
compiler discovers the nearest policy above the entry point, stopping at a Git
checkout/worktree boundary. The policy is an ordinary OL program using
`std/codestyles.ol`: it receives facts about source files, strings, declarations,
imports, template elements and attributes, and emits `violation(file, line,
column, message)`. A violation rejects compilation at that location.

This can require strings to live in a particular folder structure, names to use
a prefix, or every paragraph and heading to have a `data-copy` label. Policies
run against the current source even when behavioral proofs are cached. They run
once, without application state or host effects; views and functions express
the checks. The policy and its imports are watched after loading in dev mode.
`OL_CODESTYLES=FILE` names the policy instead of the search, with paths relative to the
entry point's directory. A sandboxed compile runs only a policy named that way.

These are trusted source checks, separate from `always` proofs about application
facts. They inspect reachable OL modules and authored template syntax, not
external CSS/JS, rendered pixels, or the meaning of prose. Browser-only
compilation does not discover filesystem policies. See the
[codestyles example](../examples/codestyles/README.md) for the complete input schema,
discovery rules, scope, and a working centralized-copy policy.

### Modules

`use "file.ol".` brings in the declarations of another file (once, however many files
use it; relative to the file that says it). A module may declare a relation or function
the program also declares, if it says exactly the same, a function's body included. Two
that differ are a compile error naming both places, and so are two different `type`,
`extern`, `share`, `prefer` or `limit` declarations of one name, or two ports for one
relation. Errors in a module name its file.
The standard modules are in `std/` (`use "std/..."`):

| module | gives |
|---|---|
| `std/ws.ol` | `said(rid, conn, what)`: the tick's message by its first word (one per tick, so rules reacting to different messages never fire together); `now(t)`; `conn_closed(conn)` |
| `std/lists.ol` | `size`, `has`, `append`, `sum`, `max_of`, `min_of`, `seconds` (the values of `collect((key, value))`), `nth`, `index_of` |
| `std/text.ol` | `is_space`, `squash` (white space runs to one space, trimmed), `visible`, `plural(n, word)`, `mix(a, b)` (a deterministic scramble), `letter(i)`, `code_of(x)` (a five-character room code), `lines(s)` (split at newlines, for `x in lines(s)`) |
| `std/money.ol` | money as whole cents (exact ints): `cents(s)` (`"12.34"` as `some(1234)`, `none` for anything that is not an amount), `money(c)` (`1234` as `"12.34"`), `percent(c, bp)` (basis points, rounded to the cent), `times(c, n)`; `examples/shop/shop.ol` uses them |
| `std/ratelimit.ol` (an instance) | at most `limit` attempts per key in any `window` ms, over a relation of attempts the program gives: `NAME.allowed(rid, key)`, `NAME.refused(rid, key)`, `NAME.used(key, n)` |

A module's rules and properties are proved with the program that uses it (and, through
the proof cache, only once).

#### Instances

A module with parameters is used as an instance. Each instance is a copy of the module,
with a name of its own and the relations and values the program gives it:

```
use "std/ratelimit.ol" as per_name with attempt = by_name, limit = 3, window = 60000.
use "std/ratelimit.ol" as overall with attempt = by_all, limit = 20, window = 10000.

accepted(rid, n, t) :- signing(rid, n, t), per_name.allowed(rid, n), overall.allowed(rid, "all").
```

The module declares its parameters and what it exports:

```
param attempt(rid: int, key: str).   // a relation the program gives, with these column types
param limit: int = 5.                // a value, with a default
export allowed, refused, used.
```

- An instance's state, views and functions are named `NAME.x`, so two instances never
  share state, and neither clashes with the program's own names. Its state is stored
  under those names too (`per_name.hit`). A file only the module uses is part of the copy.
- A relation parameter becomes the relation the program gives. It must have the declared
  column types (the names may differ), and it may be a view, an input or state. A value
  parameter becomes a function `NAME.limit()` of the value given, or of the default.
- The program names only what the module exports (`per_name.allowed(rid, n)`). Naming
  anything else (`per_name.hit(...)`) is an error: the rest is private to the module.
- The module's inputs and outputs keep their names. They are the program's own, from
  the platform or to it, and are merged with the program's declarations of them (which
  must be the same).
- An instance cannot declare messages, shared state, ports, widgets, requests to the
  network or enums. Those belong to the program.

`examples/guestbook/guestbook.ol` uses two instances of the rate limiter, each with its
own limit, and its proofs name each one's keys (`key per_name.hit(rid, key)`).
`runtime/test/module_checks.ml` checks that two instances keep separate state, and that
the misuses above are compile errors.

## Extending: ports, widgets and other front ends

### Ports: code outside the program

A port is a process the platform runs beside the program, for what rules cannot do
(storage services, mail, image processing, an API call):

```
extern counter = "python3 wordcount.py".
output count(rid: int, id: int, text: str) to counter
input  counted(rid: int, id: int, words: int) from counter
always counted(rid, id, words) => words >= 0 && words <= 100000.
```

Facts of `count` go to the handler after their tick is stored. Each message the handler
sends back is an event of its own (one tick, `Platform.EvExtern`), whose fact
`counted(rid, ...)` is decoded by the verified decoder.

A property of a port's input is its **contract**: `Platform.inputs_of` lets a message in
only if it meets it (the platform logs one that does not and drops it), and
`Platform.inputs_inv` proves every input fact meets the contracts. So the rules may rely
on it, as `words(id, n) => n <= 100000` does in `examples/ports/words.ol`. A contract is
about the message's own columns. The handler's code is not part of what is proved: the
proofs hold whatever it sends.

Handlers speak ol's wire format (the one client messages use), one message framed as its
length in bytes, a newline, then the message. `runtime/ports/olport.py` and
`runtime/ports/olport.js` do that for Python and Node:

```python
import olport
for name, fields in olport.messages():
    if name == "count":
        note_id, text = fields
        olport.send("counted", note_id, len(text.split()))
```

The server never waits for a handler. What a handler has not read yet waits in a queue of
at most `OL_MAX_PORT_QUEUE` bytes (64 MiB); messages past that are dropped, with a line in
the log. A handler that fails (it raises, or exits with a code other than 0) is started
again after a second, then two, up to 60, and given up after `OL_PORT_RESTARTS` failures
in a row (20; 0 never starts it again; a minute without a failure starts the count over).
It then gets the messages it had not begun to read, but not the one it failed on, nor any
it had read before: a message is delivered at most once. A handler that exits with code 0
has finished. Only messages go to its standard output: a stray `print` ends it, since
where the next message starts is then unknown (print to standard error).

A handler does not get the server's whole environment, which may hold any credential of
whoever runs it. It gets the usual variables (`PATH`, `HOME`, the user, the locale, `TMP`,
certificate files, `PYTHON*`, `NODE_PATH`, proxies without a password, and Windows'
own), and those the operator names in `OL_PORT_ENV`, separated by commas: `NAME` for every
handler, `counter:NAME` for the handler of the port `counter` only, `*` or `counter:*`
for all of them:

```sh
OL_PORT_ENV=AWS_REGION,media:AWS_SECRET_ACCESS_KEY ol run app.ol
```

### Requests to the network: `to net`

A server can call out to a web service. The declaration is the request's contract: where
it goes, what it carries, and what it may depend on.

```
to net answer(id: int, question: str, model = "small")
  post "https://api.example.com/v1/answer"
  header "Authorization" = "Bearer " ++ secret ANSWER_KEY
  id from request.rid
  question from form.value[key = "q"], "Answer briefly: "
  when request[path = "/ask"], request.method[path = "/ask"], form[key = "q"], form.value[key = "q"], "POST"
  reply json(answer: str, tokens: int).

answer(rid, rid, "Answer briefly: " ++ q) :- request(rid, "POST", "/ask"), form(rid, "q", q), q != "".
next answered(id, a) :- answer_data(_, id, _, a, _), asked(id, _), not answered(id, _).
```

`answer` is an output relation, `answer(rid, id, question)`: the tick, then the fields the
program fills in. Each of its facts is a request. The reply comes back on a later tick as
the input `answer_reply(rid, id, question, status, body)`, with the fields exactly as they
were sent. Status 0 means there was no reply, and the body says why.

`reply json(...)` declares the shape of a successful reply. When the status is 2xx and the
body is a JSON object with those fields, of those types (`int`, `str`, `bool`), the same
tick also gets `answer_data(rid, id, question, answer, tokens)`: the request's fields, then
the reply's. A body that is not JSON, lacks a field, has one of another type (an `int`
field takes an integer: `3`, not `3.0` or `"3"`), or names a declared field twice gives no
`answer_data` fact; `answer_reply` still comes. Other fields of the body, and anything
nested, are left out. The verified JSON decoder in `theories/Json.v` does the decoding,
as part of the platform's inputs (`Platform.ext_facts`). Strings come in as UTF-8, with
every escape decoded, and an escape for half a surrogate pair is refused. The decoder is
proved to give values of the declared types, exactly the declared fields of the object
the body parses to, and to decode the canonical encoding of any record.
`runtime/test/json_agrees.ml` compares it with Python's `json` module on random
documents. A program no longer has to pull fields out of a body with `fold` over
`chars`.

A field can be read from deeper in the body: `FIELD: TYPE from PATH`, the path a key,
then `.key` or `[index]` steps (a key that is not a name goes in quotes: `["content-type"]`):

```
to net ask(id: int, prompt: str)
  post "https://api.example.com/v1/chat/completions"
  ...
  reply json(text: str from choices[0].message.content, tokens: int from usage.total_tokens).
```

A key is followed only when the object has it exactly once, an index only when the
array is that long, and the value found must be of the declared type: otherwise there is
no `ask_data` fact, as for a flat field. A plain field `f` is the path `f`
(`Json.json_get_at_flat`: read that way, it is the flat decoder). The body itself must
still be an object.

A step `(json)` parses the string found there as JSON and goes on into it: a tool call's
arguments come back as a string holding JSON, so
`events: list<(str, str)> from choices[0].message.tool_calls[0].function.arguments(json).events[] (category, message_id)`
reads the events the model reported. A string that is not JSON, like any other failure
on the path, gives no data fact.

An array becomes a list: `FIELD: list<T> from PATH[]`, each element the `T` itself, or
`from PATH[] (p, q, ...)` with each element a tuple of what the paths `p`, `q`, ... find
in it, `T` the tuple of their types (as written: `(str, int, bool)` is `(str, (int,
bool))`, so the parts go along its right spine):

```
  reply json(
    findings: list<(str, int, str)> from result.findings[] (category, message_id, rationale),
    tags: list<str> from labels[]).
```

Every element must read, at its type, or the field gives nothing (and so no data fact);
an empty array is the empty list. What a list field is, is proved too
(`Json.shape_list_spec`: the array's elements in order, each the tuple its parts find),
and the data fact's columns have their declared types (`json_get_at_typed`,
`json_get_at_spec`). A program takes the list apart with `fold`, or `x in e` for one
element per solution.

The platform's net port (`runtime/ports/olnet.py`) makes the request. It takes everything
except the fields from the contract alone:

- the method (`get`, `post`, `put`, `patch` or `delete`) and the URL;
- the headers, and the fixed fields (`model = "small"`). The headers that frame and route
  a request are the port's own (`Host`, `Content-Length`, `Transfer-Encoding`,
  `Connection`, `Keep-Alive`, `Upgrade`, `TE`, `Trailer`, `Expect`, `Proxy-*`, `Forwarded`,
  `X-Forwarded-For`/`-Host`/`-Proto`, `X-Real-IP`): a contract that sets one is a compile
  error, since with it a request could reach another site than its URL says;
- secrets: `secret ANSWER_KEY` is the environment variable `ANSWER_KEY` of `ol run`. The
  port adds it to the request, so the program never sees it. A contract with a secret
  has an `https://` URL, or one on this machine (`http://localhost`, `127.0.0.1` or
  `[::1]`); `OL_NET_ALLOW_HTTP_SECRETS`, set when compiling and when
  running, names other hosts that may be reached over `http://`, separated by commas (a
  private name the platform itself answers, such as `processor.internal`); `1` is any. A secret
  whose value no header can carry (a line end left in the variable) gives status 0 and an
  error that names the variable, not its value. The port gets only the secrets the
  contracts name, not the rest of the server's environment.

If the port itself ends (killed, say), it is started again like any handler. The requests
it had taken get their `NAME_reply` with status 0, since it is not known whether they were
made; those it had not taken are made when it is back.

The fields and fixed fields go out as a JSON object (POST, PUT, PATCH) or as the query
string (GET, DELETE), unless the contract says what the body is:

- **`body "..."`**: a template, a string constant of the contract; each `{{name}}` in it is
  that field or fixed field, JSON-encoded. For an API whose body is not a flat object
  (a chat completion's `messages` and `tools`), the template holds the shape and the
  fields fill the holes:

  ```
  to net ask(id: int, text: str)
    post "https://api.example.com/v1/chat/completions"
    header "Authorization" = "Bearer " ++ secret KEY
    body "{\"model\":\"small\",\"messages\":[{\"role\":\"user\",\"content\":{{text}}}]}"
    ...
  ```

  A `{{name}}` that is not a field is a compile error. The template is a constant like a
  header, so the flow proof is unchanged: a request carries its fields, and what the
  contract says.
- **`body blob FIELD`**: the body is the file of the blobs port (Cloudflare) whose id the
  `str` field `FIELD` holds, with its content type; the other fields go in the query
  string. This is how a program hands a stored file to a processor of its own. `ol run`
  has no blobs port, so its net port refuses such a request (status 0).

A host `NAME.internal` in a contract's URL is not the network: on Cloudflare it is the
Worker's binding `NAME` (upper-cased, `-` as `_`), a Durable Object or Container
namespace, and the request goes to the object named like the program's instance
(`processor.internal` with `--instances`: one processor per case). The contract is proved
the same way; what the object does with the request is the object's. The Worker sends it
secrets over `http://` too; the compiler does not know the binding, so compile such a contract
with `OL_NET_ALLOW_HTTP_SECRETS=processor.internal`.

The port does not follow redirects: a request only ever goes to the contract's URL. A
request with no whole reply after 60 seconds is given up, however the reply trickles in
(status 0). A reply's body is UTF-8 text (bytes that are not are replaced), cut at 1 MiB
between characters (no more of it is read from the network; a reply of
unknown length comes piece by piece instead, with `reply stream`, below), and every exact copy of a secret in
it is masked with asterisks first, so an endpoint that echoes its headers cannot hand a
secret back to the program. An endpoint that sends it back encoded (in base64, say) can,
so only send a secret to an endpoint you trust with it.

In a sandbox, the operator gives each secret for one host: `ol run --sandbox --secret
ANSWER_KEY=api.example.com`. A contract that uses a secret it was not given, or uses it
for another host, is refused. Outside a sandbox a program may use secrets it was not
given, but one named with `--secret` still goes to that host only. The net port independently checks the grant before
reading the environment variable. Hosts are compared case-insensitively, including
an explicit port: a grant for api.example.com does not grant api.example.com:8443. `ol check` takes the same
option, to check a program with the grants it will run with.
User information in the URL is refused. An explicit empty grant map allows no secrets.
A sandboxed program's requests go to public addresses only. The operator can let them
reach a private service with `OL_NET_ALLOW_PRIVATE`: the hosts as the contracts' URLs have
them, separated by commas (`OL_NET_ALLOW_PRIVATE=127.0.0.1:8799`), or `1` for any.
`ol check` lists every header and secret each contract uses.

The contract says what a request may depend on, in terms of sources:

- `request`: whether there are facts of an input relation;
- `request.path`: one column of an input relation;
- `form.value[key = "q"]`, `form[key = "q"]`: the same, for one element of an input
  relation, here the form field `q`;
- `"Answer briefly: "`: a string constant of the program.

Some inputs hold many elements in one relation:
- `request` holds the requests to every path (by `path`);
- `form` holds every field of a form (by `key`);
- `segment` holds every segment of a path, and `ws_arg` every word of a message (by `pos`);
- `header` holds every header of a request, and `cookie` every cookie (by `name`).

For these, a source must say which element it means. `form.value` on its own is an error,
because it would allow every field, a password field as much as the question. A tick's id
(`request.rid`) needs no element. `ws_msg.text`, the raw text of every message a client
sends, is never a source: name what may leave with a typed message (`from client ...`) or
one word (`ws_arg.arg[pos = 1]`). Any other input relation can be split the same way, by
naming one of its string or integer columns (`chat.text[room = "lobby"]`).

In a sandbox, an HTTP request or WebSocket event from the program's client may repeat
anything the server sent to it. This includes `request`, `segment`, `form` (query
parameters and form bodies), `header`, `cookie`, `ws_open`, `ws_close`, `ws_msg`,
`ws_arg`, and typed `from client` messages. It also includes `random`: its bits come
from the host, but its presence depends on whether an HTTP request arrives. A contract
naming any of these inputs must also allow the sources of every client-visible
message, shared relation (including its visibility), HTTP response, response header
and redirect. For example, redirecting to `/relay?q=<secret>` does not make that secret
fresh form input, and setting a cookie does not make its return value fresh user input.
This applies separately to field contents and to whether a request is sent, including
an inferred `when` clause. The verified flow checker checks these sinks too. This
conservative rule does not inspect the client's code to distinguish a user's input
from echoed data.

A reply is an input too: `answer_reply.body` lets what the service said leave. But a reply
repeats the fields its request was sent with, and is there only because one was sent. So a
contract that names `answer_reply` (or `_data`, `_chunk`, `_event`) must also allow what
decided that `answer` was sent, and the sources of each field it names: relaying
`answer_reply.question` to a second service needs `form.value[key = "q"]` in that service's
contract. The status, the body and what `json(...)` reads from it are the service's own
data, whatever it was asked.

A rule reads one element when it names it with a constant (`form(rid, "q", v)`). A rule
that reads the relation with a variable in that column (`form(rid, k, v)`) may read any
element, so its request can only be allowed if every element's facts are.

`FIELD from SOURCES` covers one field, and `when SOURCES` covers whether a request is
sent at all. Without a `when`, a request may be sent whenever the inputs its fields come
from are there. A tick's id (each input's `rid`) is always allowed: it is the time. So are
the names of the elements a contract names. Sources are inputs, so data that went through
state, views, aggregates or negation is traced back to the inputs it came from.

`ol check` proves the contract (`Flow.flow_check_sound` in `theories/Flow.v`), for runs
in which every tick commits (see "ticks that fail" below: only `--sandbox` makes that the
whole story):

- Take the program, and any program that differs from it only in string constants the
  contract does not list.
- Run each of them on any inputs that agree, tick by tick, on the sources the contract
  allows.
- Then at every tick, both runs send requests in the same ticks given the `when` sources.
  Each field has the same values given its own sources (and the `when` ones). The whole
  set of requests is the same given all of them.

So a string constant the contract does not list counts as a secret: a key pasted into the
code, a note kept for staff, a phase name a request is only sent in. A request can carry
none of them, and its existence cannot depend on them either. Neither can it depend on
an input column the contract does not list. When a request can, `ol check` says what it
can depend on, and what the contract would have to say to allow it:

```
ask.ol:25:1: the contract of answer does not cover what its requests can depend on:
  question can depend on the constant "the staff room code is 4417" (line 46)
    (to allow that: question from form.value[key = "q"], "Answer briefly: ", "the staff room code is 4417")
  The requests are made by the rule at line 46. A request carries only what its contract
  lists, and a string constant the contract does not list counts as a secret.
```

The checker that decides it is extracted from the proof. It checks a labeling of every
relation's columns that `runtime/lang/egress.ml` infers, so the inference is untrusted.
What the proof does not cover:

- resources: when a tick runs and how long it takes, and whether it exhausts memory or
  the stack (which aborts it), or its quota (`--state-facts`, below). A program can make these depend on data, so the receiving
  service can learn from when requests arrive, or whether they arrive at all. The
  bandwidth is low, but it is not zero;
- whose data it is: `question from form.value[key = "q"]` allows the `q` field from any
  user, in any tick. Data the program kept from earlier ticks is allowed too, as long as
  it came from the listed sources. ol has no notion of users: a program that has one can
  say it in its own relations;
- ticks that fail. The theorems are about ticks that finish, and a failed tick is rolled
  back, with its requests unsent. Outside a sandbox a tick is rolled back when a `checked`
  outcome fails, when it runs out of fuel, or when its write to storage fails, and the
  first two can depend on data the contract does not list, so whether a request is sent
  can leak it, one bit per tick. Without `--sandbox` the guarantee is about the ticks that
  commit; `--sandbox` (below) rejects unproved outcomes and stops the server or instance
  on runtime failure instead of recovering through a rollback. Resource failures and
  timing remain outside the guarantee, and `ol check` says what it proved.

`examples/egress/ask.ol` is a working example, with a stand-in service (`mock.py`).

### Streamed replies: `reply stream`

Some services answer a little at a time: a chat completion with `"stream": true`, a log
that is followed. `reply stream` takes such a reply piece by piece, each piece on a tick
of its own, so a page can show an answer while it is still coming:

```
to net ask(id: int, prompt: str)
  post "https://api.example.com/v1/chat/completions"
  header "Authorization" = "Bearer " ++ secret KEY
  body "{\"model\":\"small\",\"stream\":true,\"messages\":[{\"role\":\"user\",\"content\":{{prompt}}}]}"
  id from request.rid
  prompt from form.value[key = "q"]
  when request[path = "/ask"], form[key = "q"], form.value[key = "q"]
  reply stream sse json(delta: str from choices[0].delta.content)
  stop when ask_event, ask_event.delta.

upsert answer(id, t ++ d) :- ask_event(_, id, _, _, d), answer(id, t), len(t ++ d) <= 8000.
ask_stop(rid, id, p)      :- ask_event(rid, id, p, _, d), answer(id, t), len(t ++ d) > 8000.
add done(id)              :- ask_reply(_, id, _, _, _).
```

The contract declares these relations (none of them is a keyword: they are named after
the request, as `ask_reply` and `ask_data` are):

| relation | | columns |
|---|---|---|
| `ask` | output | `rid`, the fields: the request |
| `ask_chunk` | input | `rid`, the fields, `seq`, `status`, `body`: one piece of the reply |
| `ask_event` | input | `rid`, the fields, `seq`, then the `json(...)` fields: a piece that is that JSON |
| `ask_reply` | input | `rid`, the fields, `status`, `body`: the end of the stream |
| `ask_stop` | output | `rid`, the fields: close the stream of the request with these fields |

- **Pieces.** `reply stream sse` cuts the body into server-sent events: a piece is the
  `data:` lines of one event, joined by newlines (other lines of the event, and comments,
  are left out; an event the body ends inside is dropped). `reply stream lines` cuts it
  into its non-empty lines. `seq` counts a stream's pieces from 0, and `status` is the
  reply's.
- **JSON.** With `json(...)`, a piece that is a JSON object with the declared fields also
  gives `ask_event`, in the same tick, read by the same verified decoder as `ask_data`
  (`Platform.json_facts`). A piece that is not (the `[DONE]` some services end with) gives
  its `ask_chunk` alone. A streamed reply has no `ask_data`. Without `json(...)` there are
  only chunks.
- **The end.** When the stream ends, `ask_reply` comes once, with the reply's status and
  an empty body, whether the service finished or the program closed it. Status 0 means
  it broke (the body says why): the service could not be reached, the connection was
  lost, nothing came for 60 seconds, or no whole piece did for five minutes. A reply that is not 2xx is not streamed: it comes
  back whole as `ask_reply`, as any other reply does.
- **One piece, one tick.** The platform holds one piece of a stream at a time. It reads no
  more of that stream from the network until the piece's tick has run, so the service is
  slowed to the program's pace (by TCP), and a fast or endless stream costs the platform
  one piece of memory. A piece is at most a value's size (`--value-size`, or 1 MiB
  outside a sandbox); a longer one is cut there, at a character boundary, and the rest of
  it dropped. So every tick of a stream is within the tick bound (below), like any other:
  a stream of any length is that many small ticks, never a large one.
- **How long.** Nothing in the contract bounds how long a stream goes on, since a service
  may not say. The program does: `ask_stop(rid, fields...)` closes the stream of the
  request with those fields, and its `ask_reply` follows. A stop for a stream that is not
  open does nothing. Keep what a stream adds to the state bounded, as in the example (a
  proved `always answer(id, t) => len(t) <= 8000` is what the tick bound counts): a
  sandboxed server stops when its state would pass its quota.
- **One stream per request.** A request whose fields are those of a stream that is still
  open is not made, so give each request a field that tells it apart (its tick, as
  above). At most 64 streams are open at once; a request beyond that gets `ask_reply`
  with status 0.

Closing a stream is something the service sees, as a request is. So `ask_stop` is a sink
of the contract too. Whether and when a stop is made, and which stream it names, may
depend on what the request itself may depend on (its `when` and `from` sources: the
service was sent those) and on the sources `stop when` lists, usually the stream's own
events. `ol check` proves it with the same checker as the request
(`Flow.flow_check_sound`, for the relation `ask_stop`), and says what a stop depends on
when the contract does not allow it:

```
ask.ol:9:1: the contract of ask does not cover what its requests can depend on:
  whether a stream is closed (ask_stop) can depend on whether there is ask_event, ask_event.delta
    (to allow that: stop when ask_event, ask_event.delta)
```

As with requests, timing is outside the proof: how fast a program takes a stream's pieces
is visible to the service.

`examples/egress/stream.ol` tells a story as it arrives and closes one that never ends
(with the stand-in service `mock.py`). `runtime/test/net_stream_checks.py` runs it end to
end: the pieces arrive in order, the service sees the close, and a service that floods
the stream is held back. `runtime/test/net_port_checks.py` covers how a body is cut into
pieces, and `runtime/test/egress_checks.ml` the contracts the compiler refuses.

### Sandboxed programs: `--sandbox`

`ol check --sandbox` and `ol run --sandbox` are for programs nobody vouches for, such as
generated ones. In a sandbox, a program's only way to the network is its `to net`
requests:

- Every proof is checked again. Supplied `.ol-cache/*.proofs` files are ignored, and
  sandboxed compiles do not write proof cache files.
- The program's files are the ones under its own directory. A `use` or `serve client` that
  leads anywhere else (an absolute path, `..`, a symbolic link) is a compile error, except
  `std/`. A client's modules may be anywhere under its server's directory.
- A source policy (`codestyles.ol`) found beside the program is not run, since it may have
  come with it. The policy of whoever runs `ol` is named by `OL_CODESTYLES=FILE`.
- No ports (`extern`, `output ... to`) and no widgets: a sandboxed program has no code
  outside ol, and its client has no JavaScript of its own.
- Its pages can only load from, connect to and submit to its own server. Every response
  carries a Content-Security-Policy (`default-src 'self'`, no inline scripts,
  `form-action 'self'`, and the `sandbox` directive, which stops popups)
  and `X-Content-Type-Options: nosniff`. It also sends
  `X-DNS-Prefetch-Control: off` and `Referrer-Policy: same-origin`; a program
  cannot override these headers. The browser enforces these policies.
- No policy a browser enforces stops a page from navigating itself with
  `<meta http-equiv=refresh>`, or a `<link>` from opening a connection to another host
  (`rel=preconnect`, `rel=dns-prefetch`). So the platform reads the HTML, XML and SVG a
  program sends and refuses (500, with the reason in the log) a page with an `http-equiv`
  other than `content-type`, `content-security-policy` or `x-ua-compatible`, a `<link>` that
  leads anywhere else, a `srcdoc`, or, in XML, an entity declaration or a style sheet
  instruction. A page is sent as UTF-8 and must be UTF-8. A content type is one
  `type/subtype` with its parameters, and not `multipart` or `message`.
- **What stays possible is a link the visitor follows.** A page may have
  `<a href="https://elsewhere.example/?...">`, and its URL may hold anything the page
  shows its visitor: when they click it, the browser sends that to the other site. A
  sandbox keeps a program from sending data by itself, not from asking a person to.
- Its cookies are for its own host: a `Set-Cookie` with a `Domain` is refused.
- The only scripts are the platform's own, `ol.js` and `ol-dom.js`. The platform refuses a
  response with a script content type (500), and nosniff keeps a script tag from running
  anything else.
- A redirect may only lead back to the server. `ol-dom.js` refuses any URL attribute
  (`href`, `src`, `action`, ...) that leads anywhere else.
- A tick cannot fail on purpose. If whether a tick is rolled back could depend on a
  secret, so would whether its requests are sent, one bit per tick. So every outcome must
  be proved: no `checked key` or `checked answers`, which are checked while the program
  runs and roll a tick back when they fail. The semantics of a checked program
  terminate (`Termination.tick_terminates`); sandbox servers execute compiled Wasm
  with bounded memory and call time. A missing module, failed load or Wasm trap stops
  the server (or the affected hosted instance) before commit, with no OCaml evaluator
  fallback. Dev mode, which serves a program before it is proved, does not run sandboxed.
- Every rule's cost has a polynomial bound (below, `ol check --bounds`): no fold may grow
  its accumulator by more than a fixed amount at each step.
- Its ticks have a bound on their cost, checked when the server starts (below), and a
  tick that would grow the state past its quota stops the server instead of being
  rolled back, for the same reason.

### Tick bounds: `--state-facts`, `--input-facts`, `--value-size`, `--tick-limit`

A tick of a checked program always finishes, but finishing can take very long:
`fold chars(q) from 2 with (c, n) => n * n` squares a number once per character of `q`,
so a 40-byte input asks for an integer of 2^40 bits. A sandboxed server bounds what a
tick can cost before it runs any tick, and refuses to start when the bound is too big.
Nothing is counted while ticks run.

The limits: each request's input facts (`--input-facts N`, default 256), the state's
facts (`--state-facts N`, default 10000), the size of any value (`--value-size N`,
default 65536) and the magnitude of an integer in a column of an input or of the state
(`--int-max N`). From them and the program, the server computes a number W
(`CostCheck.sandbox_W`): `CostCheck.sandbox_tick` proves that a tick on inputs and a
state within the limits costs at most W units on the reference incremental evaluator
(with its compiled plans, readers table and compiled next step), and leaves a state the
next tick's bound holds for. Sandbox servers now execute Wasm only; W remains an
admission bound on the reference cost model, not a measured or proved Wasm resource
bound. Wasm has separate 128 MiB linear-memory and roughly 100 ms per-call limits.
A reference-model unit is one step of a
recursion, or one byte or machine word of a comparison; about 0.3 to 0.6 ns. The costs
are functions that exist only in the proofs, so ticks run as fast as without a bound.
The server refuses to start when W is more than `--tick-limit N` (default 10^12), or
when the stored state is already over its quota.

Per tick, the server checks only the inputs against the limits, and what the tick
commits (`CostCheck.commit_okb`: the quota, the limits of the state's relations, keys
and column sizes). A tick that would grow the state past its quota stops the server
instead of being rolled back, since whether it did could depend on a secret.

W is a worst case over every state within the limits, so it also counts what the limits
allow: 10000 todos of 65536-byte titles make a 655 MB page. `ol check --tick-bound`
prints W for the limits given, where it goes (each stratum's bound and its costly rules,
each state relation's next step), and what would lower it:

```
tick bound (CostCheck.sandbox_tick): 1.7e+11 steps, about 49.5 s to 99.0 s a tick ...
where it goes:
   45.5%  7.5e+10  next step of todo (adds at most 1e+04 facts, removes 2e+04, of at most 2.2e+02 bytes)
   ...
what would lower it:
  todo: up to 1e+04 facts (the state quota); `limit todo N.` caps it
```

What lowers it:

- `limit R N.` (above): R's facts count as N, not the quota. When every state relation
  has a limit, the state's quota is at most their sum.
- A proved length of a state relation's string column: `always todo(id, title, done) =>
  len(title) <= 200.` makes the title count as 200 bytes, not the value size.
- A guard `len(x) <= N` in a rule body: after it, `x` counts as N bytes (a title from a
  form, say).
- Keys: a lookup by a key finds at most one fact.
- Bool columns count as one byte; aggregating (`count`, `sum`) instead of collecting a
  whole relation keeps a page from holding all of it.

#### Static bounds: `ol check --bounds`

`ol check` also bounds, for every rule, what one solution of its body costs to evaluate,
as a polynomial in the sizes of the values the rule matched (`|x|` is the size of `x`:
words of an integer, bytes of a string, the sum of the parts of a pair or list):

```
  69   response: 26014*|rows|^2 + 53833*|rows| + 68386
  90   target: 1300*|id|^2 + |s| + 106
```

The analysis (`ebound` in `theories/Bound.v`) bounds each expression's value and cost
from its parts. A pair keeps a bound for each side, so the parts of a tuple are bounded
separately. The one thing it refuses is a fold whose body makes its accumulator more
than a fixed amount bigger at each step, as `n * n`, `acc ++ acc` or `(acc, acc)` do:
such a fold can take time exponential in the length of its list. For a tuple
accumulator, each part may grow by an amount that depends on the other parts, as long as
the parts do not depend on one another in a circle (`(best, rows)` where each row shows
`best` is fine). `Bound.ebound_sound` proves the bounds: when the matched values are no
bigger than the bound assumes, `eval_b` costs at most the bound (`ebound_enough`). A sandbox refuses a rule with no
bound; outside a sandbox, `ol check` warns about it.

The bounds are per solution of a rule's body; the tick bounds above build on them.
The units are abstract: how many nanoseconds or bytes a unit costs on a machine is
measured, not proved.

Everything else leaves only toward the app's own users: responses and messages to their
browsers, which can only talk back to this server. The `to net` requests carry only
what their contracts allow.

One gap remains. A link in server-rendered HTML takes the user elsewhere if they click
it, because no CSP directive governs navigation. A page drawn by a client program does
not have that gap, since `ol-dom.js` refuses such links.

### Widgets: custom elements in a page

A page drawn from facts cannot draw pixels. A client program can load JavaScript custom
elements for that, and use them as elements:

```
widget "pad.js".
input widget(rid: int, kind: str, key: int, name: str, value: str)
page { ... <ol-pad #pad[0] strokes={s}></ol-pad> ... }
stroke(rid, p) :- widget(rid, "pad", 0, "stroke", p), p != "", len(p) <= 4000.
```

The platform serves the script (relative to the client program), and `ol-dom.js` loads it
before it draws. The program gives a widget its data as attributes; the widget reports
what happens with `this.dispatchEvent(new CustomEvent("ol", {bubbles: true, composed:
true, detail: {name, value}}))`, which becomes the fact `widget(rid, kind, key, name,
value)` for the element ol drew it as (one per tick). A widget draws inside its own shadow
root: ol-dom.js owns the element's children.

### TypeScript clients

`ol gen ts FILE [OUT.ts]` writes a typed client for the server FILE: the messages each side
sends (as types, with their field names), the wire encoding, and a class that keeps a copy
of every shared relation the way `Replica.v`'s client does:

```ts
import { OlClient } from "./pad_client";
const c = new OlClient();                   // the page's own server, /ws
c.onState(s => draw(s.line));               // s.line: { id: Int; points: string }[]
c.send("stroke", { points: "10,10 20,20" }); // only what the server declares it receives
c.on("welcome", w => console.log(w.code));  // typed messages from the server
```

An ol `int` has no bound, so the client never rounds one: `Int` is a `number` while it is
a safe integer (below 2^53 in size) and a `bigint` beyond, and a field sent to the server
(`IntIn`) may also be a decimal string. Rows of shared state are told apart by their wire
text, so two ids that a `number` would round to one stay two rows. A `newtype` is a
branded type (`TodoId`, made with `asTodoId(n)`), so ids of different kinds do not mix in
TypeScript either.

So an existing TypeScript or JavaScript front end (or a mobile app) can use an ol server.
The generated code uses only erasable TypeScript syntax, and passes `tsc --strict`.

## Ticks in parallel

`ol run` runs several ticks at once on worker domains (`--workers N`; by default the
machine's cores, at most 8; `--workers 1`, and dev mode, run one at a time). The
runtime is built with OCaml 5 for this (the `ol-dev:par` image, `docker/par`; with
OCaml 4 every tick runs on the main thread). Whatever runs in parallel, what clients
see is a serial run in `rid` order: every reply, message, stored fact and replica
update is the one that running the ticks one at a time would have produced.

Each event gets its `rid` when it arrives, so its inputs are fixed before its tick
runs. Waiting events are taken in `rid` order, a batch at a time, and all ticks of a
batch run on the current state. They are then committed in order, as long as each
one computed what it would have computed serially:

- a tick that left the state as it was (a GET, a message that is only answered)
  commits as it is, and so does the first tick that changes the state;
- the ticks after one that changed the state started from a state that is no longer
  current, so they run again, in the next batch (unless the state is partitioned,
  below).

`Parallel.commit_serial` (`theories/Parallel.v`) proves that the committed results are
exactly those of a serial run of the same events, and `Parallel.serial_outputs` that
each is a tick of a state `Platform.reach_ev` covers, so every property holds of
everything a parallel run stores and sends. The scheduler's decision
(`commit_count`) is that extracted function.

So reads scale with cores, and writes serialize: a program that changes its state on
almost every tick gains nothing, unless its state is partitioned. When running ticks
again wastes, on average, more than half of what running them in parallel took, the
runtime takes fewer at a time, and tries more again after a while (`OL_PAR_FIXED=1`
keeps every batch as wide as the workers); this only changes speed, never results.

### Workers on other machines

```
ol worker app.ol --worker-key key.txt --listen 0.0.0.0:9200 --workers 8   # on each worker machine
ol run app.ol --workers 4 --remote-workers hostA:9200,hostB:9200 --worker-key key.txt
```

A batch can also be computed partly on other machines. Each remote worker keeps a copy
of the state. For each batch it is sent the changes since its last batch and its share
of the inputs. It computes each tick on the batch's state with the same verified core
(`Partition.step_d`) and sends the results back. The server commits the whole batch as
it does for its own domains, through `Partition.sched` (or `Parallel.commit_count`).
`sched_serial` holds whoever computed each result, as long as it was computed on the
batch's state, so clients still see a serial run. The worker checks that its copy has
the size of the server's state, and refuses a server running another program (by a
digest of the compiled core). A worker that fails or goes away only means its ticks run
again here.

Both sides hold the same secret (`--worker-key FILE`, at least 16 bytes; both commands
require it). A connection starts with a fresh nonce from each side, and every message
after that carries an HMAC-SHA256 under a key derived from the secret and both nonces,
with its direction and a sequence number, checked before the message is read. A peer
without the secret is refused, and a message cannot be changed, replayed or reordered.
The link is authenticated, not encrypted: run it on a network where the state may be
seen. Messages are in the proved codec of `theories/Codec.v`, never OCaml serialization.
`--listen PORT` listens on the loopback interface only; give a host (`0.0.0.0:9200`) to
listen on the network.

This spreads the work of computing ticks, not the state: the server holds the state
and orders every tick, like a sequencer. Splitting the state itself across machines (a
shard per group of partitions, which needs local ticks on disjoint partitions to be
proved to commute) is not done. Remote workers pay off when ticks are expensive
compared to a round trip and the size of a batch's changes. `parcheck` takes
`OL_REMOTE=host:port` with `OL_REMOTE_KEY=FILE`: run against a worker in another container, its parallel runs of
`bench/rooms.ol` agree with serial ones.

### Partitions

```
partition lobby, stage, pname, at, viewer by l.
```

says that each fact of these state relations belongs to the partition its column `l`
names: here, a lobby. Every relation listed must be state, with a column `l`, of the
same type in all of them. The views and outputs that follow from them are found by
the compiler: one whose rules read the facts of one partition, and keep its value in
one of their columns, is in that partition too. Everything else is global: inputs,
the state not listed, and the other views.

A program can have several partition declarations, for groups of relations that are
partitioned independently:

```
partition player by conn.
partition lobby, line by lobby.
```

A tick that renames a player touches only that player's partition. A tick that talks in
a lobby touches only that lobby's. So ticks of different players and lobbies run in
parallel (`examples/arena/arena.ol`). Each declaration has its own column, and the
relations in one declaration have one type for it. A relation is in at most one
declaration. All the declarations make one spec for the verified checks: a fact's
partition is the value in its partition column, whatever group it is in. So a player
and a lobby whose partition values are equal (both `5`, say) count as one partition,
and their ticks take turns. That costs parallelism, never correctness. A rule that reads
a player and that player's lobby reads two partitions, like a rule that reads two
lobbies.

A rule is *local* when every partitioned fact it reads (with or without `not`) is in
one partition, named by one variable in their partition columns, and its head is in
that partition too; or when it reads no partitioned facts at all. An output that no
rule reads, such as a reply to a request or a message to a connection, may also be
made from one partition without naming it:
`response(rid, 200, "text/html", page(rows)) :- items(rid, room, rows)` is local
although `response` has no column for the room. A tick is local when every rule that
can fire in it is local; a rule cannot fire when it reads, positively, a relation
that has no facts in this tick (an input this event does not have, or a view only
such rules make). So a rule may read across partitions as long
as it reacts to an event: in a lobby server, joining checks that the connection is in no
lobby (`not at(c, _, _)`), but only on ticks with a `join` message.

Ticks of different partitions run in parallel. A local tick computed on a state that
others have changed since is brought up to date by running it again on just the
partitions that changed, each alone with the global facts (`Partition.resolve`),
which costs little when partitions are small. A tick that changes a global fact makes
the ticks after it in its batch run again in full, and a tick that is not local
commits only when nothing changed before it in its batch. Neither is ever wrong; it
is only slower.

What is proved (`theories/Partition.v`):

- `tick_decompose`: for a local tick, the tick restricted to a partition (and the
  global facts) is the tick of the state restricted to that partition, restricted to
  it, for the next state and the outputs alike (except the outputs made from one
  partition without naming it, which `patch_out` covers); `tick_part` and `run_part`
  say the same for any set of partitions.
- `resolve_correct`: a tick brought up to date this way is exactly the tick on the
  current state.
- `sched_serial`: what a batch commits is a serial run of its ticks in `rid` order;
  `sched_outputs`: each committed tick is a tick of a reachable state, so the
  properties hold of everything it stores and sends.

The last two assume that the ticks of that serial run finish within the fuel bound
(`Termination.tick_terminates`: every tick does, for a large enough bound; the
runtime's bound of 100000 rounds is never reached in practice). The partitions a
tick is run again on, and whether it is local, are computed by the same extracted
functions (`dirty`, `tick_local`).

The compiler reports what runs in parallel:

```
partitioned (theories/Partition.v): room, note, member by r; 3 views and outputs follow them
  ticks of different partitions run in parallel: say, make, other messages, clock
```

and rejects a rule that reads across partitions and can fire in every tick, since
then no tick could run in parallel:

```
rooms.ol:20:1: this rule reads more than one partition (partition by r), and it can fire in every tick:
    owners(o) :- room(r, o).
  it makes owners facts from facts of one partition (room(r, o), partition r), but owners has no column for the partition: give owners one that holds r.
  Give it one partition variable, or make it react to an event (an input fact only some ticks have, such as a message): those ticks run alone, the others in parallel.
```

A view, unlike such an output, must keep the partition in a column when it is made
from one partition, since rules read it: here `owners(r, o) :- room(r, o).`, with
`view owners(r: str, o: int)`.

An output made from one partition without naming it is brought up to date by the
partition each instance of its rules read: the instances that read a partition that
changed are made again on that partition alone, the others are kept
(`Partition.proj_out`; `patch_out` proves the result is the tick's outputs on the
current state).

The other errors of a `partition` declaration name the relation: `only one partition
declaration is allowed: list every partitioned relation in it`, `unknown relation R`,
`R is named twice`, `only state relations are partitioned; R is not state (views and
outputs follow from their rules)`, `R has no column l to partition it by`, `R's column
l is str, but S's is int: a partition column has one type`.

## Hosting on Cloudflare

`ol-cloudflare`, in [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web), serves a program
from Cloudflare Workers and Durable Objects:

```
ol-cloudflare case.ol deploy/ [--cache-gets] [--instances] [--static DIR] [--strict]
cd deploy && npx wrangler deploy
```

It checks and proves the program (and its client) as `ol check` does, without the proofs
remembered beside the source, then writes it as a Cloudflare Worker with Durable Objects:

| file | what it is |
|---|---|
| `worker.js` | the Worker and the Durable Object `OLProgram` (`cloudflare/worker.js` there) |
| `olserve.js` | the verified core as a server: the same extracted tick as `ol run` (incremental, on a carried state), compiled by js_of_ocaml (`web/olserve.ml`) |
| `ol-files.js` | the compiled, proved server program, and the static files `ol run` serves (`ol.js`, `ol-dom.js`, `/client.olc`, widgets) |
| `wrangler.toml` | written only when there is none: the Durable Object, its SQLite storage, the cron trigger, the R2 bucket of the blobs port. Yours to change; `ol-cloudflare` never rewrites it |

A Durable Object is the server. It runs every tick, one at a time, as `ol run --workers 1`
does: HTTP requests and WebSocket messages go to it, and it keeps the connections. The
state lives in its SQLite storage, one row per fact. Each tick's change is written in one
transaction before any reply, message or request leaves. A tick that fails, or whose change
cannot be stored, did not happen: nothing it would send leaves, and the next tick starts from
the state that is stored. When it starts, the object checks the stored state against the program's
properties and keys, as `ol run` checks its database, then runs `boot(rid)`. If a new
version of the program declares a state relation differently, that relation's stored
facts are dropped.

**Instances** (`--instances`): one object per instance of the program, each with its own
state, at `/i/NAME/...` (a name of up to 64 letters, digits, `_`, `.` and `-`). The program
sees the path after the prefix, and the header `x-ol-instance: NAME`; a page's links
stay inside the instance when they are relative paths. A case-management tool keeps one
instance per case (`examples/casefile/casefile.ol` there). Whoever may use the app makes an
instance by asking for a new name, up to `OL_MAX_INSTANCES` of them (10000). Without the flag, one object
(`main`) serves everything.

**Who is asking**: put a Cloudflare Access application in front of the Worker and set
`ACCESS_TEAM_DOMAIN` and `ACCESS_AUD` in `wrangler.toml`'s `[vars]`. The Worker then
checks the assertion of every request (its RS256 signature against the team's published keys,
audience, issuer and expiry) before it serves anything, static files included, and gives the
program the signed-in account's email as the header `x-ol-user`. A request without a valid
assertion is refused (403), and an `x-ol-user` a client sends itself is dropped. The assertion
and Access's cookies do not reach the program: they sign in whoever has them. A WebSocket is
closed when the sign-in it was opened with ends. So `header(rid, "x-ol-user", u)` is the
viewer, and a property such as `always blob_send(rid, id) => viewer(rid, _) && file(id,
...)` is about real identities. Without the two variables (`wrangler dev`), requests are
anonymous, or `OL_DEV_USER` in `.dev.vars` names a user for local development; never set
it on a deployed Worker. `node tests/worker/access.mjs deploy/` (there) runs a built
Worker's handler on signed, expired, forged and unsigned assertions. A WebSocket's user
reaches the program through the access port (below).

The rest of the platform maps onto Cloudflare like this:

- **Requests**: the limits and refusals of `ol run` ([The HTTP platform](#the-http-platform)):
  a 64 KiB head, `OL_MAX_FIELDS` fields, headers and cookies, no state-changing request from
  a page of another site, a status of 200 to 599, and a 500 that gives the request's number,
  with the reason in the Worker's log. A body, a WebSocket message and a reply from the network
  are at most 1 MiB.
- **Static files**: the Worker serves them itself, with ETags (a browser that has them gets
  a 304), and Cloudflare compresses them. A page served below the root (an instance,
  `/i/NAME/`) tells `ol-dom.js` where the program's files and socket are with
  `<meta name="ol-base" content="./">`; without it they are at the root, as under `ol run`. `--static DIR` adds every file under `DIR` at its
  path (a stylesheet, images, fonts), typed by extension, but for names that begin with a dot
  (`.env`, `.git`; `.well-known` at the top is served), which it lists; with instances, `/i/NAME/app.css`
  is `DIR/app.css`, so a page links it as `app.css`.
- **`clock(rid)`**: a cron trigger, once a minute. So `eventually ... by D on clock` is met
  within a minute of `D`, not within a second. With instances, an index object remembers which
  exist, and each minute the clock reaches `OL_CLOCK_BATCH` of them (400), in turn: with 1000
  instances, each within three minutes.
- **`to net`**: `fetch()`, built from the contract alone like the net port: no redirects,
  the 1 MiB cap, the 60 seconds (`OL_NET_DEADLINE`), secrets taken out of replies. A secret
  comes from the Worker's secrets (`wrangler secret put NAME`), and `ol-cloudflare` lists the
  ones the program needs. It goes over `https://`, to `localhost`, to a binding (`NAME.internal`)
  or to a host that `OL_NET_ALLOW_HTTP_SECRETS` names. A streamed reply (`reply stream`) is read
  one piece at a time, each piece's tick run before the next is read; a piece is at most 1 MiB
  (a longer one is cut), and a stream without a whole piece for 5 minutes is given up.
  The verified message decoder recurses once per byte, and a JavaScript stack does not hold a
  long message, so `olserve.js` reads messages in a loop, and takes what it read only if the
  verified encoder gives the same bytes back. A reply's JSON is parsed by the verified parser;
  picking the fields of `reply json(...)` out of it is the adapter's code, tested against the core's.
- **`password_hash`**: the runtime's `node:crypto` PBKDF2 (the `nodejs_compat` flag), about
  100 ms where digestif's OCaml compiled to JavaScript takes seconds. Its results are
  the same bytes.
- **Ports**: a Worker runs no processes, so a program's ports must be the platform's own,
  which the Durable Object implements: `extern blobs = "%blobs".` and `extern access =
  "%access".` (any names; the command says which). Another command is refused. `ol run`
  does not provide these two yet, and says so.

### Files: the blobs port

A state holds facts, not files. A program that keeps uploads (evidence, images,
recordings) declares the blobs port, and the Worker keeps the bytes in a private R2
bucket (`BLOBS` in `wrangler.toml`; create it with `wrangler r2 bucket create NAME`),
one key per file, under the instance's name:

```
extern blobs = "%blobs".
input  blob_stored(rid: int, id: str, user: str, name: str, ctype: str, bytes: int, sha256: str) from blobs
output blob_send(rid: int, id: str) to blobs
output blob_delete(rid: int, id: str) to blobs
```

- A browser (or a tool) uploads with `PUT /__blob?name=FILENAME` (the file as the body,
  its `Content-Type` kept), or a page posts a plain form to `__blob`
  (`<form method=post action=__blob enctype=multipart/form-data>` with
  `<input type=file name=files multiple>`: no JavaScript). The Worker stores each file
  under a fresh random id, so no upload ever overwrites another, hashes it, and then runs
  a tick with `blob_stored(rid, id, user, name, ctype, bytes, sha256)`, `user` the
  uploader's `x-ol-user`. The program's rules decide what the file is (record it, or
  not). A PUT is answered with JSON, `{"id", "name", "bytes", "sha256"}`; a form is sent
  back to its page. If the tick fails, the file is removed and the reply is a 500. A file
  is at most 16 MiB and its name 255 characters, and a form has at most 16 files, 16 MiB
  together; all of them are checked before one is stored.
- Without a rule against it, anyone who can reach the Worker can upload, and the bytes are
  stored before a tick is asked. `checked user != "".` in `blob_stored`'s block refuses an
  upload nobody signed in for, and the Worker then removes its file.
- A request's tick that emits `blob_send(rid, id)` is answered with that file as the
  body: the program's `response(rid, 200, ctype, "")` gives the status and type (an
  empty type takes the file's own), and its `response_header` facts come too. So who
  may download what is a rule, and a property of `blob_send` proves it.
- `blob_delete(rid, id)` removes a file. A program that declares no `blob_delete` can
  remove nothing: `examples/casefile/casefile.ol` (there) keeps originals that way.

The Worker is trusted for this: that it stores what it was sent under the id it reports,
reports the right hash, and serves the file `blob_send` names. The proofs cover the
program's part: when a file is recorded, who gets one, and that nothing else leaves
through the net port (a `to net` contract cannot carry a file; files go only to browsers,
through `blob_send`).

### Connections: the access port

```
extern access = "%access".
input  ws_user(rid: int, conn: int, user: str) from access
```

Right after a WebSocket opens (`ws_open(rid, conn)`), a tick of its own brings
`ws_user(rid, conn, user)`: the `x-ol-user` of the request that opened it (`""` when
anonymous). A program keeps `state who(conn, user)` from it and scopes what it shares
by that.

**`--cache-gets`**: the Durable Object remembers the reply to a GET that changed nothing,
sent nothing and made no request, until the next tick that changes the state. Each such
reply carries an ETag (this build of the program and the state's version) with
`Cache-Control: private, no-cache`, so a browser asks again every time and gets a 304 until
the state changes. A reply is kept for requests with the same path and query and the same values of
the headers the rules read. None is kept if a rule may read any header, if the request has a
cookie, an `Authorization` header or a signed-in user, if the reply sets a cookie or says
`private` or `no-store`, or if a second run of the tick, with another `random`, another id
and the time a day later, gives another reply. At most 256 replies are kept, 8 MiB together.
What that second run cannot see is a time further off: a page that shows posts once their
date has passed can stay stale when the date is more than a day away. Publishing from a
`clock` tick, which changes the state, is fine.

**Settings**: variables of the deployment (`[vars]` in `wrangler.toml`), beside
`ACCESS_TEAM_DOMAIN` and `ACCESS_AUD`:

| variable | |
|---|---|
| `OL_MAX_FIELDS` | the most form fields, headers or cookies in a request (2000) |
| `OL_NET_DEADLINE` | the seconds a `to net` request has for its whole reply (60) |
| `OL_CLOCK_BATCH` | how many instances the clock reaches each minute (400) |
| `OL_MAX_INSTANCES` | how many instances there may be (10000) |
| `OL_ALLOW_CROSS_ORIGIN_POST` | `1` lets pages of other sites send requests that change state |
| `OL_NET_ALLOW_HTTP_SECRETS` | hosts that secrets may go to without encryption, separated by commas; `1` is any |
| `OL_SHOW_ERRORS` | `1` puts the reason of a 500 in the reply, which can name the program's facts (for `wrangler dev`) |
| `OL_DEV_USER` | who everyone is while Access is off (for `wrangler dev`) |

WebAssembly would not make things more compatible: the core compiled by js_of_ocaml
runs on any Workers runtime, and starts in about 0.1 s (decoding a large program is most
of that). wasm_of_ocaml would make long ticks faster, at the cost of a bigger upload and
a slower start.

## Generated code (opt-in)

By default every tick runs through the incremental evaluator. With `OL_GEN` set, the
server runs ticks through code generated from the program instead, when there is code for
it; which code runs only changes speed, never results (`GirServer.gst_tick_spec`: every
tick is `tick`). `ol gen code FILE OUT.cmxs` prints the proved generator's code for a
program as an OCaml plugin, and `OL_GEN=1 ol run FILE --gen OUT.cmxs` runs it.
`OL_GEN_KIND` picks among the kinds of code, the first one that exists (default `hmc`):
`h` keeps the state's tables between ticks and updates them in place, `m` also skips the
strata whose relations did not change, `c` carries the tables without updating them in
place. `OL_GEN=check` runs the evaluator beside every generated tick and reports any
difference, with the first relation that differs. A generated tick that cannot go on (it bails) falls back to the evaluator, and
the tables are built again from the state at the next tick.

### WebAssembly: `OL_GEN_KIND=w` (experimental)

`OL_GEN=1 OL_GEN_KIND=w ol run FILE` compiles the program's in-place code (the code `h`
runs) to a WebAssembly module and runs it in wasmtime, in the server's process. It needs
no plugin; `ol run` prints whether the module compiled, and if it did not (a construct or
a primitive the compiler does not take yet), ticks run as usual. The state's tables live
in the module's memory between ticks; each tick writes its input facts into the module,
runs one step, and reads back only the outputs and the facts added to and removed from
the state, which storage and replication use as they do any tick's.

`ol gen wasm FILE [OUT.wasm]` writes a module of the whole tick and a companion
`OUT.wasm.olcert`. `ol verify OUT.wasm` checks the artifact without its source;
`--expect-contract SHA256` pins an approved program and its claims. Artifact
generation uses a fixed profile with only proved primitives and no experimental
rewrites. Verification checks supplied refutation trees and bottom-up compiler
equations, then matches every submitted WASM byte against the certified module.
It does not call the recursive backend or regenerate a flat binary. The compiler
certificate checker and byte matcher are extracted from Rocq: acceptance implies
the reference compiler's exact encoded output. This is not a succinct proof
system, and checking these explicit certificates is currently slower than the
backend on small fixtures. Uploaded proof-cache successes and native compiled
objects are never evidence.
See [artifact certificates](artifact-certificates.md) for the format, standalone
verifier, input premises, verification costs and hosting boundaries.

The repository contains compiler, load/dump, memory-footprint and primitive
proofs (`theories/GirWasm*.v`, `theories/WasmLib.v`). By default the running
backend uses `WasmLib.mixed_lib`: proved primitive instances where available,
with `GirWasmBench.bench_lib` fallbacks elsewhere, and the component proofs do
not establish an end-to-end theorem for every module that mixed backend runs.

`OL_WASM_LIB=proved` (with `OL_WASM_FUSE` unset) selects the proved profile
instead. Its module comes from `GirWasmEntry.wasm_compile`: the in-place
generator's programs compiled with the proved library `WasmLib.proved_lib_st`
only. For every program that function accepts, `theories/GirWasmEndToEnd.v`
proves that a `load` that returns leaves the module holding the loaded state,
and that a `step` that returns leaves it holding `tick`'s next state, with rows
that decode to `tick`'s outputs and to the facts added to and removed from the
state (`wasm_load_sound`, `wasm_step_sound`, `wasm_run_sound`,
`wasm_step_gst`). The profile refuses, and the evaluator then runs, a program
with a state relation that has a pure copy rule (`next R(x) :- R(x).`; a copy
rule with any other literal in its body is accepted), with an output or state
column that is not an integer, string, boolean or unit, or with a built-in the
proved library has no instance for (most often `chars`). In both profiles the binary encoder,
wasmtime and the host glue are trusted, and a step that traps is not covered by
any theorem. Outside a sandbox, `OL_GEN=check` compares
generated results with the reference evaluator. Sandbox servers run Wasm only,
without that comparison or a reference fallback; see the hosting runtime guide.

What happens when something goes wrong, and the limits:

- Outside a sandbox, a step that traps (an integer past the evaluator's range in an intermediate result, an
  allocation past the memory limit, the time limit, any other trap) is a bail: the tick
  runs through the evaluator, and the module's tables count as lost, so the next tick
  loads them again from the state. A rollback (a failed check, a failed commit, dev mode's
  time travel) does the same: the module only steps the tables of the last state it
  loaded, and any other state loads its own.
- In a sandbox, a trap stops the server or hosted instance before commit. It is never
  retried through the OCaml evaluator. Sandbox linear memory is capped at 128 MiB and
  each call has a roughly 100 ms deadline, independently of the following defaults.
- `OL_WASM_TIMEOUT_MS` (default 5000): a call into the module that runs longer traps.
- `OL_WASM_MAX_MEMORY` (bytes, default 1 GiB): the module's memory does not grow past it;
  an allocation beyond it traps.
- `OL_WASM_GAP` (bytes): the room a step has, below its inputs, to keep the tables' new
  rows and strings in. By default twice the size of the tables when they were last
  loaded, at least 64 KiB. A step that needs more keeps everything it allocated instead,
  which only uses more memory until the next reclaim.
- `OL_WASM_RECLAIM` (bytes): when the memory the tables hold, garbage included, passes
  this, the tables are compacted (by default when it passes twice their size at the last
  load or compaction, at least 4 MiB). When every table has only `int`, `bool` and unit
  columns, the module compacts them itself (proved: `theories/GirWasmReclaimSound.v`);
  otherwise, or when the memory cannot hold the copy, the server reads the tables out and
  loads them again. `OL_WASM_RECLAIM_MODE=host` always reads them out and loads them
  again (for comparison).
- `OL_WASM_PROF=1` prints, at exit, the steps run, the time spent in the module per step,
  and the reclaims with their time; each trapped step is printed when it happens.
- With generated code of any kind, `ol run` runs ticks one at a time, not in parallel
  batches.

## What is trusted

| part | status |
|---|---|
| checker (`wf_prog`), `tick`, monitors | proved in Rocq, extracted to OCaml |
| property checker (`props_ok`, `inv_check`) | proved sound in Rocq (`theories/Props.v`), extracted to OCaml |
| `always next`, keys, answers (`next_ok`, `derived_keys_ok`, `state_keys_ok`, `answers_ok`) | proved sound in Rocq (`Temporal.v`, `Static.v`, `Answers.v`), extracted to OCaml |
| guessing view lemmas and choosing which keys to try | untrusted; every guess must pass the verified checker |
| ownership (`own R by O`, `Elab.desugar_updates`): `O#next` as copies of `O`'s next rules' bodies, the guards it adds | trusted for meaning, small: what is proved is `always next R(...) => O#next(key)` (`Temporal.v`); that `O#next(k)` holds exactly when the next state has `O`'s key `k` follows from its rules being those bodies. `runtime/test/own_checks.ml` checks that every owned fact has its owner on the states of 4000 random ticks |
| the checker's step budget (`refute_fuel`), read from `--check-budget` | trusted realization of a constant; harmless, since every soundness theorem holds for any budget |
| compiler (parser, types, strata) | untrusted for safety: its output must pass the verified checker. For meaning, the proofs are about its translation of the program's outcomes, which `ol check --show-core` prints |
| translating properties and the columns of keys and `answers` (`Surface.tr_sprop`, `Surface.tr_cols`) | proved in Rocq (`theories/Surface.v`): `tr_eval` (a translated expression, function calls inlined, has the value the surface expression has), `tr_sprop_ok` (a translated property holds of a fact exactly when the property as written does), `tr_key_ok`; extracted to OCaml |
| the surface tree of a property (`Elab.surf`: the parsed text with operators as written and calls not inlined), the parser, and the translation of `eventually`, `share` and page templates (parts and `{with}` included: `runtime/test/part_checks.ml` compares a page with parts to the page written out) | trusted; `runtime/test/spec_agrees.ml` checks them against a reference semantics on random programs: properties (`always`, `always next`), keys, `answers`, `share ... to viewer by`, `collect` and page templates |
| platform input facts (`inputs_of`) and their properties | proved in Rocq (`theories/Platform.v`), extracted to OCaml |
| extraction, OCaml runtime, HTTP and WebSocket I/O (sockets, headers, framing, keep-alive, limits; the epoll loop, `runtime/src/ol_ioset.c`), SQLite storage | trusted (`runtime/test/ws_agrees.ml` checks the handshake and framing; `par_agrees.ml` runs requests and messages over real sockets) |
| files and worker messages: headless bundles, the Wasm cache, dev recordings, the admission manifest, remote workers' batches (`Codec.cd_decode` and the conversions of facts, programs, properties, schemas, events and column types) | proved in Rocq (`theories/Codec.v`: `cd_roundtrip`, decoding the bytes of a tree gives it back; `prog_cd`, `db_cd`, `schema_cd`, `props_cd`, `event_cd`; the decoder is total and checks every count and length against the input's size), extracted to OCaml. Trusted, small: OCaml's bounds-checked `String.get` and `String.sub` as its two string accessors (`runtime/test/codec_checks.ml` compares them with their definitions and fuzzes the decoder), building and taking apart trees (`runtime/codec/cdio.ml`), and the remote workers' keyed link (`runtime/src/remote.ml`: nonces, HMAC-SHA256 per frame, a frame size limit; `remote_checks.ml`) |
| the bits of `random(rid, hex)` (`/dev/urandom`), and which headers a reply may add (`Server.program_header`) | trusted; `runtime/test/egress_checks.ml` tests the header rules, sandboxed and not |
| `str_split` as `String.split_on_char`, `url_dec` as a buffer loop | trusted; checked against their list-based definitions on 200k strings (`platform_agrees.ml`) |
| message codec (`encode`, `decode`) | proved in Rocq (`theories/Protocol.v`); `platform_agrees.ml` also round-trips 20k random messages |
| JSON reply decoder (`json_get`, and `json_get_at` for fields read by path, scalars and lists of tuples, for `reply json(...)`) | proved in Rocq (`theories/Json.v`: typed, exactly the declared fields or what their paths find, each list the array's elements in order, decodes every canonical encoding; plain paths are the flat decoder); `json_agrees.ml` compares both with Python's `json` on 20k random documents per shape (flat, nested, lists) |
| `String.length`, `Z.of_nat`, the decoder's digit test as OCaml's own operations | trusted; the digit test is checked on all 256 characters |
| lengths and positions (`nat`) as machine ints, and the conversions between them and integers (`Pos.to_nat`, `N.of_nat`) as Zarith's | trusted; a number that a program or a client writes is compared as an integer before it becomes a length (proved), and a conversion that does not fit raises instead of wrapping (`runtime/test/long_numbers.ml`) |
| `ol.js` (the core in the browser) | the same proved code, compiled by js_of_ocaml (trusted, like the OCaml compiler); integers are exact (Zarith on zarith_stubs_js) and cross to JavaScript exactly: a number when safe (below 2^53), a BigInt beyond; an inexact number from JavaScript is refused, not rounded |
| `/client.olc`, the compiled client the browser runs | written by `ol` after it checked the client; the browser does not check it again, and trusts it as it trusts `ol.js` from the same server |
| `/client.plan`, the client's plans | the decoded program, `Plan.iplan_of` of it (the strata's reads, heads and indexes) and its well-formedness, computed by `ol` with the proved functions and written next to `client.olc` in a plain binary form (named by the program's hash), so the page loads from it alone and `ol.js` only compiles the rules; when it is missing or cannot be read, `client.olc` is fetched and the plans are built |
| a page's JavaScript (drawing, input) | trusted; in the voxel game it holds no game logic and no codec |
| `ol-dom.js`, the renderer of pages drawn from facts | trusted, about 400 lines; no application logic; refuses script-like elements, `on*` attributes and `javascript:` URLs |
| the browser inputs' keys (one click, submission, clock reading per tick; one value per URL parameter and stored key) | trusted, by construction of `ol.js` and `ol-dom.js` |
| `str_cmp` as OCaml's native string comparison | trusted; tested against the proved definition (`runtime/test/str_cmp_agrees.ml`) |
| `ceq` (character equality) as `Char.equal` | trusted; checked on all 65536 pairs (`ceq_agrees.ml`) |
| `sha256`, `hmac_sha256`, `password_hash` as digestif (its C implementation in `ol`, its OCaml one in `ol.js`), with PBKDF2 as the RFC's loop over its HMAC | trusted; both implementations checked against the definitions in `Crypto.v`, extracted as they are, on 640 random inputs, and against the FIPS 180-4, RFC 4231 and RFC 7914 vectors (`crypto_agrees.ml`) |
| `str_rewrite` (behind `escape`) as a buffer loop | trusted; `escape` checked against the list-based `escape_ref` on 200k strings (`escape_agrees.ml`) |
| the byte-string built-ins (`Expr.str_slice`, `str_slice_chars`, `str_byte`, `str_of_byte`, `str_find`, `str_splits`, `str_repeat`) as OCaml string operations (`String.sub`, a search loop, `Bytes.blit_string`); `repeat` raises `Out_of_memory` where its result would exceed OCaml's largest string | trusted; checked against their list-based definitions (`slice_l`, `cslice_l`, `byte_l`, `of_byte_l`, `find_l`, `split_l`, `repeat_l`) on 200k random strings with multi-byte, stray and truncated UTF-8 and positions far out of range, and `from_byte` on -300..300 and huge numbers (`bytes_agrees.ml`); `spec_agrees.ml` also checks the surface names against a reference written from the documentation. `rev` is extracted as proved (`Expr.rev_val`) |
| `String.eqb`, `str_cmp`: answer equal for physically equal strings | sound by construction (strings are immutable) |
| `SecondaryIndex.secondary_same`: physical identity of immutable row lists, then the extracted `facts_eqb` fallback (also what `RecIndex`, `SecondaryPatch`, the ordered buckets and the next step's sorted-list check `SecondaryTick.sorted_known` use to recognize unchanged rows) | trusted extraction shortcut; `runtime/test/secondary_index.ml` compares it with structural equality for shared, copied, changed and malformed rows. Bucket construction, lookup, exact scan-result equality and retained-row accounting are proved in `SecondaryIndex.v`; `SecondaryTick.v` connects the cache to the existing incremental tick proof |
| integers as Zarith big integers (`ExtrOcamlZBigInt`) | standard library extraction; exact, no overflow |
| the proof cache (`.ol-cache/`): that an obligation it remembers as holding was proved by this build's verified checker | trusted, small (`runtime/lang/proofcache.ml`), with whoever holds the user's key, which signs its files; what an obligation reads is proved (`Cache.v`); `--fresh`, `OL_NO_CACHE=1`, or `--sandbox` takes the disk cache out |
| counterexamples, suggested fixes, dev mode, dev tools, replay | untrusted; they only explain, edit source the checker then checks, or show things |
| `eventually` (the liveness checker `lcheck`, and `eventually_met` over runs) | proved in Rocq (`theories/Live.v`); the certificate search is untrusted |
| a clock tick every second, and the time of each event (`time(rid, ms)`, the operating system's clock when it arrived) | trusted: the platform's timer and clock; `eventually ... on clock` counts on them (and on those ticks committing) to turn "the first clock tick whose time is at or after the deadline and that commits" into about a second after it; without `on clock`, nothing makes a tick come |
| port handlers and widget scripts | not trusted and not needed: proofs hold whatever they send (port messages are let in by their contracts). They can reach the network themselves, which is why `--sandbox` forbids them |
| outbound contracts (`flow_check`) | proved sound in Rocq (`theories/Flow.v`, `flow_check_sound`, about runs in which every tick commits: the whole guarantee only under `--sandbox`, which keeps rollbacks from depending on secrets), extracted to OCaml |
| what a request can depend on (`runtime/lang/egress.ml`) | untrusted; the labeling it infers must pass the verified checker |
| the net port (`runtime/ports/olnet.py`) | trusted, small: builds each request from its contract alone (method, URL, headers, secrets, fixed fields), never follows a redirect, removes secrets from replies |
| static cost bounds (`ol check --bounds`, the sandbox's refusal of unbounded rules): `Bound.ebound` | proved in Rocq (`theories/Bound.v`, `ebound_sound`), extracted to OCaml. Trusted, small: walking a rule's body to give each variable its bound and adding up the bounds of its expressions, and printing a bound as a polynomial (`runtime/lang/bounds.ml`) |
| tick bounds (`--sandbox`: `--state-facts`, `--input-facts`, `--value-size`, `--tick-limit`): admission and input/state quota checks | proved for the reference incremental evaluator in Rocq (`theories/CostCheck.v`, `sandbox_tick`, with costs in `theories/Cost*.v`), extracted to OCaml. Sandbox execution uses compiled Wasm with no reference comparison or fallback; W remains an admission policy, not a proved Wasm cost or host-memory bound. The Wasm backend and host glue retain their documented trusted boundaries. Successful compiled-only dispatch refines the existing dispatch (`GirServer.gst_tick_compiled_agrees`) |
| the sandbox (`--sandbox`): Content-Security-Policy and nosniff headers, no scripts served by the program, no markup that leaves the server without a click (`Markup.check`), redirects only to the server (`local_url`), `ol-dom.js` URLs only to the server | trusted, enforced by the platform and the browser; `runtime/test/egress_checks.ml` and `server_checks.ml` test the URL, markup and content-type checks |
| scheduling parallel ticks (`step`, `commit_count`; with partitions `tick_local`, `dirty`, `resolve`) | proved in Rocq (`theories/Parallel.v`, `theories/Partition.v`), extracted to OCaml |
| guessing which views and outputs are partitioned, and which kinds of tick run alone | untrusted; the verified `rule_local` and `tick_local` decide |
| running ticks on worker domains (`runtime/src/pool_ocaml5.ml`) and committing their results in order (`Server.drain`), several ticks to one storage transaction, their effects held until it is synced (group commit); not storing or syncing a tick whose state the scheduler found unchanged; remembering `tick_local` for each set of input relations (`Partition.tick_local_set`); how many ticks a batch takes | trusted; `runtime/test/par_agrees.ml` checks parallel runs against serial ones, in process and over HTTP and WebSockets, and `runtime/bench/parcheck.ml` does so with random messages for any program |
| OCaml 5's domains and parallel garbage collector | trusted, like the OCaml compiler |
| `olserve.js` (the core as a server on Cloudflare, `web/olserve.ml` in `Outcome-Lang/web`) | the same proved code, compiled by js_of_ocaml: the incremental tick on a carried state (`gst_tick`), the outcome checks (`key_step`, `answers_rows`), the inputs of each event (`inputs_of`, with JSON replies), the shared relations' messages (`share_step`, `snap_step`); messages read in a loop and checked with the verified encoder (`web/wire/ol_wire.ml`); trusted, small: wiring them as `runtime/src/server.ml` does, the reply rules (`Server.respond`, copied), and picking the fields of a JSON reply |
| the Durable Object (`cloudflare/worker.js` in `Outcome-Lang/web`): storing each tick's change before sending, the connections, `fetch()` for `to net` (as the net port), the cron clock, cached GET replies (`--cache-gets`), one object per instance (`--instances`), the blobs port (R2: a fresh id per upload, the hash it reports, serving the file `blob_send` names) and the access port | trusted, about 1000 lines; Cloudflare's Durable Objects run one event at a time and store in SQLite |
| the Worker's check of Cloudflare Access assertions (RS256 against the team's published keys, audience, issuer, expiry) and the header `x-ol-user` it sets from it, never from a client | trusted; `tests/worker/access.mjs` in `Outcome-Lang/web` runs a built Worker's handler on signed, expired, forged and unsigned assertions |
| `password_hash` through `node:crypto`'s PBKDF2 on Cloudflare | trusted, like digestif; the same function, which the test vectors pin down |
| with `OL_PLOCAL=1` only (off by default): running a serial local tick on just the partitions it may touch | the tick, the choice of partitions and the splice are proved (`PLocal.pl_tick_correct`, extracted); trusted: the cache it assumes (`PLocal.cache_ok`, kept by `runtime/src/plocal.ml`): for the current state, the remembered quiet tick of the global facts (`quiet_glob`) and of each partition with state (`quiet_part`), one per such partition, and `prep`, `crels` and `tick_local` remembered per program or set of input relations. `OL_PLOCAL=check` runs the full tick too and stops on a difference, and `runtime/bench/plcheck.ml` does so with random messages for any program |
| each connection's share of a tick's changes, computed once for all connections (`Share.share_all`: each scoped relation diffed once with `rel_prep`, each connection's scope found once per scope relation with `conn_scope`, the diff routed with `conn_sync`, falling back to the definition on states `sorted_b` rejects, skipping a relation whose diff is empty while its scope relation is unchanged): the same messages, in the same order, as each connection's `sync_texts` of the open relations and of its `scoped` views, for all states | proved in Rocq (`Share.share_all_correct`, built on `Replica.conn_sync_correct`), extracted to OCaml |
| interning the shared relations' names and pairing `share_all`'s results with the connection numbers (`Server.share_texts`) | trusted, small; `runtime/test/share_agrees.ml` also checks the whole against the definition on 20k random ticks |
| incremental ticks (`itick`: state map, derived facts and indexes kept between ticks, the next state as a delta) | proved in Rocq (`theories/IncrProof.v`, `itick_spec` against `tick`), extracted to OCaml |
| integer grid range joins on the carried relation-id path | proved in Rocq (`GridPlan.grid_rexec_eq`, exact list equality; integrated through `IdMap.plan_out_i_ag`), extracted directly to OCaml without a new trusted realization; see Integer range joins above |
| incremental ticks (on by default; `OL_INCR=0` or `OL_PLOCAL` turns them off): what they carry from one tick to the next. The server's current state is an `IncrState.ist` (the state, with the plan, the fuel and the `pstate` standing for the state), built only by `ist_new`, `ist_with` and `ist_tick`; every value they build satisfies the invariant (`ist_built_ok`) and from one, `ist_tick` is `tick` on its state (`ist_tick_spec`, `ist_tick_built`) | proved in Rocq (`theories/IncrState.v`), extracted to OCaml; trusted, small: that `Server` builds its `cur` field only with those three functions (it never writes an `ist` record itself), and that `Server.incr_tick` starts a new `ist` when `st.program` or the fuel is not physically the one in `cur` (so the tick is the current program's). `runtime/test/incr_agrees.ml` runs the serial server path with and without it, with rollbacks, restored states and reloads |
| with `OL_GEN_KIND=w` only (opt-in): the WebAssembly module and mixed primitives (`WasmLib.mixed_lib`), wasmtime 48.0.12, and the host glue (`runtime/wasmrt/girwasm.ml`: a step or dump runs only on the tables of the last load and never after a trap; the reclaim loads the same facts again) | experimental mixed backend: component proofs exist, but unproved primitive fallbacks and host glue remain trusted and tested; `runtime/test/wasm_carried.ml` compares the module's tables with the evaluator fact by fact after every tick, `gen_server.ml` runs servers through it with rollbacks and traps, and `OL_GEN=check` checks every tick of a run |
| with `OL_GEN_KIND=w OL_WASM_LIB=proved` only (opt-in): the WebAssembly module of the proved profile (`GirWasmEntry.wasm_compile`: `genh_checked`, `compile_carried` at `WasmLib.proved_lib_st`, no fusion or other rewrite) | proved in Rocq (`theories/GirWasmEndToEnd.v`, closed under the global context; `extraction/WasmBackendAssumptions.v` prints the statements in every build): for every program `wasm_compile` accepts, a `load` that returns normally leaves an instance holding the state (`wasm_load_sound`, from instantiation by `wasm_fresh`), and a `step` that returns normally, after the host wrote the inputs' image at or above the carried region's top, leaves an instance holding `tick`'s next state and rows that decode to `tick`'s outputs, added and removed facts (`wasm_step_sound`, `wasm_run_sound`, `wasm_step_gst`). Not proved: anything about a call that traps or does not return; programs the profile refuses (a pure copy rule on a state relation, non-flat output or state columns, built-ins without a proved instance) run on the evaluator. Trusted: the binary encoder (`WasmSubEncode.encode`), wasmtime 48.0.12 agreeing with `WasmSub`'s semantics (`runtime/test/wasmsub_agrees.ml`), the codec's fast realizations (`wasm_codec_agrees.ml`), the `ir_step`/`ir_load`/`ir_dump` hooks that put the module in place of the GIR semantics, and the host glue (`runtime/wasmrt/girwasm.ml`: the image written at or above global 1 and the arena top set past it, a step only on the tables of the last load and never after a trap, the reclaim that dumps and loads the same facts again; the `ctop` export it adds to the module changes no invocation, `GirWasmExport.invoke_add_export`) |
| the desktop host (`runtime/desktop`): `ol_desktop.ml` and its natives (terminals, commands, the event queue, the command line, windows, dialogs, notifications, the clipboard) | trusted; each native's contract is below, and `ol-desktop --selftest` checks the terminals, commands, event queue, tickets, environment and command line round trip |

Integers are exact arbitrary-precision integers (Zarith), never machine ints, so arithmetic
means exactly what was proved. Everything else on the evaluation path (indexes, sorting,
semi-naive rounds, decimal printing, grouping) is proved equal to a plain reference
definition: see `bench/README.md` for the list.

### The desktop host (`runtime/desktop`)

A desktop app's ticks run on the proved core, but what it asks of the OS goes through a
native shim that is trusted, not proved: `ol_desktop.ml` and the C/C++ natives it calls
(`pty_stubs.c`: terminals, commands, the event queue; `cli_stubs.c`: the command line;
`host_stubs.cpp`: windows, web views, dialogs, notifications, the clipboard). Each native
has the contract below. `ol-desktop --selftest` (and `runtime/desktop/shim_check.ml` in
`dune test`) checks the ones marked *tested* round trip with edge values, opening no window;
the macOS workflow runs it after its build.

Rules for all of them:

- **OCaml only runs on the main thread.** Natives are called there. Threads of the shim
  (a reader per terminal, plus a waiter on Windows; a reader and an input feeder per
  command; the command line's acceptor; a folder dialog's thread off Windows) never call
  OCaml: they push events (kind, handle, code, bytes) on one queue and wake the main thread.
  `pty_poll` takes them all, oldest first, in the order pushed (so in order for each handle);
  consecutive output of one terminal comes as one event. An event is lost only if `malloc`
  fails.
- **Integers.** OCaml `int` arguments are read as `intnat` and range-checked before any
  narrowing: a handle or connection number out of range does nothing (it is never taken
  modulo 2^32 for another). Event codes are C `int`s. An app's ids and keys are exact
  integers: the host keeps ids of terminals, commands, files and connections as OCaml ints
  and leaves out a fact whose id is beyond ±2^62, and window and browser ids only within
  ±5·10^17 (`browser_base + id` names a browser). Pages carry terminal ids as JavaScript
  numbers, so a terminal addressed from a page needs an id below 2^53. Keys that come back
  from a native (a dialog's, a notification's) go through the ticket table
  (`Shim.ticket`/`redeem`): the native carries a ticket (1, 2, ...), the host the key, so
  any key comes back unchanged (*tested*: 2^31, 2^53+1, -2^63, 2^100).
- **Strings to the OS** (commands, folders, variables, titles, URLs) are C strings. A
  command, its folder or one of its variables with a NUL byte is refused (`Failure`);
  elsewhere a NUL cuts the string. On Windows they are converted from UTF-8 to UTF-16
  (invalid bytes become U+FFFD); elsewhere they go as bytes. **Strings from the OS**
  (output, paths, the clipboard) are bytes, or on Windows UTF-16 converted to UTF-8; the host
  hands the program only valid UTF-8 (`utf8_fix`, the core's `utf8_valid`).
- **Children** get the host's environment without the variables the call sets, then those
  (names compared case-insensitively on Windows); the environment is built before `fork`,
  so a child execs without allocating. They inherit no descriptor or handle of the host's
  but their standard ones (close-on-exec pipes, terminals and sockets; on Windows a
  command's handle list), so no child holds another job's input or a command line
  connection open. Started from inside a coding-agent session (e.g., `CLAUDECODE` set),
  the host removes that session's environment variables (`Shim.agent_vars`, among them
  `NO_COLOR` and `GIT_TERMINAL_PROMPT`) from its own environment first (*tested*).
- **Exit codes**: on Windows the process's exit code as a signed 32-bit int (an NTSTATUS is
  negative: -1073741510 when its console closed); elsewhere the exit status, 128 + the
  signal that ended it, 127 when `/bin/sh` could not run the command, or -1.

| native (`ol_desktop.ml` / `Shim`) | OCaml type → C | contract | Windows / macOS / Linux |
|---|---|---|---|
| `pty_spawn cmd cwd env cols rows` | `string -> string -> string list -> int -> int -> int`; C strings, `intnat` sizes | starts `cmd` in a new terminal of `cols`×`rows` (clamped to 1..9999: Windows' console host ends at 32767 columns) in `cwd` ("" = the host's), with `env` (`NAME=value`) over the host's environment; returns a handle 1..4095, never reused (a host can start 4095 terminals); its output comes as events 0, then exactly one event 1 with its exit code. `Failure`: a NUL byte, too many terminals, no ConPTY, the OS refusing (Windows: the error number) (*tested*: UTF-8, 4 MB burst, exits 0 and 3) | ConPTY, `CreateProcessW` of the command line (no shell), no inherited handles / `forkpty`, `/bin/sh -c`, own session |
| `pty_write h bytes` | `int -> string -> unit`; length-delimited | writes all of `bytes` (any bytes) to the terminal's input; nothing on an ended or unknown handle. Blocks the main thread until the terminal takes them (a process that reads no input can hold it once the terminal's buffer is full) | `WriteFile` / `write` |
| `pty_resize h cols rows` | `int -> int -> int -> unit` | the new size, clamped to 1..9999; nothing on an ended or unknown handle (*tested*: 0, -7, 100000, 9999) | `ResizePseudoConsole` / `TIOCSWINSZ` |
| `pty_kill h` | `int -> unit` | ends the process: its exit event still comes (the host then gives the app `pty_stopped`); nothing on an unknown handle (*tested*) | closes the pseudo console, on a thread of its own (every process attached ends) / `SIGHUP` to its process group, never after its pid is reaped (a process ignoring `SIGHUP` lives on) |
| `pty_free h` | `int -> unit` | after its exit event: the host's handles to it go | |
| `pty_poll ()` | `unit -> (int * int * int * string) list` | every event since the last poll, oldest first: (kind, handle, code, bytes); kinds 0 output, 1 exit, 2 notification click, 4 command done, 5 folder picked, 6 window closed (its id as text), 7 command line request (*tested*: 8 threads × 40000 events, nothing lost or reordered) | a mutex (critical section) queue; the wake is `PostMessage` to the host's message window / `webview_dispatch` |
| `exec_spawn cmd cwd env input` | `string -> string -> string list -> string -> int` | runs `cmd` to completion, its standard input `input` (any bytes, fed on a thread; none: empty), standard output and error together; returns a job handle (numbered apart from terminals) and later one event 4 with what it printed (at most 4 MB kept, the rest read and dropped; `Shim.exec_text` cuts where a character ends and drops carriage returns) and its exit code. A command that exits without reading its input is fine (no `SIGPIPE`). `Failure`: a NUL byte, the OS refusing (Windows) (*tested*: exact bytes, 1 MB in and out, 8 MB unread, the 4 MB cut, UTF-8 folder, exits 3 and 255) | `CreateProcessW`, no window, a handle list of its standard handles / `fork`, `/bin/sh -c`, `/dev/null` as input when there is none |
| `unsetenv name` | `string -> unit` | removes the variable from the host's environment, which children inherit | both the OS's and the C runtime's copies / `unsetenv` |
| `cli_start ()` | `unit -> int` | listens on 127.0.0.1 (a port the OS picks, returned); each connection's first line (at most 1 MB, without its line end) is an event 7 numbered 0..63; one that sends no line in 10 s is dropped, a 65th waiting is closed. `Failure`: already listening, or no socket (*tested*) | Winsock / BSD sockets, an acceptor thread |
| `cli_reply conn text` | `int -> string -> unit` | sends all of `text`, then closes; nothing for a number out of 0..63 or answered already; a client that has gone does not end the host (*tested*: 8 MB to a closed client) | `send` with `MSG_NOSIGNAL` (Linux), `SO_NOSIGPIPE` (macOS) |
| `wv_create wid debug title at_mouse` | `int -> bool -> string -> bool -> unit`; `wid` an `intnat`, kept exactly | opens a window with the app's page's web view; at the mouse when the app runs already. `Failure`: no web view (Windows: no WebView2 runtime) | WebView2 / WKWebView / WebKitGTK (`vendor/webview.h`) |
| `wv_close wid`, `wv_raise wid`, `wv_set_title wid t`, `wv_navigate wid url`, `wv_window wid action` | `int -> ...`; strings as C strings | on the window with that id, nothing when there is none; `wv_close` never closes the last window; `action` is "min", "max", "close" or "drag" (while the mouse button is down) | |
| `wv_set_html wid html`, `wv_eval wid js`, `wv_bind wid name`, `wv_return wid id status result` | strings as C strings | the page, a script run in it, a function `name` of the page that calls the host (as "WID/NAME", on the main thread, from the windows' loop), and its answer | |
| `wv_run ()` | `unit -> unit` | runs the windows' loop on the main thread, the runtime released, until the last window closes; first wakes the host for events pushed before any window could be woken | the thread's message loop / `webview_run` |
| `wv_quit ()` | `unit -> unit` | ends the loop | |
| `wv_set_icon png`, `wv_set_frameless on` | `string -> unit` (bytes), `bool -> unit` | for the windows opened from then on | |
| `wv_notify title body ticket app` | `string -> string -> int -> string -> unit`; `ticket` a C `int` | an OS notification; a click is an event 2 with the ticket | a balloon of the notification area (title cut to 63 UTF-16 units, body to 255; a click names the latest one) / `osascript display notification` on macOS / `notify-send --action=default=Open --wait` on Linux (pushing event 2 on click), reaped on a thread |
| `wv_pick_folder wid ticket title` | `int -> int -> string -> unit` | the OS's folder dialog over that window (or any); an event 5 with the ticket and the folder (UTF-8; "" when cancelled), after the tick | `IFileOpenDialog` (Windows) / native `NSOpenPanel` (macOS) / native `GtkFileChooserDialog` (Linux) |
| `clipboard_text ()` | `unit -> string` | the clipboard's text ("" when none; cut at a NUL), on the main thread | `CF_UNICODETEXT` / `NSPasteboard` / `gtk_clipboard_wait_for_text` |
| `open_url url` | `string -> unit` | opens it in the system's browser; the host passes only `http`/`https` URLs without control characters | `ShellExecuteW` / `open`, `xdg-open`, reaped on a thread |
| `stamp_icon exe png` | `string -> string -> bool` | sets the PNG as the executable's icon; whether it worked (false off Windows) (*tested* on a copy) | `UpdateResourceW` |

Not tested by the self-test, since they would open windows or dialogs, notify, or read the
clipboard: the `wv_*` natives, `clipboard_text` and `open_url` (the tickets that carry a
dialog's or notification's key are tested through the event queue, as a native pushes
them).


## Satellite hosts (desktop, headless, coordinator, web/Cloudflare)

Optional non-HTTP hosts live in dedicated repositories under the `Outcome-Lang` organization:

- **Desktop host (`ol-desktop`)**: [`Outcome-Lang/desktop`](https://github.com/Outcome-Lang/desktop)
- **Headless OS-effect host (`olhost`)**: [`Outcome-Lang/headless`](https://github.com/Outcome-Lang/headless)
- **Delegation coordinator (`olcoord`)**: [`Outcome-Lang/coordinator`](https://github.com/Outcome-Lang/coordinator)
- **Browser DOM runtime & Cloudflare Workers**: [`Outcome-Lang/web`](https://github.com/Outcome-Lang/web)
