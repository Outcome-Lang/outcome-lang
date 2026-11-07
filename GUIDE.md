# outcome-lang: a first app

This guide runs the todo app, explains how it works, and changes it. It takes about
twenty minutes. For every construct, the platform's relations and what is trusted, see
the reference, [LANGUAGE.md](LANGUAGE.md).

## Running it

You need Docker and the `ol-dev:par` image (`docker/par/Dockerfile`). `ol.sh` builds the
runtime in that image and runs `ol`:

```
bash ol.sh check examples/todo/todo.ol
OL_DOCKER_FLAGS="-p 8787:8787" bash ol.sh run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

`check` compiles the program and proves what it says about itself. It prints what it
proved, or the first thing it could not prove, with an example. `run` does the same
and then serves the app: open http://localhost:8787, add a todo, tick it off, delete
it. The state is kept in `todo.sqlite` (`sqlite3 todo.sqlite 'select * from todo'`),
so it survives a restart.

## How it works

Open `examples/todo/todo.ol`. A program is relations, and rules about them.

**Relations** are tables of facts. Each one has a role:

```
input  request(rid: int, method: str, path: str)    // from the platform: one per HTTP request
input  form(rid: int, key: str, value: str)
output response(rid: int, status: int, ctype: str, body: html)
output redirect(rid: int, location: str)
state  todo(id: int, title: str, done: bool)        // kept from one request to the next
```

Every request is one *tick*. The platform adds the request's facts (`request`, `segment`
for each part of the path, `form` for each field). The rules then say what follows, and
the outputs are the reply. A tick is a function: the same state and request always give
the same reply and the same next state.

**Rules** say when a fact holds: the head holds whenever the body does. `:-` reads as
"if", and `,` as "and":

```
items(rid, collect((id, (done, row(id, title, done))))) :-
  request(rid, "GET", "/"), todo(id, title, done).
```

`||` reads as "or", `&&` is another way to write the comma, and `not` says facts are
absent: `pinned(id) || starred(id)`, `not (owns(p, t), banned(t))` (LANGUAGE.md,
"Combining facts").

For a `GET /` request, `items` collects every todo's row. A rule like
`response(rid, 200, ..., page(rows)) :- request(rid, "GET", "/"), items(rid, rows).` then
turns it into the page. `fn` declares functions (`row`, `page`), and `text(title)`
escapes a title for HTML. Forgetting it is a type error, because `body` is `html`.

**The next state** is made by `add`, `update` and `delete`:

```
add todo(rid, t, false) :-
  request(rid, "POST", "/add"), form(rid, "title", t), t != "", len(t) <= 200.
update todo(id, t, !d) :- todo(id, t, d), target("toggle", id).
delete todo(id, _, _) :- target("delete", id).
```

A new todo is named by the id of the request that made it (`rid`, unique forever).

**What the program says of itself** is written in a block after each relation, and
proved when it compiles:

```
input  request(rid: int, method: str, path: str) {
  answers rid by response(rid) || redirect(rid).   // every request gets exactly one reply
}

state  todo(id: int, title: str, done: bool) {
  key id.                                          // one todo per id
  always title != "" && len(title) <= 200.
  always next todo(id, title, _) || form(id, "title", title).
  keep.
  prefer delete.
  init (1, "Formalize the core calculus in Rocq", true).
  ...
}
```

`key` says there is at most one fact per key. `answers` says every request gets exactly
one reply. `always` states a property of every fact a relation can ever hold, with the
relation's columns (`id`, `title`, `done`) as its names. `always next` relates the next
state to the tick that made it: here, a todo's title is the one it had, or the one
submitted by the request it is named after. These are proved for every run, before the
server starts. A program that could break one does not start.

A todo that no rule updates or deletes is kept: `keep.` says so, and the compiler proves
its rule does it. A relation written with `add`, `update` and `delete` has to say that
(or `rebuild.`, which drops them), so forgetting it is a compile error, not todos that
vanish. `prefer delete.` says what happens when one tick both updates and deletes a
todo. Each line of a block is a declaration about the relation (`key id.` is `key
todo(id).`, `keep.` is `keep todo.`), and writing those at the top level means the same.

## Changing it

Let's add renaming: `POST /rename/<id>` with a `title` field. Add this rule after the
other update of `todo`:

```
update todo(id, t, d) :-
  request(rid, "POST", _), segment(rid, 0, "rename"), segment(rid, 1, s),
  todo(id, _, d), s == show(id), form(rid, "title", t), t != "", len(t) <= 200.
```

and run `bash ol.sh check examples/todo/todo.ol`. It fails, and says why:

```
cannot prove this property:
    always next todo(id, title, done) => todo(id, title, _) || form(id, "title", title).
  The rule at line 108 produces todo facts:
    update todo(id, t, d) :- request(rid, "POST", _), segment(rid, 0, "rename"), ...
  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):
    request(2, "POST", "")
    tick(2)
    segment(2, 0, "rename")
    segment(2, 1, "1")
    form(2, "title", "a")
    todo(1, "b", false)
    todo#updated(1)
  the rule at line 108 makes todo(1, "a", false), which breaks it
```

The program said a title never changes, and renaming changes one. The example is a
real tick that does it. Here the property is what has to change: a title is now the old
one, or one that some request submitted:

```
  always next todo(id, title, _) || form(_, "title", title).
```

Check again. Now the key fails:

```
cannot prove key todo(id): two todo facts could agree on it and still differ.
  One made by line 107: update todo(id, t, !d) :- todo(id, t, d), target("toggle", id).
  and one by line 108: update todo(id, t, d) :- ...
  ...
  Suggested fix (with it, the checker proves these two rules agree on the key; `ol check --fix` applies it):
    line 108: add `not target("toggle", id)`
```

Could one request both toggle a todo and rename it? Not really, since a path is
`/toggle/1` or `/rename/1`. But the checker reasons about the rules as written, and
`target` is a view of its own. So say it in the rule: a rename is for a todo that
nothing else targets.

```
  todo(id, _, d), s == show(id), not target(_, id), form(rid, "title", t), t != "", len(t) <= 200.
```

Now `ol check` proves everything. The new request already gets its reply: the rule
`redirect(rid, "/") :- request(rid, "POST", _)` answers every POST. That's how the
`answers` declaration stays proved. Run the server, and rename a todo with
`curl -d title=new http://localhost:8787/rename/4`.

That is the loop: write rules, state what must hold, and let the checker find the tick
that breaks it. When a property is about one fact's own columns (`always todo(...) =>
...`), the checker proves it from the rules that make the fact. When it can't, the
example tells you whether the rule or the claim is wrong.

## Where to go next

In [LANGUAGE.md](LANGUAGE.md):

- **Writing a server: start here:** routes, whose blocks hold each endpoint's rules
  (`route POST "/notes/{id: int}/pin" { ... }`), in `examples/notes/server.ol`. The todo
  app above matches paths by hand instead.
- **Rules:** `||`, `&&` and `not` over facts, and blocks: `on say(...) { ... }` for a
  message's rules, and a relation's block for what is true of it.
- **Expressions and types:** records, enums, `option`, `html`, lists, `fold`, and
  aggregates (`count()`, `sum(...)`).
- **Properties:** what the checker can prove, and its cost.
- **Outcomes and `eventually`:** keys, answers, and deadlines.
- **The HTTP platform:** headers, cookies, sessions (`examples/notes`), WebSockets,
  typed messages, client programs and pages drawn from facts (`examples/todo_live`,
  `examples/voxel`).
- **Developing:** `--show-core`, dev mode and its tools, metrics, a standby, migrations
  and modules (`std/`).
- **Extending:** ports, `to net` requests with contracts, and sandboxing.
- **Ticks in parallel:** partitions and remote workers.
- **What is trusted:** what is proved in Rocq, and what is not.

More examples are in `examples/`: `shop` (money and a cart), `guestbook` (rate limits
from `std/ratelimit.ol`), `notes` (sessions, and proofs that each user sees only their
own notes), `egress/ask.ol` (an outbound request with a contract), `arena` (partitions).
