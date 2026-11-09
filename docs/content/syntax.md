# Syntax handbook

OL describes facts, how facts follow from other facts, and what must hold about them. A program is a sequence of declarations and rules. There are no imperative loops or mutable expression variables. The reference pages explain the semantics; this handbook is a compact map of the surface syntax.

## Names, comments and punctuation

Identifiers start with an ASCII letter or `_`, followed by letters, digits or underscores. Variables normally start with a lowercase letter. Enum constructors start with a capital letter. `_` is a fresh anonymous match, not a variable shared between occurrences. `//` starts a comment through the end of the line. Whitespace separates tokens; indentation does not delimit a block.

Rules, functions, types and outcomes end with `.`. A relation declaration may omit its final period. Braces group declarations in relation and event blocks, and delimit page templates. Field access must touch its expression: `record.title`, not `record .title`. An instantiated module uses qualified names such as `signin.allowed`. Generated views such as `todo#missing` and `tab#next` expose mutation and ownership decisions.

## Declarations at a glance

| Form | Purpose | Reference |
| --- | --- | --- |
| `input event(rid: int, value: str)` | Facts supplied to this tick | [Relations](#/ref-relations) |
| `state item(id: int, title: str)` | Facts carried between ticks | [Relations](#/ref-relations) |
| `view selected(id: int)` | Intermediate derived facts | [Rules](#/ref-rules) |
| `output reply(rid: int, text: str)` | Facts read by the host | [Relations](#/ref-relations) |
| `init item(1, "hello").` | Initial state, checked against its contracts | [State](#/ref-blocks) |
| `fn twice(x: int) = x * 2.` | Pure, nonrecursive function | [Expressions](#/ref-expressions) |
| `type point = (x: int, y: int).` | Structural type alias | [Types](#/ref-relations) |
| `enum status = Open \| Closed.` | Closed set of constructors | [Types](#/ref-relations) |
| `newtype UserId = int.` | Distinct nominal type | [Types](#/ref-relations) |
| `refine Title = str where len(value) > 0.` | Type whose constructor must prove its condition | [Types](#/ref-relations) |
| `use "std/text.ol".` | Import module contents | [Modules](#/ref-modules) |

## Values and expression syntax

Primitive types are `int`, `str`, `bool`, and `unit`. Compound types include `list<T>`, `option<T>`, `result<T, E>`, tuples and ordered records. HTML has its own type. Integers are exact during evaluation; an individual positive integer literal is limited to 4611686018427387903 by the lexer. Larger values can be computed.

| Value | Example | Detail |
| --- | --- | --- |
| Strings | `"hello"`, `'hello'`, `"""raw text"""` | Single and double quotes use the same escapes; triple quotes are raw |
| Escapes | `\n \t \r \e \" \' \\` | Newline, tab, carriage return, escape, quotes and backslash |
| Boolean and unit | `true`, `false`, `()` | Boolean operators require booleans |
| Lists | `[1, 2]`, `1 :: xs`, `nil<int>` | Homogeneous element type |
| Tuples | `(1, "x")`, `pair.0`, `pair.1` | `(a, b, c)` nests as `(a, (b, c))` |
| Records | `(x: 1, y: 2)`, `p.x`, `p with (x: 3)` | Field order is part of the type |
| Options | `some(1)`, `none<int>` | Optional result without exceptions |
| Results | `ok<str>(1)`, `err<int>("bad")` | The type argument names the other side |
| Nominal values | `UserId(1)`, `id.value` | Explicit construction and unwrapping |
| Branching | `if n > 0 then n else 0` | Both branches have the same type |
| Binding | `let x = expression in body` | Local expression binding |
| Fold | `fold xs from 0 with (x, acc) => x + acc` | Right fold over a finite list |
| Match | `match x with none => 0 \| some(n) => n` | All constructors must be covered |

In a larger expression, parenthesize `if`, `let`, `match` and `fold` to make boundaries explicit. Function application uses positional arguments. Functions are expanded by the compiler and cannot recurse.

## Operators and rule bodies

Arithmetic uses `+ - * / %`; string concatenation uses `++`; list construction uses `::`. Comparisons are `== != < <= > >=`. Boolean expressions use `&& || !`. Use parentheses when mixing operators. Division rounds down, including negative numbers. Division by zero is total (`x / 0 = 0`, `x % 0 = x`), but an unproved nonzero divisor produces a warning. Use `safe_div` or `safe_mod` when zero is an expected input.

Read `head(args) :- body.` as “the head holds if the body holds.” An atom binds fresh variables, compares already bound ones, and uses constants as filters. `x = expression` binds a value; `x == expression` tests equality. `some(n) = int(text)` binds only if decoding succeeds. `x in xs` produces a solution for each list element.

In rule bodies, `&&` binds tighter than `||`; the comma binds loosest. Thus `a(x), b(x) || c(x)` means `a(x), (b(x) || c(x))`. Every alternative must bind the variables used later. `not relation(...)` means absence of a fact. `not (a(x), b(x))` means no matching combination. `!` negates a boolean expression, not a relation.

## State and invariant forms

| Form | Effect |
| --- | --- |
| `next item(...) :- ... .` | A fact in the replacement state of the next tick |
| `keep item.` / `rebuild item.` | Explicit retention / reconstruction policy |
| `add` / `update` / `upsert` / `delete` | Keyed mutations, expanded to ordinary rules |
| `prefer delete item.` | Declared resolution when an update and deletion meet |
| `key item(id).` | At most one distinct fact per key, proved |
| `always item(id, t) => len(t) > 0.` | An invariant proved for every reachable fact |
| `always next item(id, t) => permitted(id).` | Next state related to the tick producing it |
| `answers ask(rid) by reply(rid).` | Every source fact receives an answer in that tick |
| `checked key item(id).` | An outcome monitored at runtime if it cannot be proved |
| `checked event(n) => n >= 0.` | Input validation before rules run |
| `foreign tag(item) references item(id).` | A monitored reference in the next state |
| `promise make(rid) => next item(id).` | A monitored obligation to write next state |
| `own buffer(id) by tab(id).` | Proved owner lifetime and automatic retention filtering |
| `limit item 1000.` | Runtime state cardinality limit |

`always`, input contracts, `checked` outcomes and liveness are different guarantees. A successful compile report tells you exactly which obligations were proved and which rely on runtime validation. See [Invariants and guarantees](#/invariants) before interpreting a green result as a claim about external services.

## Platform and composition forms

`route`, `bad:` and `otherwise` organize HTTP decoding and complete replies. `to server`, `from server`, `to client`, `from client` and `shared` describe client/server messages and shared state. `page` and `part` build DOM facts; templates support `{for ...}`, `{if ...}`, `{with ...}`, expressions and keyed nodes. `extern name = "command".` with `output ... to name` and `input ... from name` exchanges typed records with an external process. `to net` declares outbound requests, source restrictions, headers, secrets and typed JSON replies. `partition ... by ...` describes state locality. These forms have complete reference pages and editable examples in the [demo catalogue](#/demos).
