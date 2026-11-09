// Editorial changes apply only to prose. Fenced source and compiler diagnostics
// remain verbatim, so editing the documentation cannot alter a runnable example.
const edits = [
  ['Everything else leaves only toward the app\'s own users: responses and messages to their browsers, which can only talk back to this server. The `to net` requests carry only what their contracts allow.', 'Sandboxed programs send responses and messages to their users’ browsers. Those pages can communicate with the program’s server. Outbound `to net` requests carry only the information allowed by their contracts.'],
  ['Other input relations can identify elements by naming one of its string or integer columns', 'Other input relations can identify elements by naming one of their string or integer columns'],
  ['A tick\'s id (each input\'s `rid`) is always allowed: it is the time.', 'A tick’s identifier (each input’s `rid`) is always allowed. It identifies the event; the `time` relation provides its timestamp.'],
  ['That is not an assumption. `ol check` proves it from the server\'s own properties of `cell`', '`ol check` proves the client’s property from the server’s properties of `cell`'],
  ['Most programs are HTTP servers, and this shape proves as written: every request answered, one reply each, keys and properties of the state. Start from it. (It is `examples/notes/server.ol`.)', 'The notes server in `examples/notes/server.ol` demonstrates HTTP routes, persistent state and checked properties. The compiler proves that each request receives one reply and that every state transition preserves the declared keys and properties.'],
  ['The whole state is also in memory, and must fit there. SQLite is where it is kept, not where ticks read it. A tick is a function of the whole state (that is what the proofs are about), and the server evaluates it on the facts in memory.', 'The server evaluates ticks against state held in memory. SQLite provides persistence. The entire state must fit in memory, along with the temporary facts derived during evaluation.'],
  ['Both are only notation: the core sees records built field by field.', 'The compiler expands record syntax into field-by-field construction in the core.'],
  ['Two kinds of block keep things that belong together in one place. Both are written out into the flat declarations they stand for before anything is checked, so a program means and proves the same either way, and the flat forms stay.', 'Event blocks group rules for one triggering fact. Relation blocks group declarations about one relation. The compiler expands both into top-level rules and declarations before checking them. The expanded and block forms have the same meaning.'],
  ['Nothing persists by accident: state is exactly what the `next` rules derive. Keeping, updating and deleting are all rules:', 'The next state contains exactly the facts derived by `next` rules. Retention, updates and deletion are expressed through those rules:'],
  ['This is not recursion, so there is nothing to prove about it stopping: a list is finite.', 'List iteration terminates because the input list is finite.'],
  ['when `scanned` and `tick` keyed `()`', 'when `scanned` and `tick` each have an empty key'],
  ['Pure and total: every expression terminates.', 'Expressions compute values without changing state. Every well-typed expression terminates and returns a value.'],
  ['Rather than parsing text, a program declares its protocol:', 'Typed message declarations define a protocol between the server and its clients:'],
  ['Writing those rules by hand is tedious, so a page is usually a template, which the compiler turns into exactly such rules:', 'A page template generates the node, text and attribute rules:'],
  ['(unless the state is partitioned, below)', '(unless the state uses [partitions](#/ref-partitions))'],
  ['also ends when the server restarts, without a close (see below).', 'also ends when the server restarts. A `boot` event clears connections even when no `ws_close` event arrives.'],
  ['This guide runs the todo app, explains how it works, and changes it. It takes about twenty minutes. For every construct, the platform\'s relations and what is trusted, see the reference, [LANGUAGE.md](LANGUAGE.md).', 'The todo app stores tasks, renders a page and handles add, toggle and delete requests. This guide explains its rules and properties, then adds a rename operation. The [language reference](LANGUAGE.md) documents the syntax, platform relations and trust boundary.'],
  ['`check` compiles the program and proves what it says about itself. It prints what it proved, or the first thing it could not prove, with an example. `run` does the same and then serves the app: open http://localhost:8787, add a todo, tick it off, delete it.', '`check` compiles the program and verifies its declared properties. It reports accepted proofs and explains failures. `run` performs the same checks, then starts the server. Open http://localhost:8787 to add, complete and delete tasks.'],
  ['Open `examples/todo/todo.ol`. A program is relations, and rules about them.', 'The source file `examples/todo/todo.ol` declares relations and rules. Relations hold facts; rules determine which facts follow from inputs and stored state.'],
  ['**What the program says of itself** is written in a block after each relation, and proved when it compiles:', '**Properties and contracts** describe the required behavior. A block after a relation declaration groups its keys, properties and state policy:'],
  ['`key` says there is at most one fact per key. `answers` says every request gets exactly one reply. `always` states a property of every fact a relation can ever hold, with the relation\'s columns (`id`, `title`, `done`) as its names.', '`key` requires facts with the same key to be identical. `answers` requires a matching reply for each request; reply keys establish uniqueness. `always` states a property of every fact in the relation, using its column names (`id`, `title`, `done`).'],
  ['A todo that no rule updates or deletes is kept: `keep.` says so, and the compiler proves its rule does it. A relation written with `add`, `update` and `delete` has to say that (or `rebuild.`, which drops them), so forgetting it is a compile error, not todos that vanish.', '`keep.` retains facts that no rule updates or deletes. A relation using `add`, `update` and `delete` must declare either `keep.` or `rebuild.`. With `rebuild.`, only facts written during the tick survive. Omitting the policy is a compile error.'],
  ["Let's add renaming: `POST /rename/<id>` with a `title` field. Add this rule after the other update of `todo`:", 'A rename operation accepts `POST /rename/<id>` with a `title` field. Add a rule that finds the named todo and replaces its title:'],
  ['and run `bash ol.sh check examples/todo/todo.ol`. It fails, and says why:', 'Run `bash ol.sh check examples/todo/todo.ol`. The title-retention property fails:'],
  ['The program said a title never changes, and renaming changes one. The example is a real tick that does it. Here the property is what has to change: a title is now the old one, or one that some request submitted:', 'The existing property permits a title supplied by the request that created the todo. Renaming uses a different request id, so the demonstrated update violates that property. Permit a title from any current request instead:'],
  ['Check again. Now the key fails:', 'The next check reports a possible key conflict between the toggle and rename rules:'],
  ['Could one request both toggle a todo and rename it? Not really, since a path is `/toggle/1` or `/rename/1`. But the checker reasons about the rules as written, and `target` is a view of its own. So say it in the rule: a rename is for a todo that nothing else targets.', 'The paths `/toggle/1` and `/rename/1` are distinct, but the checker does not establish their exclusivity through the `target` view in this example. Add `not target(_, id)` to the rename rule so it explicitly excludes todos targeted by another operation.'],
  ['Now `ol check` proves everything. The new request already gets its reply: the rule `redirect(rid, "/") :- request(rid, "POST", _)` answers every POST. That\'s how the `answers` declaration stays proved.', 'With the guard in place, `ol check` proves the key and properties. The rule `redirect(rid, "/") :- request(rid, "POST", _)` provides a reply to every POST request, including renames, so the `answers` declaration also holds.'],
  ['That is the loop: write rules, state what must hold, and let the checker find the tick that breaks it. When a property is about one fact\'s own columns (`always todo(...) => ...`), the checker proves it from the rules that make the fact. When it can\'t, the example tells you whether the rule or the claim is wrong.', 'For a property about a fact’s columns (`always todo(...) => ...`), the checker examines every rule that can produce the fact. A failed proof identifies a condition the rules do not establish. Inspect the reported case to decide whether the rule needs a guard or the declared property needs to change.'],
  ['The todo app above matches paths by hand instead.', 'The todo app matches path segments directly.'],
  ['What makes it prove:', 'The server relies on these declarations and rule patterns:'],
  ['**One `route` block per endpoint** ("Blocks" below).', '**One `route` block per endpoint.**'],
  ['(see "Combining facts" below)', '(conjunction and alternatives are described in [Combining facts](#/ref-combining-facts))'],
  ['the others (`t` above) range over anything', 'unbound variables range over matching facts'],
  ['when the compiled program has the copy rule above:', 'when the compiled program has the generated retention rule:'],
  ['So `sum(price)` above adds one price per `line` fact.', '`sum(price)` adds one price per distinct `line` fact.'],
  ['(`open` above)', '(such as `open(count())`)'],
  ['That is what makes a key like this one provable, with', 'A key based on an enumerated position can therefore be proved when'],
  ['handy for embedding a page or script', 'useful for embedded pages and scripts'],
  ['(see the platform section below)', '(see the [HTTP platform reference](#/ref-http))'],
  ['the facts the tick actually computes from the state and the event\'s inputs, not just some set that contains the outputs.', 'the facts computed from the state and event inputs.'],
  ['Two kinds of program that used to make the case split explode no longer do:', 'The checker reduces proof work in several ways:'],
  ['the same way bounds of a value are taken in', 'using the same bound analysis as individual values'],
  ['ones the bounds above cannot settle', 'ones that interval bounds cannot settle'],
  ['drops every time limit: the one above, and the CPU limit of the search for `eventually` certificates', 'disables the per-proof wall-clock limit and the CPU limit for `eventually` certificate search'],
  ['the same `always` facts as above', 'the established `always` properties'],
  ["of the state\'s quota (below)", 'of the sandbox state quota'],
  ['keeps the key from above, as under an `{if}`', 'keeps the enclosing element key, as an `{if}` block does'],
  ["widget\'s custom elements, as before", "widget\'s custom elements"],
  ['is refused, as before, and', 'is refused, and'],
  ['A desktop app migrates its saved state the same way:', 'Desktop state migration also uses a single checked tick:'],
  ['the misuses above are compile errors.', 'invalid parameters, private-name access and unsupported instance declarations produce compile errors.'],
  ['The contract is proved the same way; what the object does with the request is the object\'s.', 'The flow checker verifies the request contract. The destination object controls how it handles the request.'],
  ['Any other input relation can be split the same way, by naming', 'Other input relations can identify elements by naming'],
  ['for runs in which every tick commits (see "ticks that fail" below: only `--sandbox` makes that the whole story):', 'for runs in which every tick commits. Rollback can reveal additional information unless `--sandbox` prevents data-dependent tick failure. The proved guarantee is:'],
  ['(`--state-facts`, below)', '(`--state-facts`)'],
  ['`--sandbox` (below) makes sure', '`--sandbox` ensures'],
  ["Every rule's cost has a polynomial bound (below, `ol check --bounds`)", "Every rule's cost has a polynomial bound, reported by `ol check --bounds`"],
  ["Its ticks have a bound on their cost, checked when the server starts (below)", 'Its ticks have a cost bound checked at server startup'],
  ['`limit R N.` (above)', '`limit R N.`'],
  ['the tick bounds above build on them', 'the startup tick-cost calculation uses these per-solution bounds'],
  ['reaches the program through the access port (below)', 'reaches the program through the [access port](#/ref-access)'],
  ['see Integer range joins above', 'see the integer range-join entry in this trust table'],
  ["each native's contract is below", 'native contracts are listed in the [desktop host reference](#/ref-desktop)'],
  ['Each native has the contract below.', 'The native API table specifies each operation’s contract.'],
  ['a head may end with `collect(e)` (see "Aggregation" below).', 'a head may end with `collect(e)` to group solutions into a sorted, duplicate-free list.'],
  ['Every theorem below is axiom-free', 'Every theorem in the formalization table is axiom-free'],
  ['All theorems above cover them.', 'The formalization’s soundness, semantics and termination theorems include aggregation.'],
  ['the todo app above matches paths by hand instead.', 'the todo app matches path segments directly.'],
  ['That is the "shared components" story: a proxy is a server whose outputs include requests to upstreams.', 'A proxy adds upstream requests to the server’s output relations.'],
  ['Beyond rules (which already *are* outcomes), programs can state properties:', 'Programs can declare properties in addition to derivation rules:'],
  ['That kind of mistake is exactly what this design should catch statically.', 'The coverage check detects the missing response before execution.'],
  ['These are the platform contract, and they are exactly what the proof needed:', 'The server proof requires these platform and state contracts:'],
  ['The second one matters. Without it, a GET to a path with two bodies gets two 200 responses. The proof surfaced that assumption; the run-level theorem shows the server itself preserves it.', 'Uniqueness of page bodies is necessary: two bodies for one path would produce two 200 responses. The run-level theorem proves that the server preserves this state constraint.'],
  ['**A program states facts that must hold, not steps.**', '**Rules state when facts hold.**'],
  ['What the checker cannot prove yet is that two cases are different values:', 'The checker cannot currently establish uniqueness solely from different payload constructors:'],
  ['There are no assumptions. The platform\'s input facts are computed inside the verified core from the raw event', 'The platform derives its standard input facts inside the verified core from raw events'],
  ['A program cannot state properties of an input relation itself.', 'Use explicit input contracts to validate arbitrary input relations. Plain `always` is reserved for derived or stored facts and supported platform contracts.'],
  ['A property that cannot be proved is a compile error, like a type error. Nothing is checked or rolled back at run time.', 'An unproved property is a compile error. A proved property needs no runtime monitor.'],
  ['It is only notation:', 'During expansion,'],
  ['It is only notation: each use', 'Each use'],
];

function replacePhrase(text, from, to) {
  const pattern = from.split(/\s+/).map(w => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('\\s+');
  return text.replace(new RegExp(pattern, 'g'), to);
}
export function copyedit(markdown) {
  return markdown.split(/(^[ \t]*```[^\n]*\n[\s\S]*?^[ \t]*```[^\n]*(?:\n|$))/gm).map((part, i) => {
    if (i % 2) return part;
    for (const [from, to] of edits) part = replacePhrase(part, from, to);
    return part
      // Markdown block parsing otherwise mistakes a wrapped >= inside inline code for a quote.
      .replace(/`([^`]+)`/g, (_, code) => '`' + code.replace(/\s*\n\s*/g, ' ') + '`')
      .replace(/^So ([a-z])/gm, (_, letter) => letter.toUpperCase())
      .replace(/\bIt is worth noting that\s+/gi, '')
      .replace(/\b(?:simply|obviously|of course)\s+/gi, '');
  }).join('');
}

export const introductions = {
  'ref-relations': 'Relations are typed sets of facts. Their role determines whether the host supplies them, rules derive them, or state carries them between ticks.\n\n',
  'ref-rules': 'Rules derive facts from matching facts and conditions. Ordinary rules produce current-tick facts; next rules produce the replacement state.\n\n',
  'ref-outcomes': 'Keys constrain uniqueness. Answers require a response to each source fact. Declare both when the program needs complete, unambiguous responses.\n\n',
  'ref-partitions': 'A partition groups state facts by a declared column. The compiler checks which rules can evaluate within one partition so the host can schedule independent work.\n\n',
  'ref-what-is-trusted': 'The formal proofs cover specific core functions and checkers. Parsing, host I/O and browser integration also rely on code outside those proofs. The table identifies each component’s status and supporting tests.\n\n',
  'ref-developing': 'The development tools check proofs, inspect compiled rules, trace ticks and manage stored state. Choose a topic to see its commands and behavior.\n\n',
  'ref-extending': 'Ports and network contracts connect OL rules to external services. Widgets and generated clients connect them to other user interfaces. Each integration has a declared input and output boundary.\n\n',
};
