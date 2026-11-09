// Each tour page is self-contained. Examples are attached by build-app.mjs.
export const rulesRestSyntax = `
## Omitting columns with \`..\`

End a relation match with \`..\` to ignore any columns you have not supplied. Each omitted column can hold any value and does not bind a variable.

For a relation declared as \`state todo(id: int, title: str, done: bool)\`:

| Match | Meaning |
| --- | --- |
| \`todo(id, ..)\` | Bind the first column to \`id\`; ignore title and done. |
| \`todo(done: false, ..)\` | Match unfinished tasks; ignore id and title. |
| \`todo(id, done: false, ..)\` | Bind the first column to \`id\`, require done to be false, and ignore title. |
| \`todo(..)\` | Match any todo fact without binding its columns. |

Positional arguments come first, followed by named columns in any order, with \`..\` last. Without \`..\`, a match must supply every column. A single \`_\` ignores one column; \`..\` covers all omitted columns.

A rule head creates a fact and must supply every column, so it cannot use \`..\`. A \`delete\` head can use \`..\` because it identifies facts by their key.

The [named columns reference](#/ref-named-columns) covers column names, validation and other places that accept relation matches.
`;

export const tourCopy = {
  'first-rule': `A relation is a set of facts with named, typed columns. An input relation receives facts from the host. An output relation holds facts the host reads after evaluation.

A rule derives a fact when its body matches. Read \":-\" as “if” and a comma as “and”. In the greeting program, each greet fact produces a said fact containing the supplied name.

Each input line in the demo is a tick. A tick evaluates the rules against the current state and that line’s inputs. Separate facts with a semicolon to supply several inputs in one tick. The runner assigns the first input column, rid, automatically.

Change the greeting text or add a name to the input ticks, then run the program.`,
  claim: `An always declaration states a property that every fact of a relation must satisfy. The compiler proves the property from the rules that produce those facts. A property it cannot prove rejects the program.

The order program accepts quantities from 1 to 10. Its accepted rule tests both bounds. The property on accepted states the same bounds as a guarantee for every output fact.

A property constrains the facts that exist. It does not require the program to produce a fact. An order of zero items produces no accepted fact and does not violate this property. An answers declaration is needed to require a response to every order.`,
  refuted: `A rule must establish every part of the property on its output. Testing only qty <= 10 does not establish qty >= 1: negative and zero quantities still match.

The compiler rejects the order program because its accepted rule omits the lower bound. It reports a concrete case when it can find one and confirm the rule’s result by evaluation.

Add qty >= 1 to the rule body and run it. Keep the upper-bound test: both conditions are needed for the declared property.`,
  answer: `An answers declaration requires an output for every source fact in the same tick. The named columns connect the source to its answer. Multiple target relations separated by || allow alternative answers.

The incomplete order handler accepts quantities from 1 to 10 and refuses quantities greater than 10. It leaves zero and negative quantities unanswered, so its answers declaration fails.

The complete handler also refuses quantities less than 1. Every integer is then covered by one of the rule conditions. The examples let you compare the rejected handler with the complete one.`,
  state: `A state relation contains facts carried between ticks. init supplies its initial facts. next rules derive its replacement state: a fact persists only when a rule derives it again.

Rules within a tick read the current state. A value derived for next state becomes visible to ordinary rules in the following tick.

Run the counter’s input sequence and inspect the state after each tick. A line containing - supplies no input facts. Whether the counter survives that tick depends on its retention rules.`,
  'next-steps': `Use the command-line host to run a server with persistent state.

\`\`\`sh
bash ol.sh check examples/todo/todo.ol
OL_DOCKER_FLAGS="-p 8787:8787" bash ol.sh run examples/todo/todo.ol --port 8787 --db todo.sqlite
\`\`\`

check reports the accepted proofs and any runtime checks. run starts the HTTP server. The --db option stores state in SQLite.

The [first-app guide](#/guide) explains the todo application. The [running and persistence reference](#/ref-running) describes transactions, backups and database compatibility.`,
  relations: `Relations have four roles. Their declarations give each column a name and type.

| Role | Source of facts | Lifetime |
| --- | --- | --- |
| input | Host events | Current tick |
| state | Initial facts or next rules | Between ticks |
| view | Ordinary rules | Current tick |
| output | Ordinary rules | Current tick; consumed by the host |

Relations contain sets of facts. Deriving the same fact twice does not create two copies. A key is a stronger requirement: facts that agree on the key columns must agree on every column.

State is replaced after each tick. Use next rules or an explicit keep/rebuild policy to define retention.`,
  rules: `A rule body matches facts from left to right. A fresh variable binds to a matched value; a bound variable must equal the corresponding column. Constants filter values. Each _ matches independently.

Use x = expression to bind a computed value. Use a comparison such as x > 0 to filter solutions. A head can use only variables bound by its body.

Comma and && combine conditions. || provides alternatives, each of which must bind the variables needed later. not tests the absence of a fact or matching group. ! negates a boolean expression.

In a body, && binds tighter than ||, and comma binds loosest. Use parentheses to make combinations explicit.

${rulesRestSyntax}`,
  types: `Every relation column and function parameter has a type. Primitive types include int, str, bool and unit. Lists, tuples, records, options and results combine values.

A type declaration names a structural type. A newtype creates a distinct type with explicit construction and a .value projection. Two newtypes over int remain different types, which prevents mixing identifiers such as users and notes.

A refinement adds a condition to a base type. Constructing a refined value requires the compiler to prove that condition. Receiving arbitrary input does not establish it; a rule must validate the input before construction.

An option is some(value) or none. A match must cover both cases. Enums can also carry typed values, and matches over enums must cover every constructor.`,
  expressions: `Expressions compute values without changing state. They are total: evaluation terminates and produces a value for every well-typed input.

Use if for branching, let for a local binding and fold to process a finite list. Functions are inlined and cannot recurse. A fold processes the list from the right; prepending each element preserves the original order.

Integers are exact. Division rounds down. Division by zero returns zero, but the compiler warns when it cannot prove the divisor is nonzero. safe_div and safe_mod return options for code that needs an explicit failure case.

The [expression reference](#/ref-expressions) covers the operators and builtins. The [demo catalogue](#/demos) includes an example for each builtin.`,
  'keyed-state': `A keyed state relation supports add, update, upsert and delete. add creates a fact only when its key is absent. update changes an existing key. upsert creates or replaces a fact. delete removes a key.

The relation must declare keep or rebuild. keep retains untouched facts; rebuild retains only facts written by the tick.

The compiler checks whether mutations can conflict. If an update and deletion can affect the same key in one tick, declare prefer update or prefer delete. Generated views such as todo#missing and todo#exists let the program report failed updates and duplicate additions.`,
  ownership: `An ownership declaration connects a state relation to the key of another state relation. Every owned fact must have an owner in the next state.

When an owner disappears, generated retention rules stop carrying its owned facts forward. Add and upsert rules must prove that the owner survives the tick. Reading the owner’s current fact is insufficient because another rule may delete it during that tick.

Use the owner’s #next view to establish its presence in next state. The tab-and-buffer example demonstrates this requirement.`,
  aggregates: `An aggregate groups a rule body’s solutions by the other head arguments. The aggregate occupies the last head column.

collect produces a sorted list without duplicates. count, sum, min and max operate on the body’s solutions; equal values from distinct solutions still count.

A grouped aggregate produces no fact for an empty group. Handle absence with a separate rule. A count or sum without group columns produces zero when nothing matches.

Aggregate group columns form a key. The checker can prove some properties, including nonnegative counts and sums of nonnegative values, but does not prove arbitrary relationships between aggregate results.`,
  recursion: `Rules can derive facts recursively. Reachability is a common example: a direct edge establishes a path, and a path followed by an edge establishes another path.

The compiler arranges rules into strata. Recursion that copies existing values is allowed. Recursion through negation, aggregation or a computed value is rejected because it would not have the required finite, well-defined evaluation.

Change the graph’s facts and inspect the derived paths. Duplicate paths produce one fact because relations have set semantics.`,
  in: `The body literal x in expression produces a solution for each element of a list. Tuple patterns can bind the parts of each element.

enumerate pairs each element with its zero-based position. A position uniquely identifies an element of the same list, which the key checker can use.

The lines demo imports std/text.ol, splits text into lines and derives a fact for each numbered line. A final newline ends the last line without adding an empty one.`,
  properties: `An always property constrains each fact of a relation. Its conclusion can combine boolean conditions on columns with facts that must exist in the same tick.

The checker examines each producing rule. It uses the rule’s guards, matched patterns and established properties of the relations it reads. For state, the proof starts from init facts and establishes preservation by every tick.

A required fact must follow from the rule’s body. For example, a message property requiring membership is established by a rule that reads the corresponding member fact. A state property can constrain its own columns but cannot require an unrelated fact from a past tick.`,
  'across-ticks': `always next relates each fact in the new state to the tick that produced it. Ordinary always properties constrain facts within a tick or a reachable state.

A title-retention property can require a new todo title to match either an existing title or a title supplied by the current event. Every rule producing next-state todos must establish one of those cases.

This form is useful for constraints on changes: which events may write a value, whether an owner remains present, or whether a stored value is preserved.`,
  keys: `A key requires uniqueness: two facts with the same key columns must be identical. An empty key requires at most one fact in the relation.

answers requires coverage: every source fact has a target fact with a matching value in the named column. It does not by itself prove uniqueness.

An answers declaration can supply an else fact. The compiler derives that default only when the program produces no other answer. The program’s explicit answer rules must still satisfy their keys.`,
  checked: `A checked key or checked answers declaration allows a runtime monitor when the compiler cannot prove the outcome. If the monitor rejects a tick, the tick’s state changes and outputs are discarded.

Input contracts have a different timing. A checked condition or key on an input validates the entire batch before any rule runs. An invalid fact rejects the batch, including its valid facts.

The compiler report identifies proved outcomes and runtime checks. Use --strict when unproved monitored outcomes must reject the program.`,
  eventually: `An eventually declaration requires a goal by a deadline. The trigger names a state fact, and the deadline is computed from its columns.

The checker proves persistence until a goal is met and completion on the first qualifying committed tick at or after the deadline. on clock restricts completion to clock ticks. The host must supply those ticks and successfully commit them.

External services may never reply. A timeout rule provides a fallback goal so the program can prove that a wait eventually ends. The demo supplies explicit time and clock facts to exercise successful replies and timeouts.`,
  http: `Each HTTP request becomes a tick. A route matches its method and path, decodes typed path and form values, and makes those values available to the rules in its block.

bad: handles requests that match the route’s shape but fail decoding. otherwise handles requests that match no route. Route-generated answer obligations check that these cases receive replies.

The runner accepts request lines such as POST /notes text=hello. It converts them into request, segment and form facts for the OL program. This evaluates routing rules locally; it does not start an HTTP server.`,
  pages: `A page template derives node, text and attr facts. The renderer updates the DOM to match them. The compiler proves that each node and attribute has an unambiguous key.

Loops repeat elements for matching facts. Conditions control which elements exist. A keyed button reports a click containing its kind and key. Forms report submitted and field facts.

When an event changes state, the playground evaluates a second tick to draw the new state. The counter example uses these events to update a nonnegative count. Text is rendered as text rather than parsed as HTML.`,
  modules: `use imports declarations from another file. Relative paths resolve from the importing file. A file is imported once, even when several modules refer to it.

The standard library contains ordinary OL source. The text example imports whitespace helpers and uses a guard that the checker can repeat as a property.

Parameterized modules create separate instances with their own state and qualified names. The program supplies relation and value parameters and can access the declarations named by export.`,
};
