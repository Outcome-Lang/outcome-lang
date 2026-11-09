// Every item is executed by demos.test.mjs using the very same compiler as the app.
export const demos = [];
function add(id, title, category, description, source, ticks = 'tick()', extra = {}) {
  demos.push({ id, title, category, description, source: source.trim(), ticks, ...extra });
}
function expression(id, title, type, expr, expected, description, prelude = '', category = 'Expressions') {
  add(id, title, category, description, `${prelude}\ninput tick(rid: int)\noutput value(rid: int, result: ${type})\nvalue(rid, ${expr}) :- tick(rid).`, 'tick()', { expected, expression: expr, challenge: 'Change the expression or its arguments, then run it again. The result is computed by the actual OL evaluator.' });
}

const expressions = [
  ['arithmetic', 'Exact integer arithmetic', 'int', '(4611686018427387903 * 4) + 1', '18446744073709551613', 'Intermediate arithmetic is exact, including values larger than a machine integer.'],
  ['division', 'Floor division and remainder', '(int, int)', '(-7 / 3, -7 % 3)', null, 'Division rounds down: −7 / 3 is −3, and the remainder is 2. Change the divisor to explore signs.'],
  ['safe-div', 'safe_div', 'str', 'match safe_div(12, 0) with none => "zero divisor" | some(n) => show(n)', 'zero divisor', 'Return an option instead of silently accepting a zero divisor.'],
  ['safe-mod', 'safe_mod', 'str', 'match safe_mod(12, 5) with none => "zero divisor" | some(n) => show(n)', '2', 'An explicit failure case makes total arithmetic useful for input validation.'],
  ['boolean', 'Comparisons and boolean operators', 'bool', '(3 < 4 && 4 <= 4) || !(5 == 5)', true, 'Comparisons return bool; &&, || and ! combine boolean values.'],
  ['if-let', 'if and let', 'int', 'let n = 7 in if n > 5 then n * 2 else 0', 14, 'A let binds once within an expression; an if chooses between same-typed values.'],
  ['strings', 'Quoted strings and raw strings', 'str', '"line one\\n" ++ \'line two\' ++ """\\n is raw"""', 'line one\nline two\\n is raw', 'Single and double quotes share escapes. Triple quotes preserve backslashes and newlines literally.'],
  ['unit', 'Unit', 'unit', '()', null, 'Unit has one value, (). It carries no information.'],
  ['lists', 'Lists and cons', 'list<int>', '1 :: [2, 3]', null, 'Lists are ordered and homogeneous. nil<int> is the typed empty list.'],
  ['tuples', 'Tuples and projections', 'str', '(1, "two", "three").1.1', 'three', 'Long tuples nest to the right. The third value is .1.1, not .2.'],
  ['records', 'Records and record updates', 'int', 'let p = (x: 2, y: 3) in (p with (x: p.x + 5)).x', 7, 'Updates preserve unnamed fields. Record field order is part of the type.'],
  ['fold', 'A right fold', 'str', 'fold ["a", "b", "c"] from "!" with (x, acc) => x ++ acc', 'abc!', 'The last element is folded first. Prepending each element preserves list order.'],
  ['show', 'show', 'str', 'show(-42)', '-42', 'Canonical decimal rendering of an integer.'],
  ['int', 'int and canonical decoding', 'str', 'match int("007") with none => "not canonical" | some(n) => show(n)', 'not canonical', 'Only canonical integers parse: 7 parses; 007, -0, 12x and an empty string do not.'],
  ['len', 'len: bytes', 'int', 'len("café")', 5, 'len counts UTF-8 bytes. Compare with length for character limits.'],
  ['length', 'length: characters', 'int', 'length("café")', 4, 'length counts code points, not bytes or user-perceived grapheme clusters.'],
  ['starts-with', 'starts_with', 'bool', 'starts_with("outcome", "out")', true, 'Test a string prefix. An empty prefix matches.'],
  ['escape', 'escape', 'str', 'escape("<b>&</b>")', '&lt;b&gt;&amp;&lt;/b&gt;', 'HTML escaping produces a string; text produces a typed html value.'],
  ['join', 'join', 'str', 'join(["hello", " ", "world"])', 'hello world', 'Join pieces once when building large strings instead of repeatedly copying an accumulator.'],
  ['chars', 'chars', 'list<str>', 'chars("abc")', null, 'Each element is a one-byte string. This is byte iteration, not Unicode code-point iteration.'],
  ['lower', 'lower', 'str', 'lower("Hello É")', 'hello É', 'ASCII case conversion leaves non-ASCII letters unchanged.'],
  ['upper', 'upper', 'str', 'upper("Hello é")', 'HELLO é', 'ASCII case conversion leaves non-ASCII letters unchanged.'],
  ['slice', 'slice', 'str', 'slice("hello", -1, 3)', 'he', 'The requested byte window is clipped to the string. Negative starts do not count from the end.'],
  ['slice-chars', 'slice_chars', 'str', 'slice_chars("café!", 3, 1)', 'é', 'Character windows avoid cutting a valid UTF-8 code point in half.'],
  ['byte', 'byte', 'int', 'byte("abc", 3)', -1, 'Byte positions start at zero. Missing positions return −1.'],
  ['from-byte', 'from_byte', 'str', 'from_byte(65)', 'A', 'Values from 0 to 255 make a single byte; other values make an empty string.'],
  ['find', 'find', 'int', 'find("banana", "ana", 2)', 3, 'Find the first occurrence at or after a byte position. Missing matches return −1.'],
  ['split', 'split', 'list<str>', 'split("a,,b,", ",")', null, 'Empty fields and a trailing empty field are preserved. An empty separator does not split.'],
  ['repeat', 'repeat', 'str', 'repeat("ab", 3)', 'ababab', 'Repeat a string; nonpositive counts give an empty string. Bound externally supplied counts.'],
  ['rev', 'rev', 'list<int>', 'rev([1, 2, 3])', null, 'Reverse any list in linear time. fold rev(xs) visits the original list from the front.'],
  ['enumerate', 'enumerate', 'list<(int, str)>', 'enumerate(["Ada", "Grace"])', null, 'Pair each element with its zero-based position. Positions determine their elements for key proofs.'],
  ['sha256', 'sha256', 'str', 'sha256("abc")', 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad', 'SHA-256 is returned as lowercase hexadecimal. The property checker treats hashing as opaque.'],
  ['hmac', 'hmac_sha256', 'str', 'hmac_sha256("key", "message")', null, 'An HMAC depends on both the key and message. This demonstration uses public example values.'],
  ['password-hash', 'password_hash', 'str', 'password_hash("example", "demo-salt")', null, 'PBKDF2-HMAC-SHA256 uses 210000 iterations. Run explicitly: this is intentionally more expensive than a plain hash.'],
  ['html', 'Typed HTML: text and raw', 'html', '"<p>" ++ text("<hello>") ++ raw("<b>!</b>") ++ "</p>"', '<p>&lt;hello&gt;<b>!</b></p>', 'text escapes untrusted text. raw is an explicit trust boundary. The output is shown as data.'],
];
for (const args of expressions) expression(...args);

expression('functions', 'Functions and type aliases', 'int', 'right((x: 2, y: 3)).x', 3, 'Functions inline and may call earlier functions. Type aliases give structural records a readable name.', 'type point = (x: int, y: int).\nfn right(p: point) = p with (x: p.x + 1).', 'Types');
expression('options-match', 'Options and exhaustive matching', 'int', 'match some(12) with none => 0 | some(n) => n + 1', 13, 'A match must cover both option constructors.', '', 'Types');
expression('results', 'Results', 'str', 'match half(7) with ok(n) => show(n) | err(e) => e', 'odd', 'A result names success and error types. Each constructor supplies the opposite side as a type argument.', 'fn half(n: int) = if n % 2 == 0 then ok<str>(n / 2) else err<int>("odd").', 'Types');
expression('enum-payload', 'Enums with payloads', 'int', 'area(Rect(3, 4))', 12, 'Constructors can carry typed values. Exhaustive matches destructure them.', 'enum shape = Circle(r: int) | Rect(w: int, h: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => 3 * r * r | Rect(w, h) => w * h | Empty => 0.', 'Types');
add('exhaustiveness', 'A missing match case', 'Types', 'This intentionally fails. Add an Empty branch and watch the compiler accept it.', 'enum shape = Circle(r: int) | Empty.\nfn area(s: shape) = match s with Circle(r) => 3 * r * r.', '', { expectError: 'misses Empty' });
add('nominal-error', 'Different IDs cannot be mixed', 'Types', 'Two wrappers over int remain distinct types. Replace NoteId(1) with UserId(1).', 'newtype UserId = int.\nnewtype NoteId = int.\ninput tick(rid: int)\noutput owner(rid: int, user: UserId)\nowner(rid, NoteId(1)) :- tick(rid).', '', { expectError: 'UserId' });
add('named-columns', 'Named columns and omitted fields', 'Rules', 'Read selected columns by name with .., and emit all columns in any named order.', `input event(rid: int, name: str, age: int)
output result(rid: int, name: str)
result(name: n, rid: r) :- event(rid: r, name: n, ..).`, 'event("Ada", 36)', { outputIncludes: 'Ada' });
add('logic', 'Conjunction, alternatives and grouped negation', 'Rules', 'A person is eligible through either invitation source, unless a matching ban exists.', `input tick(rid: int)
state invited(name: str) { keep. key name. init ("Ada"). }
state member(name: str) { keep. key name. init ("Grace"). }
state banned(name: str) { keep. key name. init ("Grace"). }
output eligible(rid: int, name: str)
eligible(rid, n) :- tick(rid), (invited(n) || member(n)), not (banned(n)).`, 'tick()', { outputIncludes: 'Ada', outputExcludes: 'Grace' });
add('case-pattern', 'Constructor patterns in rules', 'Rules', 'A constructor in an atom filters its case and binds its payload.', `enum screen = Home | Project(id: int).
state win(id: int, shows: screen) { key id. keep. init (1, Home). init (2, Project(7)). }
input tick(rid: int)
output project(rid: int, win: int, id: int)
project(rid, w, p) :- tick(rid), win(w, Project(p)).`, 'tick()', { outputIncludes: '7' });
add('event-block', 'Event blocks', 'Rules', 'Every rule inside on gets the triggering fact as its first condition. Rules still hold together.', `input greet(rid: int, name: str)
output message(rid: int, text: str)
output size(rid: int, bytes: int)
on greet(rid, name) {
  message(rid, "Hello, " ++ name).
  size(rid, len(name)).
}`, 'greet("Ada")', { outputIncludes: 'Hello, Ada' });
add('upsert', 'Upsert and mutation feedback', 'State', 'Upsert creates or replaces. An update of a missing key does nothing; #missing exposes that case.', `input save(rid: int, id: int, title: str) { checked key id. }
input rename(rid: int, id: int, title: str) { checked key id. }
state note(id: int, title: str) { key id. keep. }
output missing(rid: int, id: int)
upsert note(i, t) :- save(_, i, t).
update note(i, t) :- rename(_, i, t), not save(_, _, _).
missing(rid, i) :- rename(rid, i, _), note#missing(i).`, 'save(1, "first")\nsave(1, "second")\nrename(9, "missing")', { stateIncludes: 'second', outputIncludes: '9' });
add('rebuild', 'Rebuild instead of keep', 'State', 'Only the current tick’s proposed facts survive. An empty tick empties this state.', `input set_value(rid: int, id: int, value: str) { checked key id. }
state snapshot(id: int, value: str) { key id. rebuild. }
upsert snapshot(i, v) :- set_value(_, i, v).`, 'set_value(1, "temporary")\n-', { finalState: { snapshot: [] } });
add('input-contracts', 'Input contracts and atomic rejection', 'Invariants', 'The middle batch contains an invalid value. The entire batch is refused before changing state.', `input num(rid: int, n: int) { checked n >= 1 && n <= 99. }
state accepted(n: int) { key n. keep. always n >= 1 && n <= 99. }
add accepted(n) :- num(_, n).`, 'num(1)\nnum(2); num(100)\nnum(3)', { refused: [2], finalState: { accepted: [[1], [3]] } });
add('input-keys', 'Input keys as proof premises', 'Invariants', 'A key on rid admits at most one distinct number per tick. The output uniqueness is then provable.', `input num(rid: int, n: int) { checked key rid. }
output doubled(rid: int, n: int) { key rid. }
doubled(rid, n * 2) :- num(rid, n).`, 'num(4)\nnum(1); num(2)', { refused: [2], outputIncludes: '8' });
add('foreign', 'Foreign references', 'Invariants', 'A tag must have its parent in the next state. The second tick is rolled back.', `input tag_it(rid: int, id: int)
state item(id: int) { key id. keep. init (1). }
state tag(item: int) { key item. keep. }
foreign tag(item) references item(id).
add tag(i) :- tag_it(_, i).`, 'tag_it(1)\ntag_it(2)', { refused: [2], finalState: { item: [[1]], tag: [[1]] } });
add('promise', 'Promises to write state', 'Invariants', 'An acknowledged write must leave the named fact in next state. Here the guard deliberately misses the second case.', `input make(rid: int, title: str) { checked key rid. }
state note(id: int, title: str) { key id. keep. }
promise make(rid) => next note(id).
add note(rid, t) :- make(rid, t), t != "".`, 'make("hello")\nmake("")', { refused: [2], stateIncludes: 'hello' });
add('modular-invariant', 'Modular invariants', 'Invariants', 'A fixed-modulus property survives updates by two. Change + 2 to + 1 to break the proof.', `input advance(rid: int) { checked key rid. }
state counter(n: int) { key (). keep. init (0). always n % 2 == 0. }
update counter(n + 2) :- advance(_), counter(n).`, 'advance()\nadvance()', { finalState: { counter: [[4]] } });
add('group-less', 'Empty aggregate groups', 'Rules', 'Group-less count and sum have a zero fact even for no solutions. A grouped count has no empty-group fact.', `input tick(rid: int)
state item(group: str, price: int) { key group, price. keep. }
view total(n: int)
view amount(n: int)
view per_group(group: str, n: int)
output result(rid: int, count: int, sum: int)
total(count()) :- item(_, _).
amount(sum(p)) :- item(_, p).
per_group(g, count()) :- item(g, _).
result(rid, n, s) :- tick(rid), total(n), amount(s).`, 'tick()', { outputIncludes: '0', outputExcludes: 'per_group' });
add('negative-cycle', 'Rejected recursion through negation', 'Rules', 'There is no stratum in which this circular absence test can be evaluated.', 'view a(x: int)\nview b(x: int)\na(1) :- not b(1).\nb(1) :- not a(1).', '', { expectError: true });
add('growing-recursion', 'Rejected value-growing recursion', 'Rules', 'Unbounded generation would not terminate. OL rejects computed values in recursive cycles.', 'view n(x: int)\nn(0).\nn(x + 1) :- n(x).', '', { expectError: true });

const stdCases = {
  lists: [
    ['size', 'int', 'size([1, 2, 3])', 3, 'Count the elements of a list of integers.'],
    ['has', 'bool', 'has([1, 2, 3], 2)', true, 'Membership in an integer list.'],
    ['append', 'list<int>', 'append([1, 2], [3, 4])', null, 'Concatenate two integer lists without reordering.'],
    ['sum', 'int', 'let xs = [2, 2, 3] in sum(xs)', 7, 'Unlike collect, a list retains duplicate elements. A direct sum in the last head column denotes aggregation; use a let expression or helper function for list summation.'],
    ['max_of', 'int', 'max_of([2, 5, 3], 0)', 5, 'The explicit starting value also participates in the maximum.'],
    ['min_of', 'int', 'min_of([2, 5, 3], 99)', 2, 'The starting value is returned for an empty list.'],
    ['seconds', 'list<int>', 'seconds([(1, 10), (2, 20)])', null, 'Keep the second components of pairs.'],
    ['nth', 'int', 'nth([10, 20, 30], 1)', 20, 'Zero-based indexing; missing positions return −1.'],
    ['index_of', 'int', 'index_of([7, 8, 7], 7)', 0, 'Return the first position, or −1 if absent.'],
  ],
  text: [
    ['is_space', 'bool', 'is_space("\\t")', true, 'The library recognizes space, tab and newline.'],
    ['squash', 'str', 'squash("  hello\\t world  ")', 'hello world', 'Collapse whitespace runs and trim the ends.'],
    ['visible', 'int', 'visible(" a b ")', 2, 'Count non-whitespace bytes using chars.'],
    ['plural', 'str', 'plural(2, "rule")', '2 rules', 'A simple English singular/plural helper.'],
    ['mix', 'int', 'mix(12, 34)', null, 'A deterministic numeric scramble; not a cryptographic random generator.'],
    ['alphabet', 'str', 'alphabet()', 'ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789', 'The uppercase letters and digits used by code_of.'],
    ['letter', 'str', 'letter(26)', '0', 'Look up a zero-based position in the code alphabet.'],
    ['code_of', 'str', 'code_of(36)', 'ABAAA', 'Encode a number into five alphabet characters.'],
    ['lines', 'list<str>', 'lines("a\\nb\\n")', null, 'A final newline ends the last line without adding an empty line.'],
  ],
  money: [
    ['cents', 'str', 'match cents("-0.50") with none => "invalid" | some(c) => show(c)', '-50', 'Parse the whole amount as exact integer cents; malformed and over-precise values fail.'],
    ['money', 'str', 'money(1234)', '12.34', 'Format integer cents with exactly two decimal places.'],
    ['percent', 'int', 'percent(1999, 825)', 165, 'Basis points: 825 means 8.25%. Rounds half away from zero.'],
    ['times', 'int', 'times(1999, 3)', 5997, 'Multiply an amount by an integer quantity.'],
    ['two', 'str', 'two(5)', '05', 'The padding helper used by money.'],
  ],
};
for (const [module, cases] of Object.entries(stdCases)) for (const [name, type, expr, expected, desc] of cases) expression(`std-${module}-${name}`, `${module}.${name}`, type, expr, expected, desc, `use "std/${module}.ol".`, 'Standard library');
add('rate-limit', 'Independent module instances', 'Standard library', 'The third accepted-window attempt is refused by the program. Expiration is applied to next state, so an extra time tick makes the freed capacity available.', `input attempt(rid: int, key: str) { checked key rid. }
use "std/ratelimit.ol" as signin with attempt = attempt, limit = 2, window = 1000.
output allowed(rid: int, key: str)
output refused(rid: int, key: str)
allowed(r, k) :- signin.allowed(r, k).
refused(r, k) :- signin.refused(r, k).`, 'time(0); attempt("Ada")\ntime(100); attempt("Ada")\ntime(200); attempt("Ada")\ntime(2000)\ntime(2001); attempt("Ada")', { outputIncludes: 'refused' });
add('ws-library', 'WebSocket facts', 'Standard library', 'Supply explicit message facts to exercise the standard views. This does not open a socket.', `use "std/ws.ol".
output heard(rid: int, conn: int, word: str)
heard(rid, c, w) :- said(rid, c, w).`, 'ws_msg(7, "hello world"); ws_arg(0, "hello"); ws_arg(1, "world")', { outputIncludes: 'hello', boundary: 'The browser supplies the listed facts. Actual WebSocket decoding and delivery require the HTTP host.' });
expression('highlight', 'Syntax highlighting written in OL', 'list<hl_line>', 'hl_lines("const answer = 42", 1)', null, 'The standard module returns lines of classified text tokens. Change the source or language number.', 'use "std/highlight.ol".', 'Standard library');
add('terminal', 'A terminal emulator written in OL', 'Standard library', 'Send terminal bytes, then inspect the screen. The second data event clears the screen and moves the cursor.', 'use "std/term.ol".', 'size(12, 3)\ndata("hello")\npeek()\ndata("\\u001b[2J\\u001b[Hworld")\npeek()', { outputIncludes: 'world', boundary: 'The emulator runs here. No process or pseudo-terminal is started.' });
add('desktop', 'Desktop host events and effects', 'Standard library', 'A folder selection event derives a window title. The facts are real OL evaluation; a native window is not opened.', `use "std/desktop.ol".
output observed(rid: int, title: str)
window_title("Folder: " ++ p) :- folder_picked(_, _, p).
observed(rid, "Folder: " ++ p) :- folder_picked(rid, _, p).`, 'folder_picked(1, "C:/projects/demo")', { outputIncludes: 'Folder:', boundary: 'Native windows, files, commands and dialogs need ol-desktop. This demo only evaluates their typed event/effect protocol.' });
add('parts', 'Reusable page parts', 'Pages', 'A typed part is expanded into ordinary page facts. Edit the label and run to redraw it.', `to server clicked(label: str).
part greeting-text(id: int, name: str) { <p #greeting[id]>Hello, {name}.</p> }
page { <main><greeting-text id={1} name={"Ada"}/><greeting-text id={2} name={"Grace"}/></main> }`, '', { live: true });
add('page-with', 'Page bindings, conditions and keyed loops', 'Pages', 'The page reads a singleton title and a keyed collection. The renderer consumes node, text and attr facts.', `to server chosen(id: int).
state title(text: str) { key (). keep. init ("Reading list"). }
state book(id: int, title: str) { key id. keep. init (1, "Relations"). init (2, "Proofs"). }
chosen(rid, id) :- click(rid, "book", id).
page {
  <main>{with title(t)}<h2>{t}</h2>{/with}
    {for book(i, t)}<button #book[i]>{t}</button>{/for}
  </main>
}`, '', { live: true });
add('typed-messages', 'Typed server messages', 'Platforms', 'A typed incoming message produces an outgoing message. The connection argument is added by the server protocol.', `from client greet(name: str).
to client hello(text: str).
hello(rid, c, "Hello, " ++ n) :- greet(rid, c, n).`, 'greet(7, "Ada")', { outputIncludes: 'Hello, Ada', boundary: 'Messages are supplied as facts; no connection or remote client is started.' });
add('partition', 'Partitioned state', 'Platforms', 'Both rooms update through the same rules. The compiler checks locality and reports the partition. The browser executes the ticks sequentially.', `input rename(rid: int, room: int, title: str) { checked key room. }
state room(id: int, title: str) { key id. keep. init (1, "one"). init (2, "two"). }
partition room by id.
update room(i, t) :- rename(_, i, t).`, 'rename(1, "Ada")\nrename(2, "Grace")', { stateIncludes: 'Grace', boundary: 'Parallel workers and commit scheduling are host features. The locality declaration and sequential OL semantics run here.' });
add('sharing', 'Scoped sharing declarations', 'Platforms', 'The compiler validates the relationship between shared facts and viewer scope.', `input tick(rid: int)
state viewer(conn: int, room: int) { key conn. keep. init (7, 1). }
state note(room: int, text: str) { key room. keep. init (1, "visible"). init (2, "private"). }
share note to viewer by room.
output visible(rid: int, text: str)
visible(rid, t) :- tick(rid), viewer(7, r), note(r, t).`, 'tick()', { outputIncludes: 'visible', outputExcludes: 'private', boundary: 'The visible output demonstrates the scope join. Actual replica diffs and transport require the server/client host.' });
add('network', 'Outbound contracts and data flow', 'Platforms', 'The compiler checks which input fields may influence the request. Change q to read another field to explore the flow proof.', `input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
to net ask(q: str)
  post "https://example.com/ask"
  q from form.value[key = "q"], "Q: "
  when request[path = "/ask"], form[key = "q"], form.value[key = "q"]
  reply json(answer: str).
ask(rid, "Q: " ++ q) :- request(rid, _, "/ask"), form(rid, "q", q), q != "".`, 'POST /ask q=hello', { outputIncludes: 'Q: hello', boundary: 'This evaluates the request facts and checks the contract. It sends no HTTP request and reads no secret.' });
add('ports', 'External port protocols', 'Platforms', 'A request and its later reply are separate ticks. Here the reply is entered explicitly.', `extern words = "python3 wordcount.py".
output count(rid: int, id: int, text: str) to words
input counted(rid: int, id: int, n: int) from words
input ask(rid: int, text: str)
output answer(rid: int, n: int)
count(rid, rid, s) :- ask(rid, s).
answer(rid, n) :- counted(rid, _, n).`, 'ask("one two")\ncounted(101, 2)', { outputIncludes: '2', boundary: 'The host would run an external port process. In this demo you supply the reply facts yourself.' });

add('mutation-precedence', 'When update and delete meet', 'State', 'This tick proposes both operations. The declared preference makes deletion win. Change it to prefer update to keep the changed fact.', `input edit(rid: int) { checked key (). }
state item(id: int, text: str) { key id. keep. prefer delete. init (1, "before"). }
update item(1, "after") :- edit(_).
delete item(1, _) :- edit(_).`, 'edit()', { finalState: { item: [] } });
add('next-state', 'Current state and next state', 'State', 'Ordinary rules read the old state; every next rule contributes to the replacement state. A second tick observes the previous write.', `input tick(rid: int)
state value(n: int)
init value(0).
next value(n + 1) :- value(n).
output observed(rid: int, n: int)
observed(rid, n) :- tick(rid), value(n).`, 'tick()\ntick()', { finalState: { value: [[2]] }, outputIncludes: '1' });
add('limit', 'Declared state limits', 'Invariants', 'The compiler records the relation quota. Read the report, then change the limit. The native or server host enforces this quota at commit.', `input make(rid: int, text: str) { checked key rid. }
state item(id: int, text: str) { key id. keep. limit 2. }
add item(rid, t) :- make(rid, t).`, '', { boundary: 'Compile-only example: the playground artifact does not enforce host state quotas. Run with the documented host to test quota refusal.' });
add('migration', 'Proved migration rules', 'Platforms', 'A stored table becomes an input to a migration tick. Adding a nonnegative priority preserves the new state invariant.', `input old_note(id: int, title: str) from stored note
key old_note(id).
always old_note(id, title) => title != "".
state note(id: int, title: str, priority: int)
key note(id).
always note(id, title, priority) => title != "" && priority >= 0.
next note(id, t, 0) :- old_note(id, t).
next note(id, t, p) :- note(id, t, p), not old_note(id, _).`, '', { boundary: 'The actual migration rules are checked here. Loading an old schema, validating its stored facts and committing the migration transaction require the host.' });
add('migration-error', 'A migration that breaks an invariant', 'Platforms', 'The new priority is negative, so the migration is rejected before any database is opened. Replace -1 with 0.', `input old_note(id: int, title: str) from stored note
state note(id: int, title: str, priority: int)
always note(id, title, priority) => priority >= 0.
next note(id, t, -1) :- old_note(id, t).`, '', { expectError: 'cannot prove' });
add('grid', 'A keyed interactive board', 'Pages', 'Each square has a stable key. Click a square to toggle its mark; the compiler proves the page keys and the bounds on stored marks.', `to server selected(square: int).
state axis(n: int) { key n. keep. init (0). init (1). init (2). }
state mark(id: int) { key id. keep. always id >= 0 && id <= 22. }
add mark(i) :- click(_, "square", i), i >= 0, i <= 22, not mark(i).
delete mark(i) :- click(_, "square", i), mark(i).
view square(i: int, label: str)
square(x * 10 + y, if filled then "●" else "·") :- axis(x), axis(y), filled = false, not mark(x * 10 + y).
square(x * 10 + y, "●") :- axis(x), axis(y), mark(x * 10 + y).
page { <main><h2>Toggle a square</h2><div style="display:grid;grid-template-columns:repeat(3,60px);gap:6px">
{for square(i, t)}<button #square[i] style="height:52px;font-size:24px">{t}</button>{/for}
</div></main> }`, '', { live: true });
add('client-protocol', 'The client side of a typed protocol', 'Platforms', 'A client has no connection column. An incoming server message is an input; a local click sends an encoded message back.', `from server greeting(text: str).
to server greet(name: str).
input click(rid: int, kind: str, key: int)
state seen(text: str) { key (). keep. init ("Waiting"). }
upsert seen(t) :- greeting(_, t).
greet(rid, "Ada") :- click(rid, "hello", _).`, 'greeting("Hello, Ada")\nclick("hello", 0)', { stateIncludes: 'Hello, Ada', boundary: 'The message codec and client rules run locally. A remote server is not started.' });
add('json-reply', 'Typed nested JSON reply contracts', 'Platforms', 'The contract declares nested paths for text and token fields. The source is checked; a separately supplied data fact lets you inspect the rule that consumes a decoded reply.', `input request(rid: int, method: str, path: str)
input form(rid: int, key: str, value: str)
to net ask(q: str)
  post "https://example.com/ask"
  q from form.value[key = "q"]
  when request[path = "/ask"], form[key = "q"]
  reply json(text: str from result.text, tokens: int from usage.total_tokens).
ask(rid, q) :- request(rid, _, "/ask"), form(rid, "q", q).
output result(rid: int, text: str, tokens: int)
result(rid, t, n) :- ask_data(rid, _, t, n).`, 'POST /ask q=hello\nask_data("hello", "world", 3)', { outputIncludes: 'world', boundary: 'The host decodes HTTP replies. The second tick supplies an already-decoded data fact; this does not test JSON transport or parsing.' });
