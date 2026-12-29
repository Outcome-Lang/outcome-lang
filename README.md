<p align="center">
  <img src="docs/assets/logo.svg" alt="" width="112">
</p>

# Outcome Lang

Outcome Lang (`ol`) is a declarative language for writing programs with verifiable properties. Your program will not compile until all of the stated invariants are satisfied. OL's compiler will provide you with a counter example if it can find one.

The syntax is close to Prolog. A program is a list of rules that read input tables and fill in output tables. You can try it in the [playground](https://culberson.io/ol/), which runs the compiler in your browser.

## Usecases
### Multi tenant software platforms with strong guidelines on application creation
  An example is here (within my blog): https://chat.culberson.io/ol-customize
  In this application, users can reskin the entire application with custom scripting and graphics, but must retain certain invariants such as maintaining the chat box, not trying to clickjack the user, and maintaining statically checked performance bounds (tick step count, Wasm instruction budget, and linear-memory footprint). Try pointing your agent at it and creating something! Or try to break it!
### Have user submitted software components work together seamlessly
  Example: https://culberson.io/ol-worlds
  OL can support 'software universes' where within that universe certain invariants must always be met, and these invariants can allow components to interact with each other in interesting ways. For instance in this example, users can submit components for a marble machine where each component can manipulate the marbles freely, but must eventually release them.
### Run programs on your desktop safely with proven boundaries on all surfaces
By checking proof certificates (`olverify --sandbox --show-contract`) before running programs, you can validate what a program is capable of doing before running it: which hosts it may egress to (if any), which user inputs are proved able to reach outbound requests (`Flow.flow_check`), and its checked step/instruction budget and peak linear-memory footprint for any given tick.
### Any sort of collaboratively built software where certain invariants must be true (tracing headers sent on all network egress, agents must respect data sensitivity labels, etc.)
Imagine a sandbox where agents can infinitely build services, but they all must prove that they integrate seamlessly with your telemetry


## Example

Here's a jetpack for a game. We never want `push` to go over 500.

```ol
input use(rid: int, power: int)

output push(rid: int, force: int) {
  always force >= 0 && force <= 500.
}

push(r, power * 10) :- use(r, power).
```

Read `:-` as "if". Every `use` creates a `push` that is ten times as strong. `ol check jetpack.ol --strict` rejects it:

```text
jetpack.ol:4:3: cannot prove this property:
    always push(rid, force) => force >= 0 && force <= 500.
  The rule at line 7 produces push facts:
    push(r, power * 10) :- use(r, power).
  Nothing rules out this case (found by the compiler, and confirmed by running the rules on it):
    use(1, -1)
  the rule at line 7 makes push(1, -10), which breaks it
```

We forgot about negative numbers, and nothing stops a big one either. You can add the missing condition yourself or have `ol check jetpack.ol --fix --allow-narrowing` do it:

```ol
push(r, power * 10) :- use(r, power), 0 <= (power * 10) && (power * 10) <= 500.
```

This version compiles. A `use` that's out of range now does nothing, which is fine for a jetpack but probably wrong for a web request. For those, `answers` makes the compiler check that every request gets a reply.

`always` and `answers` are two of the things you can ask for. You can also say that a column is unique (`key`), that a rule holds between one request and the next (`always next`), that something happens before a deadline (`eventually`), or which data may be sent to which host (`to net`). They're all in the [language reference](docs/language.md).

## Running code from other people

You can compile the jetpack to WebAssembly and give it to someone else:

```sh
ol gen wasm jetpack.ol jetpack.wasm --strict
olverify jetpack.wasm --show-contract
```

The first command writes `jetpack.wasm` and a certificate, `jetpack.wasm.olcert`. The second is what the other person runs. It checks the proof against the exact bytes of the `.wasm` file and prints what was proved, and it doesn't need your source code:

```text
relations:
  input use(int, int)
  output push(int, int)
proved of every tick:
  always push(rid, force) => ((0 <= force) && (force <= 500))
```

The module doesn't import anything, so it can't read files or open connections. It fills in its output tables, and the program that loaded it decides what to do with them. A game would take `push` and move the player.

That makes it a good fit for game mods, for plugins, for tools you hand to an AI agent, and for sites where people publish apps that an AI wrote for them. In all of those you end up running code that nobody has read closely.

A program does need a host that knows its tables, so you can't load the jetpack into a web server and expect it to do something. Certificates also don't cover the whole language yet, and big programs don't fit. The todo app below is already too big for one, although you can still check it and run it with `--sandbox`.

## Web apps

`ol run` is a web server with WebSockets, TLS and storage in SQLite, so you can write a whole web app in `ol`. The todo example is one:

```sh
git clone https://github.com/Outcome-Lang/outcome-lang
cd outcome-lang
ol check examples/todo/todo.ol --strict
ol run examples/todo/todo.ol --port 8787 --db todo.sqlite
```

Then open http://127.0.0.1:8787. There are about twenty more programs in [examples](examples/README.md).

Code that runs in the browser or on Cloudflare Workers is in [Outcome-Lang/web](https://github.com/Outcome-Lang/web), and desktop apps are in [Outcome-Lang/desktop](https://github.com/Outcome-Lang/desktop). There are two smaller repositories as well: [coordinator](https://github.com/Outcome-Lang/coordinator), a service for handing out permissions to agents, and [headless](https://github.com/Outcome-Lang/headless), an experiment with programs that control the operating system.

## Install

For Linux and Windows, download the [latest release](https://github.com/Outcome-Lang/outcome-lang/releases) and put its `bin` folder on your `PATH`. On a Mac you have to build it from source for now. [docs/install.md](docs/install.md) explains both.

There's a [VS Code extension](editors/vscode/README.md), and its language server also works in Neovim, Helix and Zed.

## Before you use it for something real

This is version 0.1, and the language will still change.

There are no floating point numbers (but coming soon!), only integers. State has to fit in memory, because SQLite only saves it (also being changed soon!). When compiled to WebAssembly, integers are 62 bits wide and the program stops if one overflows. `ol check --check-overflow` makes the compiler prove that this can't happen.

Some proofs are slow, mostly in programs with a lot of branching. Finished proofs are cached, so you wait again only for the parts you changed.

An `always` on stored state can only talk about one row at a time, so you can't directly say that the rows of a table add up to less than 100. A few other things, like `checked` inputs and replies from outside services, are checked while the program runs and not proved ahead of time.

## How much of this is proved

The part that accepts or rejects a proof is written in [Rocq](https://rocq-prover.org/) and proved correct there, along with the meaning of the language, the information-flow checker (`Flow.flow_check`), and the certified compiler profile behind `ol gen wasm`. None of those proofs are left unfinished or assume extra axioms, and a script in CI checks that.

The parser, the last step that writes out the WebAssembly bytes, the web server, the SQLite code and Wasmtime are ordinary code, and a bug in them could still hurt you. `ol run --sandbox` also uses some faster WebAssembly routines that haven't been proved, unless you give it a certified file with `--cert`. [SECURITY.md](SECURITY.md) has the full list, and says how to report a problem.

## Docs

Start with the [guide](docs/guide.md), which builds a first app. After that there's the [language reference](docs/language.md), the [standard library](docs/library.md), the [command line](docs/cli.md) and [troubleshooting](docs/troubleshooting.md).

If you want to know how it works inside, read [internals](docs/internals.md), [certificates](docs/artifact-certificates.md) and the [map of the proofs](docs/proof-stack.html). To work on it, see [CONTRIBUTING.md](CONTRIBUTING.md) and [docs/development.md](docs/development.md). Plans are in the [roadmap](ROADMAP.md), and changes are in the [changelog](CHANGELOG.md).

MIT licensed. See [LICENSE](LICENSE) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
