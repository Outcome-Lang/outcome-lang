# outcome-lang: prior art survey

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../language.md).

Goal: a declarative language where you state *outcomes* (what must be true) rather
than procedures, general enough for proxies, web servers and full web apps, built on
shared components, memory safe, and designed to be verifiable (Rocq/Lean style).

Short answer: **nobody has built the whole thing**, but every piece exists somewhere,
mostly in research. The interesting design space is in combining them.

---

## 1. Declarative distributed / networked programming (the "outcomes" part)

| Project | What it is | Relevance |
|---|---|---|
| **Declarative Networking / NDlog, Overlog, P2** (Loo, Hellerstein et al., ~2005-2010) | Datalog for routing protocols and overlay networks. Chord in ~50 lines. | Proved networking logic can be pure rules. Closest ancestor of the idea. |
| **Bloom / Dedalus** (Berkeley) | Datalog + time for distributed systems; CALM theorem says which programs need coordination. | Gives a *theory* of when declarative specs can run without locks. |
| **Hydro** (Berkeley, Rust) | Successor to Bloom. High-level Rust DSL compiled to DFIR dataflow; one program describes a fleet of processes. "Correct by design, like Rust for memory safety." | Most active modern system in this space. Worth reading closely. |
| **Differential Dataflow / Materialize / DBSP (Feldera)** | Incremental computation over changing inputs. | The runtime model for "keep this outcome true as inputs change". |
| **Kubernetes reconciliation** | Desired state + controllers that converge to it. | The industrial version of "define outcomes". **Anvil** (OSDI'24 best paper) verifies controllers in Verus, including *liveness* (it eventually converges). |
| **Eve** (2014-2018, dead) | Datalog-ish language for whole apps, UI included. | A cautionary tale: great demos, struggled with performance and familiarity. |

## 2. Network / proxy specific

| Project | What it is | Relevance |
|---|---|---|
| **NetKAT** (Cornell) | Network policies as Kleene algebra with tests. Equivalence of two policies is *decidable*. | Shows a routing/proxy language can be designed so verification is automatic, not proof-assistant work. Huge hint for the proxy layer. |
| **P4** | Declarative packet processing pipelines. | Layer below HTTP but same shape: match/action tables. |
| **Envoy / Caddy / nginx configs** | De facto declarative proxy languages. | Not expressive or verifiable, but they define what users expect. |
| **Cedar** (AWS) | Authorization policy language. Lean model + proofs, Rust implementation, differential random testing to tie them together. | Best real-world template for *how* to ship a verified declarative language. |

## 3. Declarative / tierless web languages

| Project | What it is | Relevance |
|---|---|---|
| **Ur/Web** (Chlipala, MIT) | Statically typed web language; types rule out XSS, SQL injection, broken links, invalid HTML. Compiles to fast C. | Closest existing "safe-by-construction full-stack web language". Small community. |
| **Links, Eliom/Ocsigen, Hop.js** | Tierless: one program, split across client/server automatically. | Relevant to "shared components across server, proxy, client". |
| **Wasp** | Declarative DSL for full-stack apps (React/Node). | Shows the industry appetite; not verified. |
| **Ballerina, Jolie** | Network-/service-oriented languages with services and endpoints as first-class. | Syntax ideas for services and protocols. |
| **Dark(lang), Unison** | Content-addressed code, deployless. | Ideas for distribution and deployment. |
| **Roc "platforms"** | App code is pure; a platform supplies the effects (HTTP server, CLI...). | Very good fit for "common components": the platform *is* the web server/proxy. |

## 4. Verification of real systems (the "Rocq/Lean" part)

| Project | What it is | Relevance |
|---|---|---|
| **Fiat** (Coq, MIT) | Write a spec (e.g. a SQL-like query over an abstract data type), then refine it step by step, with proof, into an implementation. | Literally "declare the outcome, derive the procedure, with proof". Closest *conceptual* match. |
| **Project Everest** (F*, Low*, EverParse, HACL*, miTLS) | Verified HTTPS stack pieces; EverParse generates verified parsers from declarative format specs. Ships in Windows, Linux, Firefox. | Proves verified network code can be fast and shipped. EverParse is a direct model for "declare the wire format". |
| **Verdi, IronFleet / IronKV, Verus** | Verified distributed systems (Raft, sharded KV) in Coq, Dafny, Rust. | Methods for proving distributed protocols. |
| **Dafny** | Verification-aware language, compiles to C#, Go, JS, Java, Python. | Practical entry point; auto-active verification via SMT. |
| **Lean 4** | Proof assistant that is also a real, compiled programming language. | Plausible *host* for the language (write the compiler and semantics in Lean). Some people are already building Lean web servers ("Formally verified CRUD", LeanServer). |
| **CakeML, CompCert** | Verified compilers. | Long-term: a verified compiler for the language. |
| **Aeneas, Verus, Prusti, Kani** | Verification for Rust. | Route for a verified Rust runtime. |

### 4b. The Rocq (formerly Coq) ecosystem specifically

Rocq has the deepest *systems* verification ecosystem; much of the directly relevant
prior art lives here:

| Project | What it is | Relevance |
|---|---|---|
| **Interaction Trees (ITrees)** + **VST** (DeepSpec) | A Rocq datatype for effectful, reactive, possibly non-terminating programs. Used to verify a C HTTP/1.1 key-value server end to end. | The best existing answer to "what is the formal meaning of a server that talks to the network forever". A natural semantics for our effects layer. |
| **Vélus** | Verified compiler for Lustre (a declarative synchronous dataflow language) down to assembly via CompCert. | Proof that a *declarative dataflow* language can have a fully verified compiler. Very close in spirit. |
| **Fiat / Narcissus** | Spec-to-implementation refinement; Narcissus derives verified parsers/serializers from declarative format specs. | "Declare the outcome, derive the code" for queries and wire formats. |
| **Fiat Cryptography** | Generates verified field arithmetic; ships in BoringSSL/Chrome. | Rocq-generated code running in production. |
| **Iris / RustBelt** | Concurrent separation logic framework; proved Rust's type system memory safe. | The tool for proving our own memory-safety and concurrency claims. |
| **CompCert, CertiCoq, Bedrock2** | Verified C compiler, verified Gallina-to-C extraction, verified low-level stack. | Paths to a trusted compiled backend instead of trusting OCaml extraction. |
| **Verdi** | Framework for verified distributed systems (verified Raft). | Network-fault models and transformers. |
| **QuickChick** | Property-based testing inside Rocq. | Cheap first line before full proofs. |

**Rocq vs Lean as the host:**
- *Rocq* wins on relevant prior art (ITrees, Iris, Vélus, CompCert, Fiat) and maturity of
  systems proofs. Programs reach the real world through extraction (usually to OCaml),
  which is a trust gap unless you use CertiCoq.
- *Lean 4* wins as a programming language: it compiles natively, has good metaprogramming
  for building a DSL, and the Cedar model shows the "Lean model + Rust impl + differential
  testing" recipe working in industry. Its systems-verification libraries are thinner.
- Reasonable plan: write the core calculus and its semantics in one of them and borrow
  *ideas* (ITrees for effects, Vélus for compiling dataflow) from Rocq either way. If we
  want to *reuse* Iris/ITrees/CompCert proofs directly, pick Rocq.

## 5. Memory safety

Mostly a solved problem if you choose the right backend:
- No raw pointers in the source language at all (like Ur/Web, Elm, Hydro's high level).
- Runtime written in Rust (safe) or in Low*/Verus (proved).
- Or compile to WebAssembly and let the sandbox enforce it.

---

## Where the gap is

1. **No one unifies the layers.** NetKAT does networks, Ur/Web does web apps, Hydro does
   distributed dataflow, Cedar does auth, EverParse does wire formats. Each is
   declarative and (somewhat) verifiable in its own corner. A single language where a
   proxy, an API server and an app are all compositions of the same primitives does not
   exist.
2. **Expressiveness vs. decidability.** The more expressive the language, the less
   verification is automatic. NetKAT is decidable *because* it is limited. A good design
   is probably layered: a decidable core (routing, policies, schemas) where properties
   are checked automatically, plus an escape hatch for general code where you write proofs
   (Lean/Dafny style) or fall back to tests.
3. **"Outcome" semantics needs a runtime model.** The candidates are:
   - *Relational / Datalog* (Bloom, Hydro): state = relations, rules derive outputs.
   - *Reconciliation* (Kubernetes, Anvil): desired state + convergence, with liveness proofs.
   - *Refinement* (Fiat): spec is compiled into code by proven rewrites.
   They are compatible: Datalog-style rules for the logic, reconciliation for
   infrastructure, refinement for the compiler.
4. **Shipping strategy that works:** Cedar's recipe. A small executable model in Lean
   with proofs, a fast Rust implementation, and differential testing between them.

## Candidate architecture (first sketch, to discuss)

```
 source (.ol)   relations, rules, typed endpoints, policies, invariants
      |
 core calculus  small, formalized in Lean 4 (semantics + type safety proof)
      |
 checker        decidable fragment: NetKAT-style policy equivalence,
                schema/protocol checks; SMT for invariants; Lean for the rest
      |
 dataflow IR    incremental (DBSP / DFIR-like)
      |
 runtime        Rust (hyper/tokio) or Wasm; "platforms" for proxy, http server, worker
```

Tiny flavour of what the surface could look like (nothing settled):

```
service api {
  route GET /users/:id  -> users[id]           where auth.can(caller, read, users[id])
  route * /static/*path -> file("./public", path)
}

proxy edge {
  upstream api  = pool(api@10.0.0.{1..3}, health = GET /health within 2s)
  "/api/*"      -> api   with rate(caller.ip) <= 100/min
  invariant     no_request_reaches(api) unless tls
}
```

## Reading list (start here)

1. Cedar paper: "How We Built Cedar: A Verification-Guided Approach" — https://arxiv.org/abs/2407.01688
2. Hydro — https://github.com/hydro-project/hydro and https://hydro.run
3. NetKAT: "NetKAT: Semantic Foundations for Networks" (POPL 2014)
4. Ur/Web: "Ur/Web: A Simple Model for Programming the Web" (POPL 2015)
5. Fiat: "Fiat: Deductive Synthesis of Abstract Data Types in a Proof Assistant" (POPL 2015)
6. Declarative Networking (Loo et al., CACM 2009)
7. Anvil (OSDI 2024) — https://www.usenix.org/conference/osdi24/presentation/sun-xudong
8. EverParse (USENIX Security 2019) and Project Everest
9. Keeping CALM (Hellerstein & Alvaro, CACM 2020)
10. Lean web experiments: https://paulbutcher.com/lean2.html
