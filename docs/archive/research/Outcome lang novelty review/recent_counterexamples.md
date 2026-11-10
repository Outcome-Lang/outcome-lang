# Recent (2023-2026) counterexamples to the outcome-lang novelty claim

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../../language.md).

Claim tested: outcome-lang is the first executable application language (Dedalus-style Datalog with ticks; web server with persistent state plus browser client) in which programmer-written invariants (relational `always`, `always next`, keys, "every request answered") are proved automatically at compile time by a decision procedure that is itself mechanically proved sound (Rocq, extracted to OCaml), so no SMT solver is trusted.

For each item: (a) automatic vs manual, (b) trusted SMT vs verified checker, (c) executable application language or not.

Summary table:

| Work | (a) Automatic? | (b) Trust | (c) Executable app language? | Defeats claim? |
|---|---|---|---|---|
| Veil (CAV 2025, Lean 4) | Automatic (SMT) + manual fallback | SMT trusted by default; Lean-SMT reconstruction optional, off by default | No: protocol specs, executed only by model checker | No (closest in spirit) |
| Lean `bv_decide` | Automatic | Verified LRAT checker (certificate checking) | No: a tactic | No |
| Lean-SMT / Lean-auto | Automatic | cvc5 proofs replayed in Lean kernel (partial rule coverage) | No: tactics | No |
| LoRe (ECOOP 2023 / TOPLAS 2024) | Automatic | Viper (SMT-based), trusted | Yes: local-first app language | No (trusts SMT) |
| Hydro Lean formalization (PR #3190, Sep 2026, draft) | Mostly manual (Lean proofs + simp automation) | Lean kernel, no SMT | Models Hydro/Rust programs; not a compile-time checker for user programs | No, but nearest Datalog-family neighbour |
| "Let it Flow" / Wavelet (PLDI 2026) | Compiler correctness proof | Lean | Dataflow hardware compiler; not Hydro | No (unrelated) |
| Cedar SymCC / SymCert (OOPSLA 2024; FMCAD 2026) | Automatic | Encoder verified in Lean; cvc5 does the solving (trust status unconfirmed) | Policy language, not an application language | No |
| Datalog proof checker in Lean (ITP 2025) | Automatic checking | Verified checker | Checks derivations (reasoner results), not program invariants | No |
| Isabelle Datalog analyses (SAC 2024) | Manual proofs | Isabelle | Not an app language | No |
| CAVA, Munta (Isabelle) | Automatic, push-button | Verified executable model checkers | Model-checking inputs (LTL/automata, timed automata); not app languages; pre-2023 | No (precedent for "verified push-button checker") |

## Veil (Lean 4 framework for transition systems / distributed protocols)

### Takeaway
Veil discharges invariants automatically through SMT (cvc5/Z3 via Lean-auto/Lean-SMT), but in the CAV 2025 paper proof reconstruction is off by default, so a successful SMT check is admitted (trusted). It has a verified VC generator and an executable-spec model checker, but it is a protocol-specification framework, not an application language that ships a server. It is the closest recent neighbour but does not defeat the claim.

### Cited Findings
- Veil is a Lean 4 framework for distributed protocols. It combines SMT automation (Lean-auto or Lean-SMT translate goals for cvc5 or Z3) with interactive Lean proof, and its VC generator is proved sound against the spec language semantics. Presented at CAV 2025 by NUS authors. — [Lean use case: Veil](https://lean-lang.org/use-cases/veil/); [Veil CAV'25 paper](https://ilyasergey.net/assets/pdf/papers/veil-cav25.pdf); [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-031-98682-6_2)
- Paper text, `solve_clause` output: "(i) either the verification succeeded and the goal is admitted", with footnote 3: "Currently, proof reconstruction (provided by Lean-SMT) is off by default in Veil." So by default the SMT result is trusted. — [Veil CAV'25 paper](https://ilyasergey.net/assets/pdf/papers/veil-cav25.pdf) (text extracted locally with pdftotext)
- Evaluation: 1704 lines of Lean, 85 actions, 185 invariants, all with Ivy equivalents, proved automatically with `#check_invariants`, using a 5 s per SMT query timeout. — [Veil CAV'25 paper](https://ilyasergey.net/assets/pdf/papers/veil-cav25.pdf)
- The Lean use-case page says that with Lean-SMT, "proofs produced by external solvers are checked by Lean's kernel", and that Loom makes the model checker and SMT solver reason about "the same system, both derived from a single executable specification". It does not mention code generation to a deployable target. — [Lean use case: Veil](https://lean-lang.org/use-cases/veil/)
- A Veil 2.0 pre-release adds a TLC-style explicit-state model checker. — [Reservoir: verse-lab/veil](https://reservoir.lean-lang.org/@verse-lab/veil); [SPLASH/SAS 2025 talk](https://2025.splashcon.org/details/sas-2025-papers/17/Multi-Modal-Verification-of-Distributed-Systems-in-Lean)

### Inferences
- (a) Automatic for first-order invariants, with manual fallback. (b) SMT trusted by default (CAV'25), with optional kernel-checked replay. Even when replay is on, that is certificate checking of an untrusted solver, not a verified decision procedure, and it fails when cvc5 rules are not reconstructed. (c) Not an application language: specs run only inside the model checker. If the use-case page reflects Veil 2.x with reconstruction on by default, the trust gap narrows, but the "executable web application language" part still separates it from outcome-lang.
- outcome-lang should cite Veil as the nearest point and state the distinction precisely: a verified decision procedure (no external solver) versus solver plus optional replay, and a deployable app language versus a protocol model.

### Gaps
- Whether Veil 2.x (2026) turns Lean-SMT reconstruction on by default is not confirmed. The use-case page implies kernel checking but does not say it is the default.
- The "Velvet" tool mentioned in a news headline ([AZ Big Media](https://azbigmedia.com/business/veil-and-velvet-the-new-lean-tools-bringing-mathematical-proof-to-working-code/)) was not investigated. It may be a Loom-based verifier for executable code and is worth checking.

## Lean 4 verified automation (omega, grind, bv_decide, lean-smt, Lean-auto)

### Takeaway
Lean's automation is almost all proof-producing or certificate-checking (the kernel checks the output), not mechanically verified decision procedures. The main exception is `bv_decide`'s LRAT checker, which is proved correct, but it checks certificates from an untrusted SAT solver. I found no application language built on these tactics that proves user invariants automatically at compile time.

### Cited Findings
- `bv_decide` sends the goal to an external SAT solver and verifies the LRAT UNSAT proof in Lean. The LRAT checker module includes "a proof that the given CNF is unsat if the checker succeeds" (`check_sound`). — [Lean API: Std.Tactic.BVDecide.LRAT.Checker](https://lean-lang.org/doc/api/Std/Tactic/BVDecide/LRAT/Checker.html); [LeanSAT (merged into core)](https://reservoir.lean-lang.org/@leanprover/LeanSAT)
- The `grind` reference says grind is not meant for combinatorially exploding search and points to `bv_decide` for bit-level problems. Lean 4.34 integrates `bv_decide` into grind. — [Lean reference: grind](https://lean-lang.org/doc/reference/latest/The--grind--Tactic/); [v4.34.0 release notes](https://lean-lang.org/doc/reference/4.35.0-rc3/releases/v4.34.0/)
- Lean-SMT requests a CPC proof from cvc5 and replays each step in Lean, covering about 200 of 662 CPC rules. Unreconstructed steps are left to the user. Lean-auto does the Lean-to-SMT-LIB translation. — [Lean-SMT arXiv 2505.15796](https://arxiv.org/pdf/2505.15796)
- LRAT-Catcher (arXiv, July 2026) runs Lean core's verified LRAT checker as compiled native code via reflection. — reported in search summary only; [LRAT-Catcher listing](https://docshare.wps.com/document/lrat-catcher-importing-sat-solver-certificates-into-lean-4-by-reflection/82556/_payload.json) (secondary mirror, unconfirmed)

### Inferences
- `omega` and `grind`: from background knowledge, not confirmed by a source in this session, both are tactics that build proof terms checked by the kernel. Neither is a decision procedure proved sound once and for all. (`omega` is described as a complete decision procedure for linear integer/natural arithmetic, but soundness comes from kernel-checking each generated proof.) This is the LCF/certificate style, the same trust class as SMTCoq. It is a different design point from outcome-lang's "verified-once, extracted" procedure, though it gives a comparable end-to-end guarantee when used inside Lean.
- None of these is (c) an executable application language. A Lean-based app framework could use them, but I found no such framework that proves app invariants automatically.

### Gaps
- No primary source fetched for `omega` internals (proof-term generation versus reflection). Mark as unconfirmed.
- I found no Lean web-application framework with automatic invariant checking.

## LoRe (Haas, Mogk, Yanakieva, Bieniusa, Mezini; ECOOP 2023 / TOPLAS 2024)

### Takeaway
LoRe is the closest application-language counterexample: a local-first reactive programming model whose compiler automatically checks developer invariants and emits executable code. It discharges invariants by translating to Viper, an SMT-backed (Z3) verifier, so the solver and the translation are trusted, and I found no mechanization. It does not defeat the "without trusting an SMT solver" part of the claim.

### Cited Findings
- LoRe is a programming model and compiler for local-first software that checks developer-supplied safety invariants. It uses static analysis and verification to find interactions that could violate invariants and adds coordination only where needed. — [arXiv 2304.07133](https://arxiv.org/abs/2304.07133); [ECOOP 2023, LIPIcs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2023.12)
- The data-flow graph and invariants are translated into Viper's intermediate verification language, with one Viper method per interaction. The prototype outputs verified executable code. — [arXiv PDF 2304.07133](https://arxiv.org/pdf/2304.07133)
- Extended version in ACM TOPLAS, DOI 10.1145/3633769. — [Crossref](https://api.crossref.org/works/10.1145%2F3633769); [Mezini publications](https://www.ae-info.org/ae/User/Mezini_Mira/Publications?skin=raw)

### Inferences
- (a) Automatic. (b) Trusts Viper and its SMT backend (Viper uses Z3; background knowledge, not re-confirmed here) and the unverified LoRe-to-Viper translation. (c) Yes, an executable application language (Scala/REScala-based, per background knowledge).
- outcome-lang should cite LoRe as the strongest prior "app language with automatically verified invariants" and distinguish it on the trust base.

### Gaps
- I did not check whether any 2024-2026 LoRe follow-up mechanizes the translation or removes the SMT dependency. None surfaced in searches.

## Hydro / Dedalus verification 2023-2026

### Takeaway
There is a Lean 4 formalization of Flo/Hydro in progress: hydro-project/hydro PR #3190, a draft opened September 2026. It proves Paxos agreement for a ported Hydro program, using Lean proofs plus custom simp automation, with no SMT. It is not a compile-time decision procedure for user invariants, and it has not been published or merged. "Let It Flow" (PLDI 2026) is unrelated to Hydro: it verifies a compiler for spatial-dataflow hardware.

### Cited Findings
- PR #3190, "wip: Lean formalization of Flo / Gyatso / Hydro", by shadaj (Shadaj Laddad), with commits co-authored by an AI agent account. Draft, opened 5 Sep 2026, last force-push 21 Sep 2026. Lean 4, later with Mathlib. It ports Hydro's Paxos and proves `commit_agreement` (two committed values for a slot are equal, assuming quorum intersection). Commit messages claim zero `sorry`s and only standard axioms. Also includes a 2PC model and executable falsifiers that reproduce two bugs in the Rust code. — [hydro PR #3190](https://github.com/hydro-project/hydro/pull/3190)
- Automation in the PR: a `hydro def` construct and engine generate proof obligations, some coupling lemmas are generated, and custom simp sets (`co_simp`, `co_wf_simp`, `den`) discharge goals. The visible text mentions no SMT and no verified decision procedure, and does not mention Dedalus. — [hydro PR #3190](https://github.com/hydro-project/hydro/pull/3190) (about 200k of 210k characters read)
- "Let it Flow: A Formally Verified Compilation Framework for Asynchronous Dataflow" (Lin, Cai, Surbatovich, et al.; PLDI 2026; arXiv 2608.05451) presents Wavelet, a compiler for spatial dataflow hardware (compared against a RipTide compiler). Two backend passes are verified in Lean for forward simulation and determinacy. No Hydro connection. — [arXiv 2608.05451](https://arxiv.org/abs/2608.05451); [UMD talk](https://talks.cs.umd.edu/talks/4525)
- A general search for a Lean or Coq formalization of Dedalus found nothing. — [search: CSLib etc., no Dedalus hits](https://arxiv.org/pdf/2602.04846)

### Inferences
- (a) PR #3190 is mostly manual or tactic-assisted proof per program, not push-button checking of arbitrary user invariants. (b) Lean kernel, no SMT. (c) It models Hydro (Rust) programs. It is not a language whose compiler proves invariants. It is the closest Datalog/dataflow-family work and could become a competitor if Hydro adds automatic checking. Being an unmerged draft, it is weak as published prior art, but outcome-lang should mention it.
- Hydro could add a decidable fragment checker to this Lean development, but there is no evidence of one yet.

### Gaps
- The last ~10k characters of the PR page were not read.
- I found no peer-reviewed 2023-2026 mechanization of Dedalus semantics or of Flo (beyond Flo's own paper, covered earlier).

## Other 2023-2026 work: verified checkers for DSLs and Datalog; verified push-button checkers

### Takeaway
Cedar is the strongest industrial example of a "verified analysis of a DSL": the symbolic compiler and encoder are verified in Lean, but the satisfiability check is done by cvc5, and I could not confirm whether its answers are trusted or certified. Verified Datalog work in this window checks derivations, not program invariants. Verified push-button model checkers (CAVA, Munta) are precedents for "verified decision procedure, extracted to executable code", but they are not application languages. None of these defeats the claim.

### Cited Findings
- Cedar (OOPSLA 2024, Proc. ACM PL 8 OOPSLA1): its design allows a sound and complete logical encoding for policy analysis. Types map to SMT types (including cvc5's non-standard theory of sets), and experiments use cvc5 1.0.5. — [arXiv 2403.04651](https://arxiv.org/abs/2403.04651) (PDF text extracted locally)
- The Cedar Symbolic Compiler is implemented and proved correct in Lean, and the `cedar-policy-symcc` crate says its compiler and verifiers are formally modeled and verified in Lean. Supported analyses include always-allows, always-denies, equivalence and disjointness. — [AWS Open Source Blog: Cedar Analysis](https://aws.amazon.com/blogs/opensource/introducing-cedar-analysis-open-source-tools-for-verifying-authorization-policies/); [docs.rs cedar-policy-symcc](https://docs.rs/cedar-policy-symcc)
- SymCert (Torlak, FMCAD 2026): a Lean framework for verified SMT-based Cedar analyses, with a verified symbolic compiler and authorizer, a hierarchy enforcer, and a counterexample extractor. It verifies five analyses used in an AWS service. — [Amazon Science: SymCert](https://www.amazon.science/publications/symcert-verifying-smt-based-policy-analyses)
- "How We Built Cedar" lists Lean-proved properties such as validator soundness. — [arXiv 2407.01688](https://arxiv.org/pdf/2407.01688)
- A Lean 4 checker for Datalog reasoning results (proof trees and DAGs), verified against Datalog semantics (Tantow, Gerlach, Mennicke, Krötzsch; ITP 2025). — [LIPIcs ITP 2025.36](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.36); [TU Dresden page](https://iccl.inf.tu-dresden.de/web/Verifying_Datalog_Reasoning_with_Lean/en)
- First Isabelle formalization of stratified Datalog, used to prove four classic bit-vector analyses correct (Schlichtkrull, Hansen, Nielson; SAC 2024). — [SAC 2024 PDF](https://people.cs.aau.dk/~andsch/SAC2024.pdf)
- CAVA: a fully verified executable LTL model checker in Isabelle/HOL (CAV 2013, later verified partial-order reduction). Munta: a verified timed-automata model checker (TACAS 2018), exportable to an MLton-compiled standalone executable. — [CAVA](https://cava.in.tum.de/); [Munta AFP entry](https://devel.isa-afp.org/entries/Munta_Model_Checker.html); [JAR17 POR](https://www21.in.tum.de/~lammich/pub/JAR17_POR.pdf)
- A broad search for 2025-2026 "invariants proved automatically by a verified, extracted checker without SMT for stateful applications" returned only LLM-assisted proof work (for example AutoRocq, arXiv 2511.17330), which is not push-button decision procedures. — [AutoRocq arXiv 2511.17330](https://arxiv.org/abs/2511.17330)

### Inferences
- Cedar: (a) automatic; (b) verified encoder, but the solver is very likely trusted for UNSAT. This is my inference, not confirmed, because the SymCert PDF was password-protected and could not be read. (c) Authorization policy DSL, not an application language with state and time. It is the best example of the trend outcome-lang belongs to and should be cited, with the distinction drawn on solver trust and expressiveness.
- CAVA and Munta show that "verified, extracted, push-button checker" is established technique (pre-2023). The novelty of outcome-lang therefore lies in the combination (application language + Dedalus-style temporal Datalog + compile-time invariants + verified procedure + no SMT), not in any single ingredient. The claim should be worded that way.
- I found no 2023-2026 counterexample that meets all of: executable application language, automatic compile-time invariant proving, and a mechanically verified procedure with no trusted SMT. The claim "as far as we know, first" survives this search, with the nearest neighbours being Veil (trusted SMT by default, not an app language), LoRe (trusted Viper/SMT), Cedar (verified encoder, cvc5, policy-only), and the draft Hydro Lean formalization (manual or tactic proofs, unpublished).

### Gaps
- SymCert's treatment of cvc5 (trusted versus proof-checked) is unconfirmed (PDF unreadable).
- Not searched in depth: Dafny-verified analyzers for DSLs, verified EPR/Bernays-Schönfinkel deciders in Rocq or Isabelle (2023-2026), Isabelle-verified Datalog-based web frameworks, and CPP/ITP 2025-2026 proceedings item by item. A targeted DBLP sweep of CPP 2025/2026 and ITP 2025/2026 titles would raise confidence.
- Coverage limits: about 15 searches and fetches. Absence of evidence here does not prove absence.
