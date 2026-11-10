# Datalog-family and declarative languages for distributed systems: prior art for outcome-lang

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../../language.md).

Scope: Dedalus/Bloom/Hydro lineage, production and research Datalogs, mechanized (proof-assistant) Datalog, static verification of Datalog-style programs, and whether anything combines Datalog-style programs with automatically proved user invariants and a verified checker. Research done in October 2026 with web search (about 22 tool calls). Where a claim comes only from a search-engine summary of a primary page and was not read in full, that is noted.

## 1. Dedalus, Bloom, Bloom^L, CALM/coordination analysis, Hydro: what do they check and how?

### Takeaway
The Berkeley line (Dedalus to Bloom to Bloom^L to Blazes to Hydro) checks one kind of property: **consistency/determinism through monotonicity (CALM)**. It does this with syntactic or type-level analysis, plus paper (not mechanized) semantics proofs. None of these systems takes user-written relational invariants, key constraints or request/response liveness obligations and proves them. Katara (verified lifting) does use SMT-backed automatic verification, but only to synthesize CRDTs whose convergence and ordering are correct. Dedalus is the direct ancestor of outcome-lang's tick and @next semantics.

### Cited Findings
**Dedalus (Alvaro, Marczak, Conway, Hellerstein, Maier, Sears; tech report 2009, Datalog 2.0 2010/LNCS 2011)**
- Dedalus is Datalog with negation in which the last column of every predicate is a timestamp. A rule is either *deductive* (head at the same timestamp as the body) or *inductive* (head at the successor timestamp), with asynchronous rules for nondeterministic delivery. This is the same model as outcome-lang's strata-within-a-tick plus @next. — [EECS-2009-173 tech report](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2009/EECS-2009-173.pdf); [Springer chapter](https://link.springer.com/chapter/10.1007/978-3-642-24206-9_16)
- The only correctness checks in Dedalus are **conservative syntactic checks for temporal safety (eventual quiescence) and temporal stratification**: sufficient conditions, not a decision procedure. They concern well-definedness, not user properties. — [EECS-2009-173](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2009/EECS-2009-173.pdf) (from search summary)
- A separate model-theoretic confluence analysis for Dedalus+ fragments exists ("Confluence Analysis for Distributed Programs: A Model-Theoretic Approach"). — [ResearchGate](https://www.researchgate.net/publication/228447260_Confluence_Analysis_for_Distributed_Programs_A_Model-Theoretic_Approach)

**CALM theorem**
- The CALM conjecture (Hellerstein, PODS 2010 keynote), as revised and proved by Ameloot, Neven and Van den Bussche using relational transducer networks: a query has a coordination-free distributed implementation **iff** it is monotone. "Oblivious" transducers syntactically capture the monotone queries. Published at PODS 2011, pp. 283–292; the JACM version was not confirmed by my search. — [arXiv 1012.2858](https://arxiv.org/pdf/1012.2858)
- Hellerstein and Alvaro, "Keeping CALM: When Distributed Consistency is Easy," CACM 63(9), Sep 2020, pp. 72–81. It says the Ameloot formalization "remains the reference formalism". — [arXiv 1901.01930](https://arxiv.org/pdf/1901.01930)
- These are **paper proofs about computability/expressiveness**, not a program verifier. In Bloom, "CALM analysis" is a syntactic monotonicity check on the dataflow (points of order), which can show that modules reach consistency without coordination. — [Bloom^L tech report](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2012/EECS-2012-167.html)
- 2025 follow-up: Power, Koutris and Hellerstein, "The Free Termination Property of Queries Over Time" (ICDT 2025), asks when nodes can terminate without coordination. — [arXiv 2502.00222](https://arxiv.org/abs/2502.00222)

**Bloom^L (Conway, Marczak, Alvaro, Hellerstein, Maier; SoCC 2012 / UCB/EECS-2012-167)**
- Adds user-defined join semilattices and monotone functions to Bloom, which extends CALM analysis from set-monotone programs to lattice-monotone programs. Demonstrated with a Dynamo-style KVS. Checking is a static monotonicity analysis; lattice laws (ACI) are trusted, not verified. — [EECS-2012-167](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2012/EECS-2012-167.html)

**Blazes (Alvaro, Conway, Hellerstein, Maier; ICDE 2014 / UCB/EECS-2013-133)**
- A coordination-analysis framework. It labels components with order-sensitivity, statefulness and replication properties, reasons about them transitively over dataflow compositions, and **synthesizes coordination code** where needed. Bloom programs need no annotations because the language semantics let Blazes infer the labels; Storm programs need manual annotations. — [EECS-2013-133](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2013/EECS-2013-133.html); [arXiv 1309.3324](https://ar5iv.arxiv.org/html/1309.3324)

**Hydro / Hydroflow / Hydroflow+ (now "Hydro", Rust; 2021–2026)**
- Hydroflow (Samuel, Cheung, Hellerstein; tech report 2021) is the low-level dataflow runtime "for constructively correct systems". The project describes itself as "a Rust framework for correct and performant distributed systems". — [hydro.run/research](https://hydro.run/research/); [GitHub hydro-project/hydro](https://github.com/hydro-project/hydro)
- Laddad (who now leads the Hydro team at AWS) describes Hydro as "a Rust framework that enforces distributed correctness at compile-time". As far as I could find, the mechanism is **types**: location types (Process<P>, Cluster<C>) and stream types that encode ordering/boundedness so that nondeterminism is visible in the type. It does not involve user-stated invariants. — [shadaj.me](https://www.shadaj.me/); [Stageleft, GPCE '26, DOI 10.1145/3814885.3816414](https://dl.acm.org/doi/pdf/10.1145/3814885.3816414); [Laddad dissertation EECS-2025-85](http://www2.eecs.berkeley.edu/Pubs/TechRpts/2025/EECS-2025-85.pdf)
- **Flo** (Laddad, Cheung, Hellerstein, Milano; POPL 2025, PACMPL, DOI 10.1145/3704845): a semantic foundation for progressive stream processing. It defines *streaming progress* and *eager execution*, which together give deterministic, up-to-date outputs, and it supports compositional proofs of determinism and completeness. It expresses Flink windows, LVars thresholds and DBSP. I found no evidence that Flo's proofs are mechanized. — [ACM DL](https://dl.acm.org/doi/10.1145/3704845); [arXiv 2411.08274](https://arxiv.org/pdf/2411.08274). (One search summary said "PLDI 2025"; hydro.run and the DOI say POPL 2025.)
- **Katara** (Laddad, Power, Milano, Cheung, Hellerstein; OOPSLA 2022, PACMPL 6 OOPSLA2, Art. 173): synthesizes CRDTs from sequential data types by **verified lifting**. The correctness criterion pairs a sequential reference type with an ordering constraint for non-commutative operations. Correctness is encoded in SMT, with synthesized inductive invariants and hand-written grammars. Verification is automatic but SMT-based (the solver is trusted, nothing is mechanized in a proof assistant), and the target is CRDT convergence/equivalence, not application invariants. — [arXiv 2205.12425](https://arxiv.org/abs/2205.12425); [GitHub](https://github.com/hydro-project/katara)
- "Keep CALM and CRDT On" (VLDB 2023) uses monotonicity to decide which queries over CRDT state are safe without coordination. — [arXiv 2210.12605](https://arxiv.org/abs/2210.12605)
- "Optimizing Distributed Protocols with Query Rewrites" (SIGMOD 2024) gives **correctness-preserving rewrites** (decoupling, partitioning) for 2PC/Paxos expressed in a Dedalus-like form. "Bigger, not Badder" (PaPoC 2024) includes a paper proof of rewrite correctness for BFT. — [arXiv 2404.01593](https://arxiv.org/abs/2404.01593); [hydro.run/research](https://hydro.run/research/)
- "Initial Steps Toward a Compiler for Distributed Programs" (ApPLIED 2023) describes semantics- and consistency-preserving type transformations. — [arXiv 2305.14614](https://arxiv.org/abs/2305.14614)
- "Wrapping Rings in Lattices" (PaPoC 2024) and Power's dissertation (EECS-2025-103) cover the algebra of IVM plus CRDTs and CALM. — [hydro.run/research](https://hydro.run/research/)

### Inferences
- Across this lineage, "correctness" means confluence/determinism/coordination-freedom, checked by monotonicity analysis or types. Application-level safety properties (invariants over relations, keys, request answered) are outside its scope. outcome-lang's `always`/`key`/`answers` obligations are a different, complementary axis. outcome-lang could adopt CALM-style monotonicity analysis as a further property, but it does not overlap with it.
- No Hydro-lineage artifact I found is mechanized in a proof assistant. Katara is SMT-verified, and Flo and CALM have paper proofs.

### Gaps
- I could not confirm whether any 2025–2026 Hydro paper adds user-specified safety properties or a mechanized semantics. The hydro.run list I read ends in 2025, apart from Stageleft at GPCE '26.
- I did not read the full Dedalus paper to quote its exact safety/stratification checks. The description above comes from search summaries.

## 2. Production and research Datalogs: integrity constraints, and are any checked statically?

### Takeaway
Where these systems support integrity constraints at all (LogicBlox/LogiQL, RelationalAI Rel), they **check them at run time, per transaction, and abort or roll back on violation**. Static checking is limited to types (LogiQL, Rel "type constraints", DDlog's type system, Flix/Datafun lattice and monotonicity typing). I found no production Datalog that statically proves user-written invariants or keys over derived/state relations.

### Cited Findings
- **LogicBlox / LogiQL**: integrity constraints are rules with `false`/`fail()` heads or `->` implications, and they restrict the database state. **They are checked at run time**: constraints are checked when a block is installed (installation is rolled back on failure), and on each update the rules are re-evaluated and any violated constraint rolls the update back. Type constraints (unary predicates) are type-checked both statically and dynamically when rules are added. — [LPOP, arXiv 2008.07901 §2](https://arxiv.org/pdf/2008.07901); [LogicBlox ICS 2009 slides](https://www.coin-or.org/OS/publications/LogicBloxICS2009.pdf); [Design and implementation of the LogicBlox system (SIGMOD 2015) via RelationalAI](https://relational.ai/blog/design-and-implementation-of-the-logicblox-system)
- **RelationalAI Rel**: `ic name { ... }` declarations come in three kinds: type, value and logical constraints. Type constraints "can usually be evaluated statically". Others are re-evaluated when state changes, and a violation **aborts the transaction** through an `abort` relation. ICs can express functional dependencies and foreign keys. — [Rel IC concepts](https://docs.relational.ai/rel/concepts/integrity-constraints); [IC reference](https://docs.relational.ai/rel/ref/ic-reference); [Rel paper, arXiv 2504.10323](https://arxiv.org/pdf/2504.10323)
- **Differential Datalog (DDlog, VMware)**: incremental Datalog compiled to Differential Dataflow, with a rich type system, expression language, modules, and C/Rust/Java bindings, under the MIT license. I found no integrity-constraint or invariant-proving feature. — [VMware Research project page](https://research.vmware.com/projects/differential-datalog-ddlog)
- **Soufflé**: synthesizes C++ from Datalog. Its focus is static-analysis performance. — [Formulog paper, arXiv 2009.08361](https://arxiv.org/pdf/2009.08361)
- **Formulog** (Bembenek, Greenberg, Chong; OOPSLA 2020): Datalog plus a first-order ML fragment plus SMT terms and solver calls in rules, for writing SMT-based static analyses. It *uses* SMT inside rules, but it does not verify properties *of* the Datalog program. — [arXiv 2009.08361](https://arxiv.org/pdf/2009.08361); faster engine in [OOPSLA 2024, arXiv 2408.14017](https://arxiv.org/pdf/2408.14017)
- **Flix**: Datalog extended with lattices, monotone functions in a pure functional language, and ADTs. **Datafun**: a lambda calculus whose type system tracks lattice monotonicity. Both are static type-level monotonicity guarantees, not invariant proofs. — [Zucker Datalog notes (secondary)](https://www.philipzucker.com/notes/Languages/datalog/); Flan (POPL 2024) as related work: [DOI 10.1145/3632928](https://dl.acm.org/doi/10.1145/3632928)
- **Logica** (Google, 2021): a successor to Yedalog. Datalog-like with aggregation, it compiles to SQL (BigQuery, with experimental PostgreSQL/SQLite) and targets maintainability and testing of queries. I found no constraint verification. — [Google Open Source Blog](https://opensource.googleblog.com/2021/04/logica-organizing-your-data-queries.html?m=1); [InfoWorld](https://www.infoworld.com/article/2264479/googles-logica-language-addresses-sqls-flaws.html)
- **Lasp** (Meiklejohn and Van Roy; PPDP 2015, pp. 184–195): a coordination-free language combining deterministic dataflow with state-based CRDTs, implemented in Erlang on Riak Core. Its guarantee is convergence by construction (lattice monotonicity), with no user invariants. — [ACM DL 10.1145/2790449.2790525](https://dl.acm.org/doi/10.1145/2790449.2790525); [preprint](https://christophermeiklejohn.com/publications/ppdp-2015-preprint.pdf)

### Inferences
- The industrial norm (LogicBlox, Rel) is a transactional runtime IC with abort, which is the same thing outcome-lang uses as its *fallback* (verified runtime monitors). What sets outcome-lang apart is attempting static discharge first, plus mechanized soundness of both the prover and the monitors.
- Type-level monotonicity (Flix, Datafun, Bloom^L, Lasp) is the only widely deployed "static" guarantee in this family.

### Gaps
- **Eve** (Chris Granger / Kodowa): I found no primary source in my searches, so I can make no claims about its constraint features.
- I could not confirm whether DDlog has any primary-key declaration semantics. My searches did not cover its language reference.
- The Datafun (ICFP 2016) and Flix (PLDI 2016) primary papers were not directly retrieved. The characterizations above come from secondary sources.

## 3. Mechanized/verified Datalog (Coq, Isabelle, Lean; IVM; stratified negation)

### Takeaway
Several proof-assistant formalizations of Datalog exist. The main ones are a Coq/SSReflect-certified engine for standard **and stratified** Datalog (ITP 2017), a Coq-certified incremental engine for Regular Datalog with an extracted OCaml engine (2018), an Isabelle AFP entry on stratified Datalog (SAC 2024), a Lean result checker (ITP 2025), and a Lean formalization of DBSP's incremental view maintenance theory. None of them covers Dedalus-style time/ticks, and none verifies a property prover for user invariants over programs.

### Cited Findings
- **Benzaken, Contejean, Dumbrava, "Certifying Standard and Stratified Datalog Inference Engines in SSReflect"**, ITP 2017, LNCS 10499, pp. 171–188, [DOI 10.1007/978-3-319-66107-0_12](https://doi.org/10.1007/978-3-319-66107-0_12): Coq-verified Datalog engines with and without (stratified) negation. — [Toccata publication list](https://toccata.lri.fr/publications/dumbrava.fr.html); [Agda list summary](https://lists.chalmers.se/pipermail/agda/2018/010505.html)
- Dumbrava's PhD thesis (defended 2 Dec 2016), "A Coq Formalization of Relational and Deductive Databases, and Mechanizations of Datalog". — [LRI](https://www.lri.fr/these.habilitation_en.php%3Fths=745.html)
- **Bonifati, Dumbrava, Gallego Arias, "Certified Graph View Maintenance with Regular Datalog"** (TPLP 2018 / ICLP): a Coq-verified incremental view-maintenance engine for Regular Datalog (non-recursive plus transitive closure), proved sound against the declarative semantics and **extracted to OCaml**. About 1062 lines of definitions and 734 of proofs, and it outperforms non-incremental evaluation on graph benchmarks. — [arXiv 1804.10565](https://arxiv.org/pdf/1804.10565); [TPLP](https://www.cambridge.org/core/journals/theory-and-practice-of-logic-programming/article/certified-graph-view-maintenance-with-regular-datalog/889694FBB122E0823DD9F726511CDA69)
- CPP 2021 talk listing, "Developing and certifying Datalog optimizations in Coq/MathComp". — [POPL'21/CPP page](https://popl21.sigplan.org/details/CPP-2021/4/Developing-and-certifying-Datalog-optimizations-in-Coq-MathComp). I could not retrieve its abstract.
- **Isabelle AFP "Stratified Datalog"** (Schlichtkrull, Hansen, Nielson; SAC 2024): claims to be the first Isabelle formalization of stratified Datalog. It proves that stratified programs have least solutions and applies this to five bit-vector program analyses. It is a semantics formalization, not an executable engine. — [AFP entry](https://isa-afp.org/entries/Stratified_Datalog.html); [SAC 2024 PDF](https://people.cs.aau.dk/~andsch/SAC2024.pdf)
- **Tantow, Gerlach, Mennicke, Krötzsch, "Verifying Datalog Reasoning with Lean"** (ITP 2025, LIPIcs 352, 36:1–36:19, [DOI 10.4230/LIPIcs.ITP.2025.36](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.36)): instead of verifying an optimized engine, it uses a **certificate checker verified in Lean** that validates reasoner outputs as JSON proof trees or proof DAGs. This is the translation-validation approach. — [TU Dresden page](https://iccl.inf.tu-dresden.de/web/Verifying_Datalog_Reasoning_with_Lean/en)
- **DBSP** (Budiu et al., VLDB 2023): the DBSP paper says its theorems have machine-checked proofs, and a later version is formalized in Lean. Chajed's repository formalizes the DBSP operator theory and its specialization to relational algebra. — [VLDB PDF](https://www.vldb.org/pvldb/vol16/p1601-budiu.pdf); [GitHub tchajed/database-stream-processing-theory](https://github.com/tchajed/database-stream-processing-theory)

### Inferences
- outcome-lang's Rocq-proved semi-naive, stratified evaluator has the closest precedents in Benzaken/Contejean/Dumbrava 2017 (stratified engine in Coq) and Bonifati et al. 2018 (Coq-verified incremental engine extracted to OCaml). Precedent therefore exists for the evaluator piece. The novel parts would be (a) the tick/@next temporal layer and (b) the verified invariant prover over programs.
- I found no mechanized proof of semi-naive evaluation specifically. It may exist inside the 2017 work or the CPP 2021 work, but I could not confirm it.

### Gaps
- Whether the ITP 2017 engine is semi-naive or naive, and whether it is extracted. I did not read the paper body.
- I found no mechanized formalization of Dedalus, Bloom or any Datalog-with-time language.

## 4. Static verification of Datalog-style programs (invariants, FDs/keys, containment, temporal properties, declarative networking)

### Takeaway
Two prior threads come closest. (a) **Declarative networking verification** (Wang, Loo et al. 2008–2009: DNV, FVN, DRIVER): NDlog programs are translated into PVS axioms and properties are proved *interactively*, with user-driven proofs. (b) **Database-theory verification of relational transducers and data-driven/artifact systems** (Abiteboul, Vianu, Deutsch et al.): decidability results for temporal properties of restricted fragments. General FD/key implication for recursive Datalog is **undecidable**, so any static key checker must be incomplete, which justifies outcome-lang's runtime-monitor fallback. Ivy shows how a decidable-logic relational modeling approach can check invariants automatically, but Ivy is a modeling/verification language, not a Datalog application language.

### Cited Findings
- **Declarative Network Verification (DNV)** (Wang, Basu, Loo, Sokolsky; PADL 2009 / Penn tech report): generates logic axioms from NDlog programs. The process is **user-driven proof in PVS**, used to verify routing protocols, including eventual properties in dynamic settings. — [Penn repository](https://repository.upenn.edu/cis_reports/890)
- **Formally Verifiable Networking (FVN)** (Wang, Jia, Liu, Loo, Sokolsky, Basu; HotNets 2009): a unified logic-based framework in which a theorem prover checks protocol properties, with a property-preserving translation from verified specs to declarative (NDlog) implementations. A companion system, **DRIVER**, auto-translates NDlog to theorem-prover specifications. (From repository abstracts only.) — [Penn repository, Anduo Wang](https://repository.upenn.edu/entities/person/16cf900f-b3c1-4e12-b966-f4f41f5b8f1a); [Loo](https://repository.upenn.edu/entities/person/a1e4d01e-c2f4-4e01-94e0-0776f960d0e1)
- **Relational transducers** (Abiteboul, Vianu, Fordham, Yesha; PODS 1998 / JCSS 2000): log validation, temporal verification and equivalence are decidable for the "Spocus" fragment (semi-positive outputs, cumulative state). — [dbscholar summary](https://rmarcus.info/dbscholar/papers/h6d9971125a6e8094)
- **Data-driven web services/artifacts** (Deutsch, Sui, Vianu, JCSS 2007; Damaggio, Deutsch, Vianu 2012): verification of LTL-FO properties of data-driven web applications/artifact systems, decidable under restrictions (for example "feedback-free" systems with arithmetic). This line is conceptually closest to "verify temporal properties of a database-backed web app", but it gives decision procedures for restricted models, not a compiler for a programming language. — [Vianu Oxford talk](https://www.cs.ox.ac.uk/seminars/136.html); [Deutsch talk](https://cs.rptu.de/forschung/kolloquien/2014/deutsch/); [arXiv 2310.12180 related work](https://arxiv.org/pdf/2310.12180)
- **FD/key implication for recursive Datalog**: undecidable in general, and FD safety is undecidable even for monadic programs. Restricted classes and rule-based analyses (covering linear recursion) exist. — [Springer 2003 chapter](https://www.springerprofessional.de/en/implication-of-functional-dependencies-for-recursive-queries/14270060); [arXiv 1808.04663](https://arxiv.org/pdf/1808.04663)
- **Ivy** (Padon, McMillan, Panda, Sagiv, Shoham; PLDI 2016): the RML relational modeling language with verification conditions in EPR (decidable). It checks user-supplied inductive invariants automatically and returns finite counterexamples. Invariant inference has followed, for example Primal-Dual Houdini (POPL 2025 tutorial). Ivy relies on trusted SMT (Z3) and has no mechanized checker. — [Ivy PLDI paper](https://ilyasergey.net/CS6213/_static/papers/ivy.pdf); [MSR project](https://www.microsoft.com/en-us/research/project/ivy/); [POPL 2025 tutorial](https://popl25.sigplan.org/details/POPL-2025-tutorials/1/Verification-of-Distributed-Protocols-Decidable-Modeling-and-Invariant-Inference)

### Inferences
- outcome-lang's `always next R(...) => ...` (one-step inductive invariant over the tick transition) is close to Ivy's inductive-invariant check and to transducer verification. The differences are that outcome-lang's programs *are* the executable app, and its decision procedure is proved sound in Rocq rather than relying on a trusted SMT solver.
- DNV/FVN is the nearest "Datalog-for-distributed-systems plus proofs" precedent. Its proofs are interactive (PVS), the translation to PVS is not itself verified (as far as I found), and it targets routing protocols, not web apps.
- Because key implication is undecidable for recursive Datalog, outcome-lang's fallback to verified runtime monitors is a principled design choice and can be framed against this result.

### Gaps
- I did not find work on Datalog containment/equivalence in proof assistants (for example, Cosette/HoTTSQL-style SQL equivalence in Coq). My searches did not target it.
- I found no work verifying `answers`-style (request eventually answered) liveness for Datalog/Dedalus programs specifically.
- I could not confirm whether DRIVER's NDlog-to-PVS translation is proved correct.

## 5. Does anything combine Datalog-style programs with automatically proved user-written invariants and a verified checker?

### Takeaway
I found **no system** that combines all of the following: (1) a Datalog/Dedalus-style executable language for applications, (2) user-written invariants, keys and response obligations, (3) automatic static discharge, and (4) a prover or checker whose soundness is mechanized, with mechanized runtime-monitor fallback. Each piece has precedent separately: Dedalus semantics (Berkeley), runtime ICs (LogicBlox, Rel), interactive NDlog proofs (DNV/FVN in PVS), automatic SMT-based verification (Katara, Ivy), and verified Datalog engines and checkers (Coq 2017/2018, Isabelle 2024, Lean 2025, DBSP in Lean).

### Cited Findings
- Automatic plus SMT, but not mechanized, and not about user invariants of Datalog apps: Katara. — [arXiv 2205.12425](https://arxiv.org/abs/2205.12425)
- Automatic invariant checking in decidable logic over relational models, but not an executable Datalog language: Ivy. — [Ivy paper](https://ilyasergey.net/CS6213/_static/papers/ivy.pdf)
- Datalog for distributed systems plus theorem proving, but interactive: DNV/FVN. — [Penn repository](https://repository.upenn.edu/cis_reports/890)
- Mechanized Datalog evaluation, but without temporal layer or invariant prover: ITP 2017 and TPLP 2018. — [DOI 10.1007/978-3-319-66107-0_12](https://doi.org/10.1007/978-3-319-66107-0_12); [arXiv 1804.10565](https://arxiv.org/pdf/1804.10565)
- Verified checker for Datalog *results* (translation validation), not for program properties: Lean ITP 2025. — [DOI 10.4230/LIPIcs.ITP.2025.36](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2025.36)
- Runtime IC enforcement with transaction abort: LogicBlox, Rel. — [arXiv 2008.07901](https://arxiv.org/pdf/2008.07901); [Rel docs](https://docs.relational.ai/rel/concepts/integrity-constraints)

### Inferences
- The defensible novelty claim for outcome-lang is in the *combination*: a Dedalus-style app language in which user-stated safety invariants, keys and request-answer obligations are discharged at compile time by a Rocq-proved-sound decision procedure (congruence closure plus Fourier-Motzkin plus case splits), with verified runtime monitors for the remainder, on a Rocq-verified stratified semi-naive evaluator. Prior art should be cited for each component, especially Dedalus, CALM/Bloom^L, DNV/FVN, Ivy, Katara, ITP 2017 and Bonifati 2018.
- Claim this with hedging ("we are not aware of"), because this survey made about 22 searches and did not cover every venue (CAV/CPP 2025–2026 in particular).

### Gaps
- I did not systematically search CPP/ITP/CAV 2025–2026 proceedings for verified-Datalog-with-time or verified web-app DSLs.
- I did not check Eve or recent agentic or "local-first" Datalog systems (for example, other CRDT-Datalog hybrids) for invariant features.
