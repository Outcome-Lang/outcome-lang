# Prior art: static correctness guarantees for web and database-backed applications (for outcome-lang)

> Historical design/research record. This describes the work and assumptions
> at the time it was written; it is not the current language specification
> or an active task list. See [the language reference](../../../language.md).

Method note: compiled from ~30 web searches (October 2026). Most findings come from abstracts, author pages, DBLP/ACM/USENIX listings and search-result summaries, not full-text reads. Where a claim rests on a secondary source, that is stated. "Mechanized" = machine-checked proof in a proof assistant. "Automated/unverified" = SMT/theorem-prover/model-checker based, with the checker itself unverified.

Reference point (outcome-lang, from the brief): Dedalus-style Datalog with ticks; HTTP/WebSocket server + SQLite state + browser client checked against server; Rocq-proved codec; inputs derived from raw events inside the verified core; user-stated `always` invariants, `always next` transition properties, `key` uniqueness, `answers request(rid) by response(rid)`; properties discharged by a decision procedure whose soundness is proved in Rocq.

---

## 1. Tierless / multitier web languages and their static guarantees

### Takeaway
Tierless languages (Links, Ur/Web, Eliom, Hop, ScalaLoci) give *type-safety* style guarantees (well-formed HTML/SQL, typed client-server calls, correct marshaling), not user-stated semantic invariants over persistent state. The one exception in this family is Ur/Web's UrFlow, which statically checks user-written *security* policies (expressed as SQL queries) with an unverified prover. None of the tierless languages found has a verified compiler; the closest mechanized multi-party work is Kalas (a verified choreography compiler on CakeML), which is not web/database oriented.

### Cited Findings
**Links (Cooper, Lindley, Wadler, Yallop; FMCO 2006, LNCS 4709, 2007)**
- One source language generates all three tiers; compiler targets JavaScript (client) and SQL (database); supports Ajax-style clients and statically typed message passing between concurrent processes; session state kept on the client. — [Links paper PDF](https://www.cl.cam.ac.uk/~jdy22/papers/links.pdf); [Springer listing](https://www.springerprofessional.de/links-web-programming-without-tiers/2873374); [links-lang.org](https://links-lang.org/)
- A CACM technical perspective credits Links with pioneering "tierless programming" (one statically typed functional language for all pieces of a web app). — [CACM Ur/Web article](https://cacm.acm.org/magazines/2016/8/205041-ur-web/fulltext)
- Guarantees: type safety of the whole program incl. language-integrated queries; no user-stated invariants; no verified compiler found.

**Ur/Web (Chlipala; PLDI 2010, POPL 2015, CACM 2016)**
- PLDI 2010 "Ur: Statically-Typed Metaprogramming with Type-Level Record Computation": type-level computation over first-class records/names so type-checking guarantees that *generated* code is valid; Ur/Web built as a library on it. — [Chlipala PLDI'10 page](https://adam.chlipala.net/papers/UrPLDI10/)
- POPL 2015 "Ur/Web: A Simple Model for Programming the Web": compiles one language to the web standard languages, encapsulates web state, offers concurrency via transactions + cooperative preemption; programming model formalized with an operational semantics (paper proof, not mechanized as far as found). — [Chlipala POPL'15 page](https://adam.chlipala.net/papers/UrWebPOPL15/); [CACM research highlight](https://adam.chlipala.net/papers/UrWebCACM/)
- Claimed static guarantees for well-typed programs include: no invalid SQL queries, no improper marshaling between DB and app or between browser and server; DB accessed only through schema-typed channels; metaprogrammed admin interface free of these bugs for any well-typed table description. — [CACM Ur/Web article](https://cacm.acm.org/magazines/2016/8/205041-ur-web/fulltext); [course reading PDF](https://css.csail.mit.edu/6.858/2015/readings/urweb.pdf)
- Counterpoint: Eliom authors argue some client/server communication errors are not caught by Ur/Web's typechecker because location inference and slicing happen late in compilation, after type checking. — [Eliom arXiv 1901.11411](https://arxiv.org/pdf/1901.11411)
- **UrFlow (Chlipala, OSDI 2010)** "Static Checking of Dynamically-Varying Security Policies in Database-Backed Applications": user-stated access-control / information-flow policies written as SQL queries (policy results bound what may be released; policies can depend on DB contents, e.g. an ACL table); checked statically by symbolic evaluation + automated theorem proving; no annotations beyond the policies; no runtime overhead. Checker not verified. — [UrFlow paper page](https://adam.chlipala.net/papers/UrFlowOSDI10/); [OSDI PDF](https://static.usenix.org/events/osdi10/tech/full_papers/Chlipala.pdf); [MIT DSpace](https://dspace.mit.edu/handle/1721.1/129993)

**Eliom / Ocsigen (Radanne, Vouillon, Balat; APLAS 2016; arXiv 2019)**
- OCaml dialect for tierless web; APLAS 2016 formalizes a core ML language with a type system, execution model and compilation scheme; claims type-safe client/server communication and static slicing with separate compilation/modularity. Paper formalization; no mechanized proof found. — [HAL hal-01349774](https://hal.archives-ouvertes.fr/hal-01349774); [arXiv 1901.11411](https://arxiv.org/pdf/1901.11411); [Radanne PhD thesis](https://www.irif.fr/~gradanne/papers/phdthesis.pdf)

**Hop / Hop.js (Serrano et al.)**
- Dynamically typed (Scheme, then JavaScript on Node.js); no static type checking and no static enforcement of client/server separation (per the Eliom authors' comparison; the Hop 2016 paper itself was not retrieved). — [arXiv 1901.11411](https://arxiv.org/pdf/1901.11411)

**ScalaLoci and multitier programming (Weisenburger, Salvaneschi et al.)**
- Multitier reactive programming in one compilation unit with placement types; recent work includes OOPSLA 2023 dynamic placement with first-class placed values and a 2024 chapter bridging active objects and multitier programming; ACM Computing Surveys 2020 survey of multitier programming. Guarantees are typed placement/communication, not state invariants. — [ScalaLoci project](https://programming-group.com/projects/scala-loci); [group publications](https://programming-group.com/publications)

**Verified compilers for multi-party / choreographic programs (adjacent)**
- Kalas (ITP 2022, Pohjola, Gómez-Londoño, Shaker, Norrish): choreographic language with an end-to-end machine-checked compiler correctness proof built on CakeML/HOL4, down to machine code; choreographies are deadlock-free by construction. Not web/DB specific; no persistent state invariants. — [Kalas, Dagstuhl](https://drops.dagstuhl.de/opus/volltexte/2022/16736); [Gómez-Londoño & Åman Pohjola 2018](https://trustworthy.systems/publications/abstracts/GomezLondono_AmanPohjola_18.abstract); [Chalmers thesis record](https://research.chalmers.se/publication/535760)

### Inferences
- outcome-lang's client-checked-against-server and typed messages are in the Links/Ur/Web/Eliom tradition; its distinguishing points vs this family are (a) user-stated temporal/state invariants over persistent state, (b) a Rocq-proved codec and decision procedure, (c) properties proved on the server being imported by the client. No tierless language found combines these.
- UrFlow is the closest tierless precedent for "user states a property over DB state, compiler proves it statically," but it is limited to confidentiality/access policies and its prover is trusted, not verified.

### Gaps
- Did not find any tierless/multitier web language with a mechanized (Coq/Isabelle/Lean) compiler correctness proof. Absence not exhaustively confirmed.
- Did not retrieve the Hop.js 2016 paper or any "multitier calculus" mechanizations (e.g., possible Coq formalizations of ScalaLoci); not checked.

---

## 2. Verification of database-backed web applications

### Takeaway
There is a substantial line of *automated but unverified* static verification of DB-backed web apps: inductive invariant checking per action (Bocić & Bultan; Itzhaky et al.), bounded checking with Alloy (Rubicon, SPACE), equivalence (Mediator), and security-policy enforcement (UrFlow, STORM, LWeb, Jacqueline, IFDB, Blockaid, WebSSARI). The inductive per-action invariant approach (Bocić & Bultan, Itzhaky et al.) is conceptually closest to outcome-lang's `always` invariants, but works on extracted models of existing Rails/PHP code with unverified provers. Mechanized proofs appear only for information-flow cores (LWeb's noninterference in Liquid Haskell; STORM's verified reference implementation), not for general data invariants.

### Cited Findings
**Data-model invariants (functional correctness)**
- Bocić & Bultan, "Inductive Verification of Data Model Invariants for Web Applications" (ICSE 2014): exploits RESTful actions being atomic and executable in any order → check each action in isolation preserves user-stated invariants (inductive verification); extracts an Abstract Data Store model from Rails MVC; translates to first-order logic and uses an automated theorem prover; abstracts away basic-type attributes (no numeric reasoning). Found 4 previously unknown bugs in 3 open-source apps. Journal version ASE 2018 with Rosner. — [ASE 2018 PDF](https://sites.cs.ucsb.edu/~rosner/papers/DataModelInvariants-JASE2018.pdf); [eScholarship](https://escholarship.org/content/qt5db8j052/qt5db8j052.pdf); [UCSB news](https://cs.ucsb.edu/happenings/news/professor-tevfik-bultan-awarded-nsf-grant-software-verification)
- Itzhaky, Kotek, Rinetzky, Sagiv, Tamir, Veith, Zuleger, "On the Automated Verification of Web Applications with Embedded SQL" (ICDT 2017): identifies a *decidable* fragment of SQL that supports weakest-precondition construction; verification = maintain DB invariants + per-function contracts; case study translated PHP (Panda web-administrator) and found an error. Decidability is a paper result; tool not mechanized. — [Dagstuhl LIPIcs ICDT 2017](https://drops.dagstuhl.de/opus/volltexte/2017/7050); [arXiv 1610.02101](https://arxiv.org/pdf/1610.02101)
- Wang, Dillig, Lahiri, Cook, "Verifying Equivalence of Database-Driven Applications" (POPL 2018, tool Mediator): equivalence across schema changes via inductive bisimulation invariants over relational algebra with updates (must hold on empty DBs and be preserved by each pair of updates); invariants synthesized by monomial predicate abstraction; verified 20/21 benchmarks. — [arXiv 1710.07660](https://arxiv.org/pdf/1710.07660); [POPL'18 page](https://popl18.sigplan.org/details/POPL-2018-papers/52/Verifying-Equivalence-of-Database-Driven-Applications)
- Near & Jackson, "Rubicon: Bounded Verification of Web Applications" (FSE 2012): user specs in an RSpec-based embedded DSL; symbolic execution via the standard Ruby interpreter; verification conditions checked with the Alloy Analyzer (bounded); found an unknown security flaw in a widely used CRM. — [MIT DSpace](https://dspace.mit.edu/handle/1721.1/86919)
- Near & Jackson, SPACE (ICSE 2016): checks Rails apps' data exposures against a catalog of access-control patterns; user supplies only a type mapping; 50 Rails apps → 23 previously unknown bugs, 10 false positives; ≤64 s per app. Bounded/unverified. — [MIT DSpace](https://dspace.mit.edu/handle/1721.1/102281); [Morning Paper summary](https://blog.acolyer.org/2017/02/07/finding-security-bugs-in-web-applications-using-a-catalog-of-access-control-patterns/)

**Information-flow / access policy systems**
- STORM (Lehmann, Kunkel, Brown, Yang, Vazou, Polikarpova, Stefan, Jhala; OSDI 2021): MVC web framework; centrally declared row/column view/insert/update policies enforced at *compile time* via refinement types in a Security-Typed ORM (LiquidHaskell); claims <1% trusted code, no runtime cost; formally verified reference implementation on LIO. — [USENIX OSDI'21](https://usenix.org/conference/osdi21/presentation/lehmann); [paper PDF](https://cseweb.ucsd.edu/%7Edstefan/pubs/lehmann:2021:storm.pdf)
- LWeb (Parker, Vazou, Hicks; POPL 2019): LIO + Yesod; label-based dynamic per-table/per-row policies enforced *at runtime* during query processing; core calculus λLWeb noninterference proof mechanized in Liquid Haskell (first metatheoretic proof in LH); 2–21% overhead on BIBIFI contest site (40 tables). — [arXiv 1901.07665](https://arxiv.org/abs/1901.07665v1); [POPL'19 page](https://popl19.sigplan.org/details/POPL-2019-Research-Papers/38/LWeb-Information-Flow-Security-for-Multi-Tier-Web-Applications)
- Jeeves / Jacqueline (Yang et al.): policy-agnostic programming with faceted execution (noninterference proved on paper, PLAS 2013); Jacqueline is a Django-based framework with a faceted ORM over unmodified SQL DBs; runtime enforcement. (Venue as PLDI 2016 not confirmed in my results.) — [arXiv 1507.03513](https://arxiv.org/pdf/1507.03513.pdf); [Jean Yang thesis, DSpace](https://dspace.mit.edu/handle/1721.1/101468)
- IFDB (Schultz & Liskov, EuroSys 2013): DIFC in a modified PostgreSQL ("Query by Label"), handling transactions and integrity constraints without covert channels; runtime enforcement; ~1% throughput cost on TPC-C-based benchmark. — [MIT DSpace](https://dspace.mit.edu/handle/1721.1/90268)
- Blockaid (Zhang, Sheng, Chang, Panda, Sagiv, Shenker; OSDI 2022): SQL proxy; policy = DB views; per-request query compliance checked at *runtime* with SMT solvers, with decision caching; works with existing apps. — [USENIX OSDI'22](https://www.usenix.org/conference/osdi22/presentation/zhang); [arXiv 2205.06911](https://arxiv.org/pdf/2205.06911)
- WebSSARI (Huang et al., WWW 2004): lattice-based static information-flow analysis for PHP plus inserted runtime guards; 69 of 230 SourceForge projects vulnerable; static analysis removed 98.4% of potential runtime overhead. — [DOI 10.1145/988672.988679](https://www.doi.org/10.1145/988672.988679)

**Mechanized server verification (non-DB)**
- Verified HTTP key-value server (ITP 2021): C server speaking a subset of HTTP/1.1, verified in Coq with VST against an interaction-tree specification, including a verified string library. — [Dagstuhl LIPIcs ITP 2021](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.32)

### Inferences
- outcome-lang's `always R(x,...) => condition` checked per tick is essentially the inductive per-action invariant method of Bocić & Bultan / Itzhaky et al., but (a) applied to a language designed for it rather than to models extracted from Rails/PHP, (b) with a decision procedure whose soundness is mechanized, and (c) with inputs derived inside the verified core rather than abstracted. Itzhaky et al.'s "decidable SQL fragment + weakest preconditions" is the nearest analogue to "decidable fragment + decision procedure."
- Security-policy systems (UrFlow, STORM, LWeb, Blockaid) address confidentiality, which is outside outcome-lang's listed property classes; they are relevant only as precedents for "declarative property next to schema, checked by tool."

### Gaps
- No paper found titled "Verifying invariants of database-backed applications" by Wang/Dillig; the closest Dillig-group work is Mediator (equivalence). Did not search further Dillig works (e.g., schema migration synthesis).
- No Dafny-based web server found; Dafny's deployed AWS authorization engine is not a web app framework. — [Amazon Science PDF](https://assets.amazon.science/bb/40/22ac44f84f6d8eb625ac9666a00f/formally-verified-cloud-scale-authorization.pdf)
- Did not verify STORM's mechanization details (which proof assistant/what theorem) beyond the abstract.

---

## 3. Static checking of database integrity constraints by transactions

### Takeaway
The idea of statically proving that every transaction preserves declared integrity constraints dates to the 1980s (Sheard & Stemple, Boyer–Moore-style theorem proving) and was studied for decidability by Benedikt, Griffin & Libkin. This is direct conceptual prior art for outcome-lang's `always`/`key` checks; outcome-lang's novelty lies in the language setting (Datalog with ticks, web I/O) and the mechanized soundness of the decision procedure, not the core idea.

### Cited Findings
- Sheard & Stemple, "Automatic Verification of Database Transaction Safety," ACM TODS 14(3):322–368, 1989: database (schema, constraints, transactions) modeled as an abstract data type whose values are legal states; transaction safety = closure of the legal-state set; automated theorem proving (Boyer–Moore lineage, cf. their VLDB 1985 "Coping with Complexity in Automated Reasoning about Database Systems"). Description from secondary sources; TODS abstract not read. — [DOI 10.1145/68012.68014](https://www.doi.org/10.1145/68012.68014); [VLDB 1985 PDF](https://www.vldb.org/conf/1985/P426.PDF); [summary of related work](https://rmarcus.info/dbscholar/papers/705)
- Spelt & Balsters (1998) extended the approach to object-oriented databases, using a theorem prover to decide which constraints a transaction might violate. — [U. Twente PDF](https://ris.utwente.nl/ws/files/142982169/Spelt1998automatic.pdf)
- Benedikt, Griffin, Libkin, "Verifiable Properties of Database Transactions," PODS 1996 / Information and Computation 147(1):57–88, 1998 (studies which transaction properties are decidable; abstract not retrieved). — [Libkin publications](https://www.cs.toronto.edu/~libkin/publ.html); [DBLP listing via VLDB mirror](https://vldb.org/dblp/db/indices/a-tree/b/Benedikt:Michael.html)
- Later "database-driven systems" verification line seeks restricted but expressive classes with sound and complete fully automatic verification (e.g., recency-bounded verification). — [EDBT/ICDT keynote](https://www.math.spbu.ru/edbticdt/keynote.html); [arXiv 1604.03413](https://ar5iv.arxiv.org/html/1604.03413)

### Inferences
- outcome-lang's `key R(cols)` preservation and `always` invariants are integrity constraints in exactly this sense; a reviewer will expect citation of Sheard & Stemple and Benedikt et al. The "always next" (transition constraint relating new state to the tick that produced it) corresponds to dynamic/transition integrity constraints in this literature.

### Gaps
- Could not locate Qian's work on integrity-constraint verification / weakest preconditions for transactions via search; not cited.
- Did not find specific work on functional-dependency preservation by updates in my searches.
- No mechanized (proof-assistant-verified) checker for transaction safety found in this lineage.

---

## 4. Coordination / consistency analysis with user invariants

### Takeaway
A rich line of work takes *user-stated invariants* over replicated state and decides which operations need coordination (I-confluence, Indigo, CISE, Hamsaz, Soteria/Nair et al., LoRe). These use SMT/automated provers (unverified) except for CRDT convergence proofs mechanized in Isabelle (Gomes et al.). LoRe (2023–2024) is the closest modern analogue to outcome-lang's "server state replicated to clients with proved properties": a programming model and compiler that verifies developer-supplied safety invariants for local-first apps.

### Cited Findings
- Bailis et al., "Coordination Avoidance in Database Systems" (PVLDB 8(3), VLDB 2015): invariant confluence (I-confluence) is necessary and sufficient for coordination-free execution preserving application invariants; many real invariants are I-confluent; 25x TPC-C New-Order improvement on 200 servers. Analysis is by hand/classification, not a verified checker. — [arXiv 1402.2237](https://arxiv.org/pdf/1402.2237)
- Balegas et al., "Putting Consistency Back into Eventual Consistency" (EuroSys 2015), Indigo: "explicit consistency" preserving application-defined invariants; static analysis identifies unsafe concurrent operation pairs; programmer chooses violation-avoidance (reservations) or repair; Indigo middleware on a causally consistent store. — [paper PDF](https://www.dpss.inesc-id.pt/~rodrigo/indigo_eurosys15.pdf); [HAL](https://hal.archives-ouvertes.fr/hal-01248191); [project page](https://asc.di.fct.unl.pt/~nmp/indigo/indigo.html)
- Gotsman, Yang, Ferreira, Najafzadeh, Shapiro, "'Cause I'm Strong Enough: Reasoning about Consistency Choices in Distributed Systems" (POPL 2016): proof rule for invariant preservation under mixed consistency; CISE tool (PaPoC 2016, "Proving Weakly-Consistent Applications Correct") automates it with SMT. — [IMDEA publications](https://software.imdea.org/advent-project/publications.html); [Gotsman researchr profile](https://conf.researchr.org/profile/alexeygotsman)
- Houshmand & Lesani, "Hamsaz: Replication Coordination Analysis and Synthesis" (POPL 2019, PACMPL 3): from a sequential object + integrity properties, synthesizes a replicated object; sufficient condition "well-coordination"; set/relation solvers find conflicting and dependent operation pairs; coordination minimization reduced to graph optimization. Follow-up Hampa adds recency. — [POPL'19 page](https://popl19.sigplan.org/details/POPL-2019-Research-Papers/90/Hamsaz-Replication-Coordination-Analysis-and-Synthesis); [NSF PAR](https://par.nsf.gov/biblio/10211626); [Hampa, PMC](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7363281/)
- Nair, Petri, Shapiro, "Proving the Safety of Highly-Available Distributed Objects" (ESOP 2020): proof methodology for invariant preservation by state-based replicated objects including concurrency control; automated with Boogie (SMT). Related PaPoC 2019 "Invariant Safety for Distributed Applications" (tool Soteria). — [PMC full text](https://www.ncbi.nlm.nih.gov/pmc/articles/PMC7702238/); [arXiv 1903.02759](https://arxiv.org/abs/1903.02759)
- Gomes, Kleppmann, Mulligan, Beresford, "Verifying Strong Eventual Consistency in Distributed Systems" (OOPSLA 2017): Isabelle/HOL framework incl. a network model; first machine-checked SEC proofs for RGA, OR-Set, counter; AFP entry. Mechanized, but proves convergence, not application invariants. — [arXiv 1707.01747](https://arxiv.org/abs/1707.01747); [AFP CRDT](https://www.isa-afp.org/browser_info/current/AFP/CRDT/document.pdf)
- LoRe (Haas, Mogk, Yanakieva, Bieniusa, Mezini; ECOOP 2023; TOPLAS 46(1) 2024): programming model + compiler that automatically verifies developer-supplied safety properties for local-first apps, combining reactive data flow with static verification, inserting coordination only where needed; notes Indigo assumes invariants hold locally whereas LoRe checks this. Automated (SMT-backed per my understanding; prover unverified—not confirmed from text). — [arXiv 2304.07133](https://arxiv.org/abs/2304.07133); [ECOOP 2023, Dagstuhl](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ECOOP.2023.12)
- Katara (2022): synthesizes CRDTs from sequential types via verified lifting. — [arXiv 2205.12425](https://arxiv.org/pdf/2205.12425)
- Hydro / Dedalus lineage (outcome-lang's semantic ancestor): Dedalus programs compiled to Hydroflow (Rust dataflow); CALM theorem: monotonicity ⇔ coordination-free consistency; monotonicity of Datalog¬ components is undecidable so conservative tests are used; SIGMOD 2024 query-rewrite optimizations of Paxos/2PC argued correct by construction (local rewrites, not invariant proofs). — [SIGMOD 2024 paper](https://hydro.run/papers/david-sigmod-2024.pdf); [arXiv 2305.14614](https://arxiv.org/pdf/2305.14614); [Murat Demirbas commentary](https://muratbuffalo.blogspot.com/2024/06/optimizing-distributed-protocols-with.html)
- A work-in-progress Hydro PR claims a Lean 4 formalization of Flo/Hydro programs with a Paxos safety theorem (self-reported, unreviewed, unconfirmed merge status). — [hydro PR #3190](https://github.com/hydro-project/hydro/pull/3190)
- "Let It Flow" (2026, ACM DOI 10.1145/3808263): Lean 4 verified compilation passes for asynchronous dataflow (forward simulation, determinacy); not Hydro itself. — [arXiv 2608.05451](https://arxiv.org/pdf/2608.05451); [ACM DL](https://dl.acm.org/doi/10.1145/3808263)

### Inferences
- outcome-lang's "properties of shared state proved on the server imported by the client" is akin to LoRe/Indigo's invariant-carrying replicated state, but outcome-lang (as described) has a single authoritative server replicating to clients, sidestepping concurrent-update conflicts that are the main subject of this literature. Novelty here is narrower: proofs travel with replicated state, and the checker is verified.
- Within the Dedalus/Hydro lineage, I found no published system that lets users state invariants and proves them with a mechanized decision procedure; the Lean work around Hydro is WIP or targets compiler passes. This is a likely gap outcome-lang fills, but should be re-checked close to publication since activity is ongoing (2025–2026).

### Gaps
- Did not retrieve CISE/Hamsaz/LoRe full texts; whether any of their checkers are mechanized is unconfirmed (no evidence they are).
- Lasp (Meiklejohn & Van Roy) not searched.

---

## 5. Session types / typed client-server protocols and verified codecs

### Takeaway
Session-type toolchains for the web (STScript/RouST) give communication safety for TypeScript/WebSocket apps by code generation from protocols, with paper (not mechanized) metatheory. Verified codecs exist (Narcissus in Coq, EverParse in F*) for binary formats, proving decode∘encode inverse properties — direct precedent for outcome-lang's Rocq-proved message codec. Mechanized session/choreography results exist (Kalas; a 2026 Rocq-verified liveness characterization for multiparty protocols) but not combined with database state invariants.

### Cited Findings
- STScript (Miu, Ferreira, Yoshida, Zhou; CC 2021): generates TypeScript APIs for WebSocket apps (React client, Node server) from routed multiparty session types (RouST), where browser-to-browser communication is routed through the server; claims communication safety for apps using the generated APIs. Not mechanized as far as found. — [arXiv 2101.04622](https://arxiv.org/abs/2101.04622v1); [STScript tool page](https://mrg.cs.ox.ac.uk/tools/stscript/); [CC 2021 page](https://conf.researchr.org/details/CC-2021/cc-research-papers/13/Communication-Safe-Web-Programming-in-TypeScript-with-Routed-Multiparty-Session-Types)
- Recent session-type work appearing in results (titles only, not read): "Multiparty Session Typing, Embedded" (arXiv 2501.17741); "NEST: Network Enforced Session Types" (arXiv 2604.21795); "Top-down = Bottom-up: Sound and Complete Characterisations of Liveness by Multiparty Global Protocols" (arXiv 2607.21489, reported in search summary as Rocq-verified liveness); "Speak Now: Safe Actor Programming with Multiparty Session Types" (arXiv 2602.24054). — [2501.17741](https://arxiv.org/pdf/2501.17741); [2604.21795](https://arxiv.org/pdf/2604.21795); [2607.21489](https://arxiv.org/pdf/2607.21489); [2602.24054](https://arxiv.org/pdf/2602.24054)
- Narcissus (Delaware, Suriyakarn, Pit-Claudel, Ye, Chlipala; ICFP 2019): Coq framework deriving encoders and decoders from one format specification, proven inverses with machine-checked proofs; used for a network stack in MirageOS. — [Narcissus page](https://www.cs.purdue.edu/homes/bendy/Narcissus/index.html)
- EverParse (Microsoft Research; USENIX Security 2019): LowParse verified combinators in F* + QuackyDucky compiler from RFC-style DSL; verified memory safety, parse inverse of serialize, non-malleability; used for TLS 1.0–1.3 in miTLS, Bitcoin, ASN.1 DER. — [MSR EverParse](https://www.microsoft.com/en-us/research/publication/everparse/)

### Inferences
- outcome-lang's codec proof is well-precedented (Narcissus is also Coq/Rocq); the combination of a verified codec with typed tierless messages and server-to-client imported invariants appears not to have a single precedent in what I found.

### Gaps
- Did not find "session types in TypeScript" beyond STScript (e.g., other TS session-type libraries) or Links' own session-typed channels (Links does have session types in later work, not searched here).
- Did not verify the Rocq claim for arXiv 2607.21489 from the paper itself.

---

## 6. Static proofs that every request gets a response (request/response liveness)

### Takeaway
Mechanized "every request eventually gets a reply" liveness exists for specific distributed systems (IronFleet, Dafny + TLA-style reasoning), and session/choreography types guarantee progress/deadlock freedom for protocol-conforming code. I found no web framework or language that lets the programmer state "request rid is answered by response rid" and discharges it automatically as a compile-time check; outcome-lang's `answers ... by ...` appears novel as a user-level, automatically decided property in a web language, though the underlying notion is standard.

### Cited Findings
- IronFleet (Hawblitzel et al., SOSP 2015 / CACM 2017): defines liveness as "the system eventually performs a useful action, for example, that it responds to each client request"; claims first mechanical verification of liveness for a practical protocol and implementation (Paxos RSM library IronRSL, sharded KV store IronKV) via TLA-style refinement + Hoare logic in Dafny; client was unverified C#. Manual proof effort, not automatic. — [MSR IronFleet](https://www.microsoft.com/en-us/research/publication/ironfleet-proving-practical-distributed-systems-correct/); [CACM version](https://cacm.acm.org/magazines/2017/7/218876-ironfleet/abstract); [Morning Paper summary](https://blog.acolyer.org/2015/10/15/ironfleet-proving-practical-distributed-systems-correc/)
- Kalas / choreographies: deadlock freedom by construction, preserved to machine code (HOL4/CakeML). — [Kalas](https://drops.dagstuhl.de/opus/volltexte/2022/16736)
- Session-type liveness characterizations (2026 arXiv, see §5). — [arXiv 2607.21489](https://arxiv.org/pdf/2607.21489)
- Verified HTTP KV server in Coq/VST with interaction trees specifies server behavior on HTTP requests (search summary did not confirm an explicit "every request answered" theorem). — [ITP 2021](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2021.32)

### Inferences
- In outcome-lang's tick model, "answered" is likely a within-tick or bounded-tick totality property (closer to a safety/totality check over rules than to unbounded liveness), which is why it can be decided automatically, unlike IronFleet's manual liveness proofs. Worth stating this distinction explicitly in a novelty claim.

### Gaps
- No source found for a web framework with a static "every HTTP request is answered" check (e.g., typestate/linear response handles in web frameworks were not searched); absence of evidence, not evidence of absence.
