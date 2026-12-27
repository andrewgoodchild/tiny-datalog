# References

Every work the lessons cite, by the lesson that cites it. Full titles
are given where they are canonical; where memory of an exact title is
less than certain, the entry is descriptive (author, year, venue,
result) — a citation is the one kind of claim this repository's
transcript checker cannot verify, so these err on the side of what can
be defended.

## Lesson 0 — history

- J. A. Robinson, *A Machine-Oriented Logic Based on the Resolution
  Principle*, JACM 1965.
- M. van Emden and R. Kowalski, *The Semantics of Predicate Logic as a
  Programming Language*, JACM 1976 — the least-model semantics.
- H. Gallaire and J. Minker (eds.), *Logic and Data Bases*, Plenum
  1978 — the workshop volume that convened the field.
- D. Maier, D. S. Warren and colleagues, *Datalog: Concepts, History,
  and Outlook*, 2018 (in *Declarative Logic Programming*, ACM Books) —
  the retrospective by the people who lived it.
- Whaley and Lam's bddbddb (2004) and Bravenboer and Smaragdakis's
  Doop (OOPSLA 2009) — the program-analysis line; descriptive.
- The CALM theorem: Hellerstein and Alvaro's line of work on
  consistency as logical monotonicity; descriptive.

## Lesson 0 — dialects

- B. Jordan, B. Scholz and P. Subotić, *Soufflé: On Synthesis of
  Program Analyzers*, CAV 2016 — and the Soufflé documentation for
  the syntax quoted.
- The Datomic query and rules documentation; XTDB and DataScript
  follow the same syntax. Descriptive.
- Google's Mangle (github.com/google/mangle) and Logica
  (github.com/EvgSkv/logica, logica.dev): the syntax and the
  `@Recursive` depth annotation are as their repositories show them in
  2026. Descriptive.

## Lesson 2 — fixpoints

- B. Knaster and A. Tarski — the fixpoint theorem the lesson names;
  Tarski's general lattice form is *A Lattice-Theoretical Fixpoint
  Theorem and its Applications*, Pacific J. Math. 1955.

## Lesson 4 — closed and open worlds

- R. Reiter, *On Closed World Data Bases*, in Gallaire and Minker
  1978 — the CWA, named in the field's founding volume.

## Lesson 5 — stable models

- M. Gelfond and V. Lifschitz, *The Stable Model Semantics for Logic
  Programming*, ICLP/SLP 1988.
- A. Van Gelder, K. Ross and J. Schlipf, *The Well-Founded Semantics
  for General Logic Programs*, JACM 1991.
- B. Russell — the 1902 letter to Frege and the barber are standard
  history; any edition of *From Frege to Gödel* (van Heijenoort)
  carries the primary documents.
- K. L. Clark, *Negation as Failure*, in *Logic and Data Bases*,
  Plenum 1978 — the completion, whose models are the supported ones.
- F. Lin and Y. Zhao, *ASSAT: Computing Answer Sets of a Logic Program
  by SAT Solvers*, Artificial Intelligence 157, 2004 — the completion
  plus loop formulas added as the SAT solver's proposals fail; the
  search `--models` runs.
- F. Fages, *Consistency of Clark's Completion and Existence of Stable
  Models*, Methods of Logic in Computer Science 1, 1994 — without
  recursion through positive literals, supported and stable coincide.
- M. Gebser, B. Kaufmann, A. Neumann and T. Schaub, *Conflict-Driven
  Answer Set Solving*, IJCAI 2007 — clasp, the solver inside clingo.
- T. Soininen and I. Niemelä, 1998 — answer set programming applied to
  product configuration; descriptive.
- D. Abels, J. Jordi, M. Ostrowski, T. Schaub, A. Toletti and
  P. Wanko, *Train Scheduling with Hybrid Answer Set Programming*,
  arXiv 2003.08598.

## Lesson 7 — magic sets and joins

- F. Bancilhon, D. Maier, Y. Sagiv and J. Ullman, *Magic Sets and
  Other Strange Ways to Implement Logic Programs*, PODS 1986.
- A. Atserias, M. Grohe and D. Marx — the AGM bound on join output
  size, FOCS 2008 (journal version SICOMP 2013).
- T. Veldhuizen, *Leapfrog Triejoin: A Simple, Worst-Case Optimal Join
  Algorithm*, ICDT 2014.

## Lesson 8 — semirings and provenance

- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings*,
  PODS 2007.
- M. Abo Khamis, H. Ngo, D. Suciu and colleagues — the Datalog°
  convergence line, 2022 onward; descriptive.
- H. S. Vandiver, 1934, Bull. AMS — the note on algebra without
  additive cancellation usually credited with the word "semiring".

## Lesson 9 — probabilistic

- A. Viterbi, *Error Bounds for Convolutional Codes and an
  Asymptotically Optimum Decoding Algorithm*, IEEE Trans. Information
  Theory 1967.
- Scallop — differentiable Datalog over provenance semirings, PLDI
  2023; descriptive.

## Lesson 10 — incremental maintenance

- A. Gupta, I. S. Mumick and V. S. Subrahmanian, *Maintaining Views
  Incrementally*, SIGMOD 1993 — DRed.
- B. Motik, Y. Nenov, R. Piro and I. Horrocks, *Incremental Update of
  Datalog Materialisation: the Backward/Forward Algorithm*, AAAI 2015.
- M. Budiu, T. Chajed, F. McSherry, L. Ryzhyk and V. Tannen, *DBSP:
  Automatic Incremental View Maintenance for Rich Query Languages*,
  VLDB 2023.

## Lesson 11 — Horn clauses

- A. Horn, *On Sentences Which are True of Direct Unions of Algebras*,
  J. Symbolic Logic 1951.

## Lesson 12 — description logics

- R. Brachman, 1977 — the Harvard dissertation on structured
  inheritance networks that became KL-ONE; descriptive.
- R. Brachman and J. Schmolze, *An Overview of the KL-ONE Knowledge
  Representation System*, Cognitive Science 1985.
- R. Brachman and H. Levesque, *The Tractability of Subsumption in
  Frame-Based Description Languages*, AAAI 1984.
- M. Schmidt-Schauß, *Subsumption in KL-ONE is Undecidable*, KR 1989.
- F. Baader, *Terminological Cycles in a Description Logic with
  Existential Restrictions*, IJCAI 2003.
- F. Baader, S. Brandt and C. Lutz, *Pushing the EL Envelope*,
  IJCAI 2005.
- F. Baader, C. Lutz and B. Suntisrivaraporn, *CEL — A Polynomial-time
  Reasoner for Life Science Ontologies*, IJCAR 2006 — EL⁺, which is EL
  with role hierarchies and chains.
- SNOMED International, *SNOMED CT Logical Profile Specification*
  (docs.snomed.org) — which parts of OWL 2 EL it uses.
- T. Gruber, *A Translation Approach to Portable Ontology
  Specifications*, Knowledge Acquisition 1993 — "an explicit
  specification of a conceptualization".

## Lesson 13 — aggregation and lattices

- Flix (Madsen, Yee and Lhoták, PLDI 2016) extends Datalog with
  user-defined lattices; Datafun and IncA are kindred designs;
  descriptive. DRedL is the incremental-lattice-maintenance line;
  descriptive.

## Lesson 14 — arithmetic

- Constrained Horn clauses as the verification interface: the CHC-COMP
  competition and Z3's Spacer engine; descriptive.

## Lesson 15 — tabling

- H. Tamaki and T. Sato, *OLD Resolution with Tabulation*, ICLP 1986 —
  tabling for positive programs.
- L. Vieille, *Recursive Axioms in Deductive Databases: The
  Query/Subquery Approach*, Expert Database Systems 1986 — QSQ, the
  family `tabling.py`'s iterative QSQR belongs to.
- W. Chen and D. S. Warren, *Tabled Evaluation with Delaying for
  General Logic Programs*, JACM 43(1), 1996 — SLG resolution: suspend,
  complete, delay; the well-founded semantics top-down. XSB Prolog is
  its implementation, and `slg.py` a lesson-sized one.

## Lesson 16 — containment and views

- A. Chandra and P. Merlin, *Optimal Implementation of Conjunctive
  Queries in Relational Data Bases*, STOC 1977.
- O. Shmueli — undecidability of containment and equivalence for
  recursive Datalog; FOCS 1987, with the journal treatment in
  J. Logic Programming 1993.
- A. Halevy, *Answering Queries Using Views: A Survey*, VLDB
  Journal 2001.

## Lesson 17 — integrity constraints and warnings

- J.-M. Nicolas, *Logic for Improving Integrity Checking in Relational
  Data Bases*, Acta Informatica 18, 1982 — integrity constraints as
  logical formulas checked against a database.
- The answer-set programming reading of `:- body.`, which discards
  models instead of reporting them: the clingo (Potassco) documentation.
  Descriptive.
- Synalog (github.com/SynaLinks/synalog), a Rust rewrite of Logica: its
  `@Assert` statements, checked by searching the data for
  counterexamples, and its "a check, not a proof" warning, as its
  documentation shows them in 2026. Descriptive.

## Lesson 18 — rules with exceptions

- D. Nute, *Defeasible Logic*, in D. Gabbay, C. Hogger and J. Robinson
  (eds), Handbook of Logic in Artificial Intelligence and Logic
  Programming, Vol. 3, pp. 353–395, Oxford University Press, 1994.
- G. Antoniou, D. Billington, G. Governatori and M. J. Maher,
  *Representation Results for Defeasible Logic*, ACM TOCL 2(2):255–287,
  2001 (arXiv cs/0003082) — the proof conditions `defeasible.py`
  transcribes, and the six outcome classes its tests check.
- M. J. Maher and G. Governatori, *A Semantic Decomposition of
  Defeasible Logics*, AAAI 1999 — the Kunen-semantics
  characterisation, and well-founded defeasible logic.
- G. Antoniou, D. Billington, G. Governatori and M. J. Maher,
  *Embedding Defeasible Logic into Logic Programming*, TPLP 6(6), 2006
  (arXiv cs/0511055).
- M. J. Maher, *Propositional Defeasible Logic has Linear Complexity*,
  TPLP 1(6):691–711, 2001 (arXiv cs/0405090).
- M. J. Maher, *Relative Expressiveness of Defeasible Logics*, TPLP
  12(4–5):793–810, 2012 (arXiv 1210.1785) — the ambiguity-propagating
  conditions and the example in `programs/ambiguity.dfl`.
- H.-P. Lam and G. Governatori, *The Making of SPINdle*, RuleML 2009,
  LNCS 5858, pp. 315–322 — the reasoner whose syntax the lesson uses.
- M. J. Maher, A. Rock, G. Antoniou, D. Billington and T. Miller,
  *Efficient Defeasible Reasoning Systems*, Int. J. on AI Tools
  10(4):483–501, 2001 — Delores and Deimos.
- A. J. García and G. R. Simari, *Defeasible Logic Programming: An
  Argumentative Approach*, TPLP 4(1–2):95–138, 2004 — DeLP, the
  argumentation-based neighbour.

## Lesson 19 — the neighbours

- M. Kifer and G. Lausen, *F-Logic: A Higher-Order Language for
  Reasoning about Objects, Inheritance, and Scheme*, SIGMOD 1989;
  the full treatment is Kifer, Lausen and Wu, JACM 1995.
- M. Arntzenius and N. Krishnaswami, *Datafun: a Functional Datalog*,
  ICFP 2016.
- E. F. Codd's proposal to split NULL into applicable-but-unknown and
  inapplicable marks appears in *The Relational Model for Database
  Management: Version 2*, 1990; descriptive.
- S. Eilenberg and S. Mac Lane, *General Theory of Natural
  Equivalences*, Trans. AMS 1945.
- D. Spivak, *Functorial Data Migration*, Information and
  Computation 2012; with R. Wisnesky, the CQL line of work;
  descriptive.
- P. Carbonnelle, *pyDatalog* (software, LGPL), 2012–;
  https://pydatalog.readthedocs.io — descriptive.

## Lesson 20 — authorization

- R. Pang et al., *Zanzibar: Google's Consistent, Global Authorization
  System*, USENIX ATC 2019 — relation tuples, Expand, and the Leopard
  indexing service.
- J. DeTreville, *Binder, a Logic-Based Security Language*, IEEE
  Symposium on Security and Privacy, 2002.
- M. Y. Becker, C. Fournet and A. D. Gordon, *SecPAL: Design and
  Semantics of a Decentralized Authorization Language*, Journal of
  Computer Security 18(4), 2010.
- N. Li and J. C. Mitchell, *Datalog with Constraints: A Foundation for
  Trust Management Languages*, PADL 2003 — the RT family's
  semantics.
- Biscuit, the authorization token format from Clever Cloud
  (biscuitsec.org), and Oso's Polar language; Cedar, the AWS policy
  language. Descriptive: the claims made are about their documented
  design, not about any paper.

## Lesson 21 — program analysis

- M. Bravenboer and Y. Smaragdakis, *Strictly Declarative
  Specification of Sophisticated Points-to Analyses*, OOPSLA 2009 —
  Doop.
- J. Whaley and M. S. Lam, *Cloning-Based Context-Sensitive Pointer
  Alias Analysis Using Binary Decision Diagrams*, PLDI 2004 —
  bddbddb.
- Y. Smaragdakis, M. Bravenboer and O. Lhoták, *Pick Your Contexts
  Well: Understanding Object-Sensitivity*, POPL 2011.
- L. O. Andersen, *Program Analysis and Specialization for the C
  Programming Language*, PhD thesis, DIKU, 1994 — the inclusion-based
  points-to analysis the lesson's rules descend from.
- B. Jordan, B. Scholz and P. Subotić, *Soufflé: On Synthesis of
  Program Analyzers*, CAV 2016.
- GitHub's CodeQL documentation, for extraction into a database and
  path queries. Descriptive.

## Lesson 22 — knowledge graphs and the chase

- W3C, *RDF 1.1 Semantics* (2014) — the rdfs1–rdfs13 entailment rules.
- W3C, *OWL 2 Web Ontology Language Profiles* (2009; second edition
  2012) — EL, QL and RL, and the RL rule tables.
- W3C, *Shapes Constraint Language (SHACL)* (2017).
- D. Maier, A. O. Mendelzon and Y. Sagiv, *Testing Implications of
  Data Dependencies*, ACM TODS 4(4), 1979 — the chase.
- D. S. Johnson and A. Klug, *Testing Containment of Conjunctive
  Queries under Functional and Inclusion Dependencies*, JCSS 28(1),
  1984.
- R. Fagin, P. G. Kolaitis, R. J. Miller and L. Popa, *Data Exchange:
  Semantics and Query Answering*, Theoretical Computer Science 336(1),
  2005 — weak acyclicity.
- A. Deutsch, A. Nash and J. Remmel, *The Chase Revisited*, PODS 2008
  — chase termination.
- A. Calì, G. Gottlob and T. Lukasiewicz, *A General Datalog-Based
  Framework for Tractable Query Answering over Ontologies*, PODS 2009
  (journal version, Journal of Web Semantics 2012) — Datalog±.
- L. Bellomarini, E. Sallinger and G. Gottlob, *The Vadalog System:
  Datalog-based Reasoning for Knowledge Graphs*, PVLDB 11(9), 2018.
- B. Motik, Y. Nenov, R. Piro and I. Horrocks, *Handling owl:sameAs via
  Rewriting*, AAAI 2015.
- Y. Zhang, Y. R. Wang, O. Flatt, D. Cao, P. Zucker, E. Rosenthal,
  Z. Tatlock and M. Willsey, *Better Together: Unifying Datalog and
  Equality Saturation*, PLDI 2023 — egglog.
- R. E. Tarjan, *Efficiency of a Good but Not Linear Set Union
  Algorithm*, JACM 22(2), 1975 — union-find's near-constant bound.

## Lesson 23 — time

- J. F. Allen, *Maintaining Knowledge about Temporal Intervals*, CACM
  26(11), 1983 — the thirteen interval relations.
- R. T. Snodgrass, *Developing Time-Oriented Database Applications in
  SQL*, Morgan Kaufmann 2000 — valid time, transaction time, and
  bitemporal tables in practice.
- K. Kulkarni and J.-E. Michels, *Temporal Features in SQL:2011*, ACM
  SIGMOD Record 41(3), 2012 — system-versioned tables and application-
  time periods.
- The Datomic documentation on `as-of` and history databases.
  Descriptive.

## Lesson 24 — memory

- Lemmalog (github.com/JordyZomer/lemmalog), a Datalog engine for
  language-model agent memory: its thesis, its scoped recompute, and
  its LongMemEval and LoCoMo results with the run-to-run variance its
  authors report, as its README shows them in 2026. Self-reported
  measurements; descriptive.
- Synalog (github.com/SynaLinks/synalog): the semantic layer compiled
  to SQL, the verifier, and quoted values in reports, as its
  documentation shows them in 2026. Descriptive.
- LongMemEval (Wu and colleagues, 2024) and LoCoMo (Maharana and
  colleagues, ACL 2024), the long-conversation memory benchmarks those
  results use; descriptive.
- The Agent Skills format (agentskills.io), which
  `skills/tiny-datalog/SKILL.md` follows. Descriptive.

## Lesson 25 — finding rules: FOIL

- J. R. Quinlan, *Learning Logical Definitions from Relations*,
  Machine Learning 5, 1990 — FOIL: the covering loop, information
  gain over bindings, and the ordering that keeps learned recursion
  terminating.
- G. D. Plotkin, *A Note on Inductive Generalization*, Machine
  Intelligence 5, 1970 — θ-subsumption and least general
  generalisation.
- S. Muggleton, *Inductive Logic Programming*, New Generation
  Computing 8, 1991 — the paper that named the field.
- S. Muggleton, *Inverse Entailment and Progol*, New Generation
  Computing 13, 1995 — the most specific clause for one example, and
  search above it. Aleph is A. Srinivasan's later system in the same
  line; descriptive.
- L. Galárraga, C. Teflioudi, K. Hose and F. Suchanek, *AMIE:
  Association Rule Mining under Incomplete Evidence in Ontological
  Knowledge Bases*, WWW 2013 — rule mining under the open-world
  assumption, and the partial-completeness confidence measure.

## Lesson 26 — finding rules by selection

- M. Raghothaman, J. Mendelson, D. Zhao, M. Naik and B. Scholz,
  *Provenance-Guided Synthesis of Datalog Programs*, POPL 2020 —
  ProSynth: rule selection by a SAT solver, with why and why-not
  provenance as the constraints. The lesson's loop follows its outline;
  the details here (provenance by a tagged semiring, why-not by growing
  the failing rule set in halves) are this repository's reading of it,
  made to fit one file.
- A. Solar-Lezama, L. Tancau, R. Bodík, S. Seshia and V. Saraswat,
  *Combinatorial Sketching for Finite Programs*, ASPLOS 2006 —
  counterexample-guided inductive synthesis.
- M. Davis, G. Logemann and D. Loveland, *A Machine Program for
  Theorem-Proving*, CACM 5(7), 1962 — DPLL.
- R. Nieuwenhuis, A. Oliveras and C. Tinelli, *Solving SAT and SAT
  Modulo Theories: From an Abstract Davis–Putnam–Logemann–Loveland
  Procedure to DPLL(T)*, JACM 53(6), 2006 — a SAT solver paired with a
  theory solver that explains conflicts, the outline the lesson's loop
  shares.
- A. Zeller and R. Hildebrandt, *Simplifying and Isolating
  Failure-Inducing Input*, IEEE Transactions on Software Engineering
  28(2), 2002 — delta debugging.
- X. Si, W. Lee, R. Zhang, A. Albarghouthi, P. Koutris and M. Naik,
  *Syntax-Guided Synthesis of Datalog Programs*, ESEC/FSE 2018 —
  ALPS.
- X. Si, M. Raghothaman, K. Heo and M. Naik, *Synthesizing Datalog
  Programs Using Numerical Relaxation*, IJCAI 2019 — Difflog.
- A. Cropper and R. Morel, *Learning Programs by Learning from
  Failures*, Machine Learning 110, 2021 — Popper.
- Z. Li, J. Huang and M. Naik, *Scallop: A Language for Neurosymbolic
  Programming*, PLDI 2023.
- T. J. Green, G. Karvounarakis and V. Tannen, *Provenance Semirings*,
  PODS 2007 — cited under lesson 8, and the reason rule provenance is
  six lines.

## Lesson 27 — validating rules

- E. Y. Shapiro, *Algorithmic Program Debugging*, MIT Press 1983 (his
  1982 Yale thesis) — the wrong-answer and missing-answer algorithms,
  the oracle, and divide and query.
- J. W. Lloyd, *Declarative Error Diagnosis*, New Generation Computing
  5, 1987, and L. Naish's work on declarative debugging — the
  extension to programs with negation, where the two searches call
  each other. Descriptive.
- R. A. DeMillo, R. J. Lipton and F. G. Sayward, *Hints on Test Data
  Selection: Help for the Practicing Programmer*, IEEE Computer 11(4),
  1978 — mutation testing.
- T. A. Budd and D. Angluin, *Two Notions of Correctness and Their
  Relation to Testing*, Acta Informatica 18, 1982 — that equivalent
  mutants cannot be decided in general.
- A. K. Chandra and P. M. Merlin (1977), cited under lesson 16 — why
  they can be decided here.

## Lesson 28 — Datalog in a database

- A. Shaikhha, A. Herlihy and H. Ngo, *Compiling Linear Datalog to
  SQL for Program Analysis*, arXiv 2609.06301, 2026 (preprint) — DLSQL:
  linear programs as one recursive query, on DuckDB and Umbra among
  others.
- A. Shaikhha, A. Herlihy and H. Ngo, *Efficient Datalog Processing
  in Recursive SQL*, arXiv 2612.37274, 2026 (preprint) — SNaQL:
  non-linear and mutual recursion in one query, by tagging the delta
  and the full relation; the account of which SQL engines refuse a
  non-linear query and which answer it incompletely.
- Z. Fan, J. Zhu, Z. Zhang, A. Albarghouthi, P. Koutris and J. Patel,
  *Scaling-Up In-Memory Datalog Processing: Observations and
  Techniques*, PVLDB 12(6), 2019 (arXiv 1812.03975) — RecStep, the
  loop outside the database.
- H. Zhao, Z. Yu, S. Rao, S. Frisk, Z. Fan and P. Koutris, *FlowLog:
  Efficient and Extensible Datalog via Incrementality*, PVLDB 19(3),
  2025 (arXiv 2511.00865) — a plan for each rule kept apart from
  the control of the recursion, and the experiment with 91 join orders.
- P. Subotić, H. Jordan, L. Chang, A. Fekete and B. Scholz, *Automatic
  Index Selection for Large-Scale Datalog Computation*, PVLDB 12(2),
  2018 — how Soufflé chooses the fewest indexes that
  cover every lookup. Lesson 29 does the same in `indexes.py`.
- SQLite, *The WITH Clause* (sqlite.org/lang_with.html) and *Datatypes
  In SQLite* (sqlite.org/datatype3.html) — what a recursive query may
  contain, and what a declared type does to a comparison.
- *How DuckDB Runs Recursive CTEs Faster*, duckdb.org, 25 August 2026 —
  the frontier of a linear recursive query as semi-naive evaluation's
  delta.

## Lesson 29 — making it fast

- H. Q. Ngo, C. Ré and A. Rudra, *Skew Strikes Back: New Developments
  in the Theory of Join Algorithms*, SIGMOD Record 42(4), 2013 (arXiv
  1310.3314) — the triangle, the power of two choices, and Generic
  Join, the algorithm of `genericjoin.py`.
- A. Atserias, M. Grohe and D. Marx, and T. Veldhuizen, cited under
  lesson 7 — the bound, and Leapfrog Triejoin.
- Y. R. Wang, M. Willsey and D. Suciu, *Free Join: Unifying Worst-Case
  Optimal and Traditional Joins*, 2023 (arXiv 2301.10841) — when each
  kind of join wins, measured.
- M. Freitag, M. Bandle, T. Schmidt, A. Kemper and T. Neumann, *Adopting
  Worst-Case Optimal Joins in Relational Database Systems*, PVLDB
  13(11), 2020 — both kinds in one system, Umbra.
- M. Yannakakis, *Algorithms for Acyclic Database Schemes*, VLDB 1981 —
  why a query without cycles needs none of this.
- R. P. Dilworth, *A Decomposition Theorem for Partially Ordered Sets*,
  Annals of Mathematics 51(1), 1950 — the fewest chains.
- P. Subotić and colleagues, and *FlowLog*, cited under lesson 28 —
  index selection, and the experiment with 91 join orders.
- SQLite, *ANALYZE* (sqlite.org/lang_analyze.html) and *The SQLite Query
  Optimizer Overview* (sqlite.org/optoverview.html).

## Lesson 30 — keeping it right

- A. Gupta, I. S. Mumick and V. S. Subrahmanian, and B. Motik and
  colleagues, cited under lesson 10 — DRed, which also covers stratified
  negation, and Backward/Forward.
- D. Zhao, P. Subotić, M. Raghothaman and B. Scholz, *Towards Elastic
  Incrementalization for Datalog*, PPDP 2021 — each fact keeps its first
  round and its number of proofs in that round, the stored form of this
  lesson's test; and starting again when an update takes too long.
- P. Hu, B. Motik and I. Horrocks, *Optimised Maintenance of Datalog
  Materialisations*, AAAI 2018 (arXiv 1711.03987) — what the question
  "does anything still derive this?" costs, and counting to avoid it.
- J.-M. Nicolas, *Logic for Improving Integrity Checking in Relational
  Data Bases*, Acta Informatica 18, 1982 — check the change, not the
  database.
- J. W. Lloyd, E. A. Sonenberg and R. W. Topor, *Integrity Constraint
  Checking in Stratified Databases*, J. Logic Programming 4(4), 1987 —
  the same for derived predicates with negation.
- SQLite, *REPLACE* in *The ON CONFLICT Clause*
  (sqlite.org/lang_conflict.html) — when a replaced row fires no delete
  trigger.

## Proofs in Lean

The "Proving it" paragraphs link to [proofs/](../proofs/README.md). Work
that goes further:

- J. Tantow, L. Gerlach, S. Mennicke and M. Krötzsch, *Verifying Datalog
  Reasoning with Lean*, ITP 2025 — a checker, proved correct in Lean, for
  the results of a real Datalog engine.
- *A Shallow Embedding of Datalog in Lean*, 2026 (arXiv 2605.02113).
- *The Chase in Lean: Crafting a Formal Library for Existential Rule
  Research*, 2026 (arXiv 2604.22531) — for lesson 22.
- *LeanASP: An Executable and Cross-Checked Formalisation of the
  Stable-Model Semantics in Lean 4*, 2026 (arXiv 2612.15324) — for
  lesson 5.
- V. Benzaken, É. Contejean and S. Dumbrava, *Certifying Standard and
  Stratified Datalog Inference Engines in SSReflect*, ITP 2017 — the
  same questions as lessons 2 and 3, in Coq.

## Elsewhere

- W. Merrill and A. Sabharwal, *The Expressive Power of Transformers
  with Chain of Thought*, ICLR 2024 (arXiv 2310.07923) — cited in
  Lesson 0's discussion of what reasoning in tokens costs.
