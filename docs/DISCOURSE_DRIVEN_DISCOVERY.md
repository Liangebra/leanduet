# Discourse-driven declaration discovery: research and bounded implementation

This is a conversion-driven extension of #151, not a second typechecker.
A clause such as "s is compact" is parsed compositionally into a predicate
realization applied to a mathematical expression. An inference specifies
premise propositions and a conclusion, without naming a Lean theorem or
the local proof variables. The parser retains the entire source and
each clause span; it refuses unsupported wording rather than deleting it.

## Research
- Ranta, Type-Theoretical Grammar (1994), and Grammatical Framework (2004):
  https://academic.oup.com/book/53885
  https://doi.org/10.1017/S0956796803004738
  Separate shared abstract syntax from concrete languages; use type
  constraints to constrain candidate meanings.
- Ganesalingam, The Language of Mathematics (2013):
  https://doi.org/10.1007/978-3-642-37012-0
  Mathematical language mixes symbolic expressions and ordinary language.
- Kamp and Reyle's discourse representation theory and Cramer et al.'s
  mathematical proof-text adaptation in Naproche:
  https://plato.stanford.edu/entries/discourse-representation-theory/
  https://naproche.github.io/publications.html
  Distinguish discourse referents and their accessible contexts; local
  evidence for a proposition need not be uniquely determined.
- Ranta, Symbolic Informalization: Fluent, Productive, Multilingual (2026):
  https://arxiv.org/abs/2606.16893
  Informath separates reusable grammar, MathCore, symbol tables, and
  Dedukti. Read https://github.com/GrammaticalFramework/informath/blob/main/doc/informath-under-the-hood.md.
  Its generated Riemann example
  https://github.com/aarneranta/mathlib-informath/tree/main/examples/riemann
  uses a pinned original submission, a Lean exporter and generated symbol
  tables with manual overrides. Its README explicitly says this example
  covers statements and definitions, not proofs. The build script runs
  an exporter twice around symbol-table generation; useful precedent
  for environment-derived terminology, not a completed proof round trip.
- Loogle (https://loogle.lean-lang.org/) and Lean's native source:
  https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Tactic/LibrarySearch.lean
  The actual native index uses LazyDiscrTree and intentionally drops
  overly broad patterns (including generic Eq). Reuse candidate retrieval
  rather than solveByElim. Retrieval incompleteness is not falsehood.

## Implementation
The same parser handles a limited English/Chinese clause grammar and
formula clauses. Four predicate concepts have small data-only lexical
realizations (compact/open/closed/continuous); these are not theorem
rules. The native adapter elaborates all stated propositions, matches
premise types against accessible local evidence, retains different
same-typed local slots, retrieves candidate declarations by conclusion
type, and calls the existing declaration application engine on explicit
evidence assignments. It does not invoke tactic proof search or create
unmentioned proof premises. Object, universe and instance inference are
Lean's responsibility. The conclusion must match the selected proof
judgment; existing source replacement checking remains required.

This is bounded to one–three premise clauses, 16 combinations, 256
retrieved candidates, 96 attempts and six checked results; permutations
retain their source-clause order mapping. The original term is not an
input to candidate retrieval, only its local context and conclusion.
The editor does not silently select among valid routes. A locally checked
application is evidence for a possible interpretation, not an assertion
of authorial intent. The scope is an existing selected proof occurrence,
not arbitrary textbook documents. No cross-sentence reference resolution,
general natural-language parsing, proof synthesis, or unrestricted
bidirectional editing is claimed. Type checking does not establish
translation fidelity on its own.

Regression tests cover native conjunction with distinct same-typed
premise slots, missing local evidence, and Mathlib IsCompact.union and
IsCompact.inter_right without theorem names or inference-specific
templates. Unknown modifiers and disjunction are rejected. Await CI.
Next: extract predicate realization candidates from environment metadata
and reusable upstream symbol tables (check license and version first),
integrate discourse frames into the existing document compiler, add
context extension and reference resolution, and build a common
recognition/generation relation instead of additional ad hoc grammars.


## Ordered discourse extension (same PR, second research pass)

Ganesalingam's book is subscription-only; the public chapter abstracts
(Theoretical Framework, pp.39–85 and Typed Parsing, pp.157–173) support
adaptive unified text/symbol syntax and combined typing/parsing. The
2009 thesis URL could not be accessed. Do not claim full-book reading.
The full open paper by Cramer, Kühlwein and Schröder,
[Presupposition Projection and Accommodation in Mathematical Texts](https://icr.uni.lu/mcramer/downloads/konvens10.pdf),
especially sections 3–5, distinguishes ordered discourse conditions,
accessible referents and proof obligations; asserted information is
checked before it is available. Mathematical presuppositions can create
obligations rather than freely adding global assumptions. The paper
uses first-order provers and Skolemization; do not import those mechanisms
into a dependent Lean proof context. Existential witness introduction
requires native elimination and appropriate scope restrictions.

The implementation now parses a straight-line passage of up to three
inference sentences. Each continuation must explicitly refer once to
the immediately preceding conclusion, e.g. 上述结论 or the preceding
conclusion. The reference carries the antecedent's original source span.
The native service evaluates sequentially in a fixed existing local
context and feeds the preceding step's checked candidate expressions
into the existing declaration application builder as explicit proof
arguments. No intermediate proposition is added as an unproved hypothesis.
If a step has no candidate, stop and return incomplete; no final proof
is exported. All retained previous proof candidates may be reused,
subject to the existing search bounds, and the argument row keeps its
antecedent step and exact proof expression. This uses recursive proof
arguments from #147 rather than a new theorem-proving system.

Acceptance examples: compact union then intersection with a closed set,
and nested conjunction; the intermediate result does not exist as a local
hypothesis. Tests compare the actual composite native term and reject
a passage whose initial premise is not available. No new theorem rule
or predicate vocabulary is required. This remains a bounded reference
grammar, not general DRT, automatic presupposition repair, arbitrary
pronoun resolution, context introduction, or full textbook formalization.
The earlier description of single-sentence scope applies to the initial
implementation, not this extension. CI is required before acceptance.
