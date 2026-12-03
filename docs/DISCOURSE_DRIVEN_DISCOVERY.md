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
