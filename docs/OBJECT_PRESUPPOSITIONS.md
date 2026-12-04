# Native object construction and presuppositions

This extends the existing declaration application engine from proof-valued
to object-valued results. The interface provides an exact declaration, an
expected type and ordered explicit local object arguments. The native
dependent telescope identifies proof binders and implicit/instance binders.
Omitted proof arguments are syntheticOpaque metavariables, never silently
filled by tactic search. Lean unifies the result type and synthesizes
instances, then the instantiated missing proof types are reported with
candidate local proof slots. Distinct same-type evidence remains distinct.
A blocked request has no checked judgment and introduces no object into
the context. Explicitly supplied proof arguments are checked by the same
builder and exact local identity is retained. All existing proof-mode
calls still require proposition-valued results by default.

## Engineering precedents

- [Naproche, SAD.Core.Check](https://github.com/naproche/naproche/blob/master/src/SAD/Core/Check.hs):
  fillDef traverses formulas, findDef obtains instantiated guards and
  definitional evidence, and testDef checks the guards. Verify.hs invokes
  fillDef before generating the proof task. Reuse the separation of
  well-definedness and assertion checking, not the first-order prover.
- [Lean 4.19 GetElem](https://github.com/leanprover/lean4/blob/v4.19.0/src/Init/GetElem.lean#L62-L75):
  the validity predicate is an outParam of the typeclass, and getElem
  explicitly takes a proof of valid xs i. The normal notation invokes
  get_elem_tactic; our adapter deliberately uses the declaration directly
  so no tactic silently fills the missing mathematical condition.
- [Lean 4.19 RCases](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/Tactic/RCases.lean):
  RCasesPatt and case elimination are relevant for the next scoped
  witness-introduction operation; this PR does not implement it.
- Cramer, Kühlwein, Schröder, Presupposition Projection and Accommodation
  in Mathematical Texts (2010): https://icr.uni.lu/mcramer/downloads/konvens10.pdf
  Mathematical presuppositions need justification, not global assumptions.
- Mizar definitions and their automatically generated existence and
  uniqueness conditions: https://pmc.ncbi.nlm.nih.gov/articles/PMC7924646/
  Definite descriptions may require different conditions from indefinite
  witness selection. Do not impose uniqueness for arbitrary witnesses.
- Informath: https://github.com/GrammaticalFramework/informath
  Separate surface lexical realizations and hidden arguments from typing.

## Acceptance

The controlled request Fin.mk | Fin n | i | ? should produce i < n
without adding a theorem-specific condition rule. The natural indexing
realization 取 $xs[i]$：$Nat$。 only identifies GetElem.getElem and the
two operands. The instantiated typeclass, not the browser, determines
the validity predicate (e.g. i < xs.size for arrays). The regression
checks both with duplicate valid local proofs, a wrong proof type, and a
context without a bound. A selected local proof occurrence is verified
in the returned native expression. No proof search, imported external
code, arbitrary term argument elaboration, automatic declaration choice,
definite description parser, witness elimination or context mutation
is implemented here. This is the first bounded object-valued extension
of the native application service, not a general presupposition resolver.

CI is required before merging. The expected type uses a bounded Lean
type-expression input, not unrestricted natural language. Object and
proof operands currently use exact local names; unrecognized or ambiguous
names fail. Typeclass synthesis failures may still be reported as native
errors rather than persistent obligations. The output is local evidence,
not a new theorem declaration or committed document edit.
