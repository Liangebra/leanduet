# Contextual mathematical compiler: proposed kernel contract

Design proposal following #127, #134–#142 and #146–#149. This refines the
existing ARCHITECTURE.md rather than declaring a completed implementation.
Keep the two public language projections and one mathematical source of
truth. Do not implement a second Lean kernel or require an LLM.

**Scope correction after architectural review.** CwF and contextual type theory
are correctness guides, not implementation deliverables by themselves. Lean
owns expression representation, substitution, type inference, unification,
metavariable assignments and instance synthesis. LeanDuet owns discourse
occurrences, source/route correspondence, semantic constraints and persistent
obligations. Prefer native calls over parallel algorithms; a browser
projection is a cache/preview, not a second authority. Measure fewer
hand-authored theorem-specific rules and better conversion coverage on
unseen declarations; no claim of improvement based on a diagram or theorem count.

## Research and actual source audit

LeanDuet pins Lean v4.19.0. Inspect that version, not master:

* [Expr.lean, 1360–1436](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Expr.lean#L1360-L1436):
  locally nameless representation; replaceFVars is abstract followed by
  instantiateRev. Reuse native capture-avoiding operations.
* [MetavarContext.lean, 255–350](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/MetavarContext.lean#L255-L350):
  metavariable declaration carries lctx, type, depth, localInstances and kind;
  assignments and delayed assignments are context state, not stable IDs.
* [Meta/Basic.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean):
  forallTelescope, forallMetaTelescope, mkFreshExprMVar, withLocalDecl,
  withNewMCtxDepth, saveState, isDefEq. Snapshot the full relevant state
  for speculative alternatives, not just a Boolean success.
* [Meta/ExprDefEq.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/ExprDefEq.lean):
  checkAssignment, processAssignment, isDefEqProofIrrel. Scope-safe
  assignment and conversion are distinct from authorial proof identity.
* [Elab/App.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/App.lean):
  expected type propagation, implicit arguments and instance synthesis.
* [Elab/SyntheticMVars.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/SyntheticMVars.lean):
  postponed work and stuck metavariables are ordinary elaboration states.
* [Elab/InfoTree/Types.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/InfoTree/Types.lean):
  TermInfo has syntax, local context, expected type and expression;
  TacticInfo has before/after goals and metavariable contexts. Evidence,
  not a complete reconstruction of mathematical reasoning.

Lean4Lean, [TYPES 2025 paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol384-types2025/html/LIPIcs.TYPES.2025.2/LIPIcs.TYPES.2025.2.html),
publication branch [types2025](https://github.com/digama0/lean4lean/tree/types2025)
pins v4.23.0. Its Theory/VExpr.lean has six constructors, pure de Bruijn
variables, lifting, instantiation, and universe substitutions.
Theory/Typing/Basic.lean defines typed IsDefEq (including proof irrelevance)
and HasType. Theory/Typing/Lemmas.lean proves IsDefEq.weakN,
HasType.weakN, IsDefEq.instN, HasType.instN (with environment assumptions),
and HasType.instL. Verify/VLCtx.lean and Verify/Typing/Expr.lean define
VLocalDecl, VLCtx, TrExprS and TrExpr. The relation is a theoretical
interpretation, not a lossless source or proof-route codec.
Use the correspondence methodology; do not import the incompatible
typechecker as a runtime dependency. An optional isolated, version-matched
formalization experiment needs its own reproducibility and license review.

Mathematical and algorithmic sources:
- Dybjer, [Internal Type Theory](https://www.cse.chalmers.se/~peterd/papers/InternalTT.pdf):
  categories with families; context comprehension and substitution.
- Awodey, [Natural models of homotopy type theory](https://arxiv.org/abs/1406.3219):
  representable natural transformations of presheaves.
- Nanevski, Pfenning, Pientka, [Contextual Modal Type Theory](https://www.cs.cmu.edu/~fp/papers/cmtt05.pdf):
  contextual metavariables and explicit substitutions.
- Abel and Pientka, Higher-order dynamic pattern unification for dependent
  types and records (TLCA 2011), and [Dunfield and Krishnaswami,
  Bidirectional Typing](https://research.cs.queensu.ca/home/jana/papers/bidir-survey/).
- de Moura et al., [Elaboration in Dependent Type Theory](https://arxiv.org/abs/1505.04324):
  historical Lean design, not an exact specification of Lean 4.19.
- [Contract lenses](https://doi.org/10.1017/S0956796823000059):
  conditional round-trip contracts for partial bidirectional updates.

## 1. Mathematical core

Index every judgment by a mathematical environment E (toolchain, imports,
declaration identity/version, relevant options, universe parameters).
Contexts are dependent telescopes, with explicit let values where present.
The core judgments are context formation, type formation, typed term,
and typed simultaneous substitution Delta -> Gamma. A context morphism
is a tuple of terms checked in telescope order, preserving let values.
Context extension has projection and generic variable. The extension
pair <sigma,a> is valid exactly when a has the pulled-back type.
For checked terms and substitutions establish identity, associativity,
composition and binder-lifting laws, plus compatibility with application.
CwF is the semantic design discipline; do not assume the existing shallow
Dependent.lean model proves these properties of the actual runtime.

Maintain three distinct equalities:
1. exact structural equality (including ordered proof occurrences),
2. alpha/identity-aligned structural equality (names may differ),
3. Lean definitional equality (including proof irrelevance).
Propositional equality is evidence, not any of the above. Check the
statement by native conversion, compare routes structurally. If exact
structure fails, do not label it exact merely because Lean accepts it.

## 2. One authority, two linked semantic projections

Retain the kernel-judgment codec as the initial checked representation;
normalize storage toward shared expression, context and occurrence tables.
A native Expr serialization is immutable and version-scoped. A context
slot is local to its judgment; stable document IDs are separate and only
persist across revisions after explicit reconciliation. Do not equate
FVarId, pretty names, or a path with a stable document ID.

The Proof IR is an occurrence graph over typed evidence, not a replacement
type system. A node contains contextRef, conclusionRef, evidenceRef or
obligationRef, ordered argument/child occurrences, scope edges, provenance
and a realization complement. Reuse only identical compatible contexts;
sharing storage must not merge two distinct proof occurrences.
Introduce, apply, local definition, cut/establish, eliminate/case,
witness, reference, opaque are generic structural roles, not a table
for each theorem. For each declaration retain its exact dependent
telescope, actual argument expressions, universe levels and original route.
Non-proof parameters are essential. Case and recursor recognition must
retain motives, branch contexts and the raw expression if abstraction fails.

Use a partial interpretation relation between proof graph and native
judgments. Recovery may retain opaque native complements; lowering must
native-check candidates. An opaque node is not a natural language success.
A checked theorem is not proof-route fidelity.

## 3. Open mathematical objects and constraint solving

Checked judgments cannot contain unresolved metavariables. Keep a
separate draft layer with contextual obligations:
  Hole(id, creationContext, expectedType, restrictions, origin)
  Occurrence(holeId, explicitContextSubstitution)
  Constraint(id, kind, scope, origin, participatingHoles)
Unknown type constraints may themselves refer to draft terms. Never
serialize Lean MVarId as a stable identity or mark a draft checked.
A fresh native session can rebuild compatible metavariables from this
representation. A failed or stale session does not erase the draft.

For a recognized declaration, create fresh universe and argument metavars
using its actual telescope in the selected target context. User-specified
arguments and premise occurrence IDs are rigid evidence. Infer object/type
parameters from expected conclusion and supplied premise types, solve
defeq using native Lean, synthesize required instances after constraints
permit it. An explicitly missing proof stays an obligation; no silent
proof search. Preserve alternatives with identical type but different
route. For new local definitions or binders extend the context explicitly.
Support both infer-conclusion and check-expected-conclusion modes.
Return candidate/blocked/invalid/budget-exhausted/stale, with residual
constraints and provenance; success is a complete native-checked candidate,
not a proof of completeness. Pattern unification motivates useful
restricted cases; do not promise general higher-order unification.
Use saveState/restoreState or isolated sessions and explicit budgets;
prevent circular references and new sorryAx, audit imported axioms,
verify finalized emitted declarations separately from Meta.check.

## 4. Language and bidirectional edit contracts

Shared typed realization relation R_E,Gamma connects semantic nodes and
concrete expressions. Grammar builds compositional candidate skeletons
and unresolved references; lexical aliases describe names/notation, not
theorem-specific inference algorithms. Recognition supplies constraints;
generation uses the same concepts, proof roles and scope. Keep language
specific surface grammar separate from mathematics. Native Lean syntax
uses its own elaborator. Preserve source span alignment, comments,
unrecognized prose, tactic syntax and implicit data as complements.
Never promise a global inverse. On supported unmodified views the
round-trip preserves source or exact route according to its contract.
On edits, retain unaffected complements and source identities, recheck
only impacted dependency closure; report ambiguity, unsupported material,
or changed route. A user choice is not automatically a proof.

## 5. Existing modules and migration

| Existing | Target role |
| --- | --- |
| Scoped.lean, Dependent.lean | mathematical specification and lemmas |
| Extract.lean, semantic-ir.mjs | authoritative native codec/validation |
| declaration-application.mjs, typed-concept.mjs | one typed solver service |
| recursive-proof-ir.mjs (#147) | proof occurrence graph bridge |
| proof-context-transport.mjs (#148–149) | one typed substitution API |
| natural-draft.mjs, proposition-constraints.mjs | draft producer, finite constraints; migrate away from duplicate semantic stores |
| expression-realizations.mjs | typed formula realization projection |
| typed-narrative.mjs, math-discourse.mjs, document-compiler.mjs | consumers/adapters; not independent proof semantics |
| semantic.py, server.py | native service boundary, revision-scoped sessions |

Phase 0: resolve CI failures and merge conflicts in #147–149 in dependency
order, with real integration tests. Do not build on unverified semantics.
Phase 1: repair the current implementation and use native replaceFVars as
the reference for substitution. Keep the existing codec; do not make a
new abstract storage format a prerequisite for language work. Test
both object-valued and proof-valued assignments, let preservation,
non-injective images, nested binders, composition, cross-revision rejection.
Phase 2: contextual obligations and a native bidirectional declaration
solver. First solve implicit and explicit object arguments; preserve
missing proof obligations; test ambiguity, dependent predicates and
instance constraints with snapshots and no proof search.
Phase 3: drive integration from end-to-end language cases; migrate the
controlled proof graphs incrementally to typed occurrences and holes.
Remove duplicate hardcoded rule engines only after feature parity. Add
formal laws where they resolve concrete conversion/identity problems,
not as an independent type theory research programme.
Phase 4: assertion-level recovery with term/InfoTree evidence, source
complements, shared compositional grammar, faithful edit transactions.
Phase 5: cache by environment/revision, batch and reuse contexts, persistent
Lean service if measurements warrant; real RH and verbatim Tychonoff cases.

Acceptance: inspect actual source and check native syntax/route/statement
separately. Adversarial fixtures include dependent witness, identical-type
proofs in different slots, same display name in separate scopes, beta
reduction vs exact structure, local definitions, higher-order pattern
constraints, stuck instances, open holes, unsupported recursors, and stale
edits. Full targets remain unmodified RH proof -> readable traditional
Chinese, and original Chinese textbook Tychonoff proof -> Lean, no AI
dependency. Controlled rewrites are intermediate tests, not those targets.
