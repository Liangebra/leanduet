# Development checkpoint

Updated 2026-11-28 (UTC).

## Repository state

- `main` is at `126c1f64d888e9f5f570a9fd190a7f6dfde89586`, after PR #93.
- PR #88 (“Propagate open case obligations to later proofs”) merged as
  `5e255125244a812d4807ea3ad7ff9c18a53874b3`. Its exact-head Tests run
  `46176111545` passed, including a browser-generated sequential case term
  compiled by Lean.
- PR #91 (“Check dependent existential construction against Mathlib”) merged
  as `15d23bc38a4fa90d5d5aa072eb9769bf92c22901`. Tests run
  `46178002754` and pinned Mathlib run `46178002762` passed.
- PR #90 (“Add submodule addition to Mathlib language corpus”) merged as
  `549906a4aee3102ec1d5c459c82ca045cb09ed6b`. Tests run
  `46178134758` and pinned Mathlib run `46178134753` passed.
- PR #89 (“Preserve open-proof status across nested scopes”) merged as
  `e6f35dedb600ed438ca8693f3db038561b319bd6`. Its exact-head Tests run
  `46180052716` and pinned Mathlib run `46180052781` both passed. Full Tests
  included Node tests, latency/cold-result comparison, Python unit tests,
  Lean models, semantic/search/LSP/interpretation/IR integrations, browser
  smoke, static-browser checks, demo-tree generation and screenshot upload.
- PR #93 (“Centralize identity-based open proof propagation”) merged as
  `126c1f64d888e9f5f570a9fd190a7f6dfde89586`. Its exact-head full Tests run
  `46182728266` passed, including browser smoke, static-browser checks, and
  screenshot upload. No separate Mathlib workflow was triggered because this
  change only centralizes browser scope identity handling.
- The connector returned no post-merge status or workflow runs for the new main
  commit. The last independently confirmed Pages deployment is the earlier
  run `46173524065` after PR #86; that does not establish deployment of the
  current main head. Recheck Pages through a repository-wide Actions or
  deployment view when available.
- PR #22 was already merged and reviewed in the previous checkpoint. Its
  physical source-line mapping, residual-goal matching and local-object
  lifetime corrections remain part of the baseline.

## Proof scopes and open status

The browser evaluator represents child goals and disjunction arms as isolated
lexical scopes. Each local object has an identity distinct from its display
name; parent identities are inherited, sibling objects do not cross, and
child-local declarations are discharged at closure. A branch conclusion must
match its residual goal before the result returns to the parent. This is a
structural check in the supported formula grammar, not Lean definitional
equality.

PR #88 lets an open case result remain visible to later prose. Later proofs
carry a dependency on that result, and the incomplete branch, later branches
and continuation stay represented. PR #89 resolves inherited open bindings
against parent object identities before entering case or child-goal scopes.
Thus a nested binder that shadows an open parent's spelling does not inherit
the parent's status. PR #93 centralizes this resolution and child projection
in `proofScopeOpenIds` and `projectOpenProofBindings`, used by case, child-goal
and local-lemma operations. Ambiguous root names map to no open identity. A
direct hole is `open-obligation`; a structurally
usable proof depending on an open parent object is `depends-on-open`. The
labels describe draft status, not Lean verification or mathematical fidelity.

The full Tests run exercised direct holes, nested conjunctions, case branches,
a classical reductio binder and a universal binder that shadows an open name.
Lean model and backend integration steps passed. The generated browser term is
still independently validated by Lean; a structural draft marked complete is
not itself an elaboration or kernel-check result.

## Supported operations and boundaries

The supported scope-aware operations include universal and implication
introduction, intuitionistic negation introduction, explicit contradiction
elimination, binary disjunction elimination, conjunction and equivalence
introduction, explicit existential witnesses, local lemmas, explicit
classical reductio, and bounded induction for an explicit universal Nat goal.
No classical principle is inserted implicitly. Existential elimination is
limited to typed local premises; arbitrary dependent pattern matching and
unrestricted inductive elimination remain unsupported.

A bounded element request can retain both universal introduction and
existential extraction when the typed goal and context support both. Set
restrictions preserve membership obligations and require an explicit type
when the carrier is not known. These operation readings are finite candidates,
not a shared general parse forest. Local definitions, subtype coercions,
unrestricted natural prose and general structure unification are not inferred.

## Mathlib corpus and semantic dependency evidence

The reviewed fixture set spans compact images, subgroup and submodule closure,
linear-map additivity, continuous composition, derivatives, dependent
`Fin (n + 1)` witnesses, local-let proof-shape counterexamples, and distinct
same-typed premises. PR #90 adds English, Chinese and Japanese aliases for
`Submodule.add_mem`; the fixture checks that the selected premise identity
`h2` is used while same-typed `h1` is excluded, and the pinned Mathlib
integration compiles the generated candidate and checks algebraic instance
closure. PR #91 checks a dependent existential witness candidate over
`Fin (n + 1)` and compiles the generated term against pinned Mathlib.

These are reviewed acceptance examples, not broad natural-language coverage.
Statement matching, candidate structure, context dependency, Lean elaboration,
kernel verification and narrative fidelity remain separate checks. The
curated aliases are not a general mathematical concept ontology.

## Incremental evaluation

PR #86's synthetic benchmark used a 41-line, eight-level nested case fixture
with 160 samples per scenario:

| Scenario | Median | P95 | Mean reused rows |
| --- | ---: | ---: | ---: |
| Cold evaluation | 8.6873 ms | 12.6420 ms | 0 |
| Exact replay | 1.7225 ms | 2.3566 ms | 25 |
| One branch conclusion edit | 9.9603 ms | 10.9856 ms | 16 |
| Cold source shift plus edit | 8.1315 ms | 8.7229 ms | 0 |
| Cached source shift plus sibling-preserving edit | 10.0362 ms | 11.0940 ms | 8 |

These measurements show row reuse, not an end-to-end speedup for edited
cases. Exact replay uses the root-result cache, so its result cannot be
attributed only to branch-row reuse. This synthetic workload does not
establish general browser latency or scaling. The current evaluator rebuilds
the semantic graph after structural edits; further reuse needs cold-result
parity tests for each dependency class. PR #89's latency comparison step
passed for both PR #89 and PR #93, but no new performance numbers are
recorded here.

## Current eight-stage position and next work

The original dependency order in
[`IMPLEMENTATION_ORDER.md`](IMPLEMENTATION_ORDER.md) remains authoritative.
Current effort is centered on stage 2 (scope/context), with bounded work in
stages 3, 4, 5, 6, 7 and 8.

1. Check current-main CI and Pages deployment once repository-wide status is
   available; PR checks alone do not establish the post-merge deployment.
2. Extend scope regressions to ordered sibling subproofs, local witness
   lifetimes, shadowing and source edits; compare incremental and cold results.
3. Broaden structure-level candidates only where goal, type, identity and
   later-proof constraints justify propagation; preserve unresolved readings
   and distinguish unsupported rules from missing information and budget
   exhaustion.
4. Enrich concept retrieval from Lean environment data and declarations,
   keeping type, value, instance and proof dependencies distinct.
5. Grow the real-mathematics corpus with checked analysis, topology, algebra
   and set-theory examples; assess proof-route fidelity independently of Lean
   compilation.
6. Advance local two-way edits under Issue #4 only with identity evidence,
   conflict reporting, round-trip checks and preservation of unrelated text.

## Research relation

The scope model and operation candidates continue the original dependency
plan. Binding-aware syntax and the scoped Lean models motivate identity and
capture-safe scope transitions; Ranta and Grammatical Framework motivate
separating abstract mathematical structure from concrete language; Naproche
motivates explicit proof obligations. The current implementation adopts only
bounded parts of those ideas. It is not a full dependent elaborator, a general
mathematical parser, a verified two-way lens, or an automated proof system.
See `RESEARCH.md`, `RESEARCH_METHODS.md`, `SEMANTIC_IR.md` and
`SEMANTIC_ROUNDTRIP.md` for the detailed model boundaries.
