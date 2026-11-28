# Development checkpoint

Updated 2026-11-28 (UTC).

## Repository and verification state

- `main` is `7b536b8b0f09468b80e1592e314d8ed8b5886783`.
- PR #22 is merged at `0eaf7dd608579e442c5f1c3b835a83c558f75348`. It fixes physical source-line mapping for branch blocks, checks the actual residual goal at closure, and expires branch-local names.
- PR #77 is merged at `5b6eec82f05b35b0413078397c3ecd53c17692dc`. It adds a Lean-proved reindexing operation for the explicit Nat/Prop formula fragment.
- PR #81 is merged at `7fbc9659324d488c89b74ed86481e300d1fadb3d`. It preserves root declaration identities across uniquely typed, dependency-safe reordering, including selected-candidate migration.
- PR #82 is merged at `7b536b8b0f09468b80e1592e314d8ed8b5886783`. It gives each Pages workflow attempt a distinct artifact name.
- Exact-head Tests passed for PR #81 (run `46157978054`, head `4705faad`) and PR #82 (run `46158102693`, head `15511559`). The combined main Tests run `46159854092` passed on `7b536b8`. The Pages deployment on that same commit, run `46159854109`, passed its static browser checks and deploy step; its artifact was `github-pages-46159854109-1`.
- PR #83 is open at head `f758160fc348ef84bade7b0305fc4e9be2c670df`. It extends identity matching to unrelated root-context additions/removals and tracks ambiguous local candidates for unresolved names. Exact-head Tests run `46161011333` is still in progress; do not treat this work as merged or validated until that run and post-merge checks finish.

## Current semantic capabilities and limits

Proof drafts use nested scopes for disjunction elimination, local lemmas and bounded goal operations. Parent objects can be inherited, branch-local objects are isolated, and branch closure checks its terminal annotation against the residual goal. Universal and implication introductions, intuitionistic negation, explicit ex-falso, conjunction/equivalence subgoals, explicit existential witnesses, explicit Nat induction and named classical reductio are supported in bounded forms. Classical principles are not inserted implicitly. Lean elaboration and kernel checking remain independent of browser-side candidate readiness.

The browser and Lean model share a checked, partial Nat/Prop formula fragment with capture-avoiding substitution. PR #77 adds a formula reindex map and proves its denotation and erasure equations. The supplied slot map is caller-controlled; the theorem does not establish that an identity map is bijective. This is not a translation of arbitrary browser syntax or Lean `Expr`, and dependent domains and general predicates remain outside the fragment.

Cross-revision root identity is conservative. PR #81 handles unique name/type signatures under reorder only when type dependencies remain compatible; duplicate signatures are not guessed. PR #83 proposes preserving unaffected identities through additions and removals, with dependency and unresolved-name checks. Neither provides general alpha-renaming, nested-scope edit provenance, serialized workspace identity, or kernel identity. Selected candidates migrate only when their mapped dependencies and candidate structure still match.

Candidate generation and backward constraints use finite supported schemas and budgets. The system distinguishes an open obligation from a candidate and from Lean validation, but it is not a general parser forest or Lean elaborator. Declaration extraction and search reuse Lean environment information; there is no complete concept ontology connecting informal mathematical concepts to theorem families. Proof/source correspondence remains partial and reviewed; correctness alone does not certify the author's route or wording.

The checked Mathlib corpus includes four small cases: compactness of a continuous image, subgroup multiplication closure, linear-map additivity, and composition of continuous maps. These compile as Lean candidates and exercise topology, abstract algebra, and linear algebra; they are not broad analysis, set-theory, or proof-fidelity coverage.

## Incremental measurements

Run `46159854092` measured 160 samples after 24 warmups on Linux x64 with Node v22.23.5. These are synthetic compiler timings, not browser latency guarantees:

| Case | Median | P95 | Mean reused rows |
| --- | ---: | ---: | ---: |
| Cold evaluation, 16 lines / 62 typed locals | 1.31 ms | 2.29 ms | 0 |
| Exact replay, same draft | 1.18 ms | 1.76 ms | 16 |
| Cold nested cases, 41 lines / 8 levels | 6.93 ms | 10.70 ms | 0 |
| Exact replay, nested cases | 1.22 ms | 1.35 ms | 25 |
| One nested branch conclusion edit | 7.86 ms | 9.71 ms | 16 |

The branch edit is slower than the measured cold evaluation despite row reuse. The graph is still rebuilt for structural edits; current measurements do not support a general speedup claim.

## Next dependency-ready work

1. Finish PR #83's exact-head CI. If it passes, review the PR head once more, merge it, then verify the combined main Tests and Pages deployment.
2. Extend cross-revision identity reconciliation to nested branch/subgoal contexts only with explicit parent identity mapping; add insertion, deletion, same-name sibling, candidate-domain, and cold-recompute regressions.
3. Reduce branch-level full graph reconstruction. Benchmark before and after; retain the cold-vs-incremental result-equality checks.
4. Expand reviewed Mathlib acceptance examples in real analysis and set theory, separating statement conversion, proof compilation, route fidelity, and local edit preservation.
5. Connect more of the typed browser fragment to Lean's elaborated environment, then improve local source-region alignment without treating syntax similarity or proof equivalence as author-intent equivalence.

The original eight-stage order in `docs/IMPLEMENTATION_ORDER.md` remains authoritative: representation and identity, scopes, candidate constraints, declaration dependencies, proof fidelity, bidirectional edits, incremental evaluation, and mathematical acceptance.
