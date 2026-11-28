# Development checkpoint

Updated 2026-11-27 (Asia/Shanghai).

## Repository and verification state

- Main is 0a06435 (merge commit for PR #79, scoped Nat-context reindexing).
  PR #21/#22 and the later typed-IR, declaration-dependency, and binder-shadowing
  foundations (#61, #63, #73, #75) are already in the history.
- PR #22's source-line accounting, residual-goal comparison, and local-name
  expiry fix were reviewed against its merged patch. Its structural checks
  remain distinct from Lean elaboration.
- PR #79 merged after its exact-head Tests run 46154535669 and Mathlib run
  46154535672 passed. It adds a browser helper for reindexing a bounded
  explicit Nat context by caller-supplied stable IDs. It rejects changed
  identity sets and unsupported contexts; it does not infer identity or handle
  dependent declarations.
- PR #77's first exact-head Tests run 46155130026 found a bad generated Lean
  test: it applied an already-lifted map to a quantified formula, causing a
  Formula 2 / Formula 3 mismatch. The test now applies the outer context
  map and lets reindexFormula lift it under binders. Corrected head
  9dc6365, Tests run 46156244509, is in progress.
- PR #78 (safe element-binder shadowing) has exact-head Tests run
  46155483400 in progress and Mathlib run 46155483398 passed.
- PR #80 (nested branch-local object lifetime regressions) has exact-head Tests
  run 46155026115 in progress.
- PR #81 (identity preservation across root-context reordering) has exact-head
  Tests run 46156165809 in progress. It matches only unique parsed
  name/type signatures; duplicate signatures remain unmatched.
- Latest Pages deployment confirmed before PR #79 was run 46153554874 and
  succeeded. Check the deployment for the current main head after this merge
  batch.

## Current mathematical and engineering boundary

Proof scopes are represented as identity-bearing trees. Child scopes inherit
parent identities; branch-local assumptions, witnesses, definitions, and
subproof declarations do not escape closure. Branch results are compared with
their residual targets before returning. Disjunction elimination is binary
and bounded. Conjunction/equivalence subgoals, local lemmas, intuitionistic
negation introduction, explicit False elimination, named classical reductio,
explicit existential witnesses, and explicit Nat induction have separate
operations. Classical principles are never inserted implicitly.

The natural-language layer preserves supported readings as candidates, but
does not yet model all mathematical operations as a shared parse forest.
Lexical resolution is identity-aware and conservative about ambiguous names.
A complete structural draft, an open proof obligation, Lean elaboration,
kernel checking, and author-intent fidelity are separate states.

The Lean Scoped model proves renaming/substitution and selected Nat/Prop
denotation and erasure laws. Browser context projections remain a narrow
fragment: explicit Nat contexts, no dependent domains or arbitrary Lean
expressions. Reindexing uses an explicit identity map and a formal
substitution law; it is not a general editor synchronization engine.

Mathlib integration cases currently cover set membership, compact images,
subgroup closure, linear-map additivity, continuous composition, derivatives,
and proof-shape counterexamples. They are a small regression corpus, not broad
natural-language coverage. Incremental tests compare selected cached edits
against cold evaluation; existing case and lemma blocks still recompute
substantial subtrees.

## Next queue

1. Complete exact-head checks and review/merge #77, #78, #80, and #81 where
   their full Tests pass; close superseded stacked PR #76 only after #78 merges.
2. Verify post-merge main checks and the GitHub Pages deployment.
3. Extend context identity reconciliation with explicit dependency-aware
   matching for dependent declarations; do not infer a rename or reorder when
   the mapping is ambiguous.
4. Test and improve incremental reuse within nested branch and local-lemma
   blocks, requiring each warm result to equal a cold recomputation.
5. Extend structure-level operation candidates only where goal, context, and
   follow-up constraints can propagate without merging distinct identities.
6. Grow the reviewed real-math acceptance corpus and distinguish statement
   alignment, proof-route alignment, Lean compilation, and semantic fidelity.

The original eight-stage dependency order remains in
docs/IMPLEMENTATION_ORDER.md: semantic representation and identity; scopes;
candidate constraints; declaration dependencies; proof fidelity; bidirectional
edits; incremental evaluation; broad mathematical acceptance. This checkpoint
tracks current work but does not replace that plan.
