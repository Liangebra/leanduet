# Development checkpoint

Updated 2026-11-27 (Asia/Shanghai).

## Repository and verification state

- Main is 3b82526 (PR #80, nested branch-local object lifetime regressions).
  PR #21/#22 and the later typed-IR, declaration-dependency, binder-shadowing,
  and bounded context-reindexing foundations (#61, #63, #73, #75, #79) are in
  the history.
- PR #22's source-line accounting, residual-goal comparison, and local-name
  expiry fix were reviewed against its merged patch. Structural scope checks
  remain distinct from Lean elaboration.
- PR #79 merged at 0a06435 after exact-head Tests run 46154535669 and Mathlib
  run 46154535672 passed. It adds a browser helper for reindexing an explicit
  Nat context by caller-supplied stable IDs. It rejects changed identity sets
  and unsupported contexts; it does not infer identity or handle dependent
  declarations.
- PR #80 merged at 3b82526 after exact-head Tests run 46155026115 passed. Its
  nested-scope regression checks expiry of existential witnesses/evidence,
  local definitions, local lemmas, and nested implication assumptions, and
  compares cached edits with cold evaluation.
- PR #77's first exact-head Tests run 46155130026 found a bad generated Lean
  test: it applied an already-lifted map to a quantified formula, causing a
  Formula 2 / Formula 3 mismatch. The corrected test applies the map to the
  outer context and lets reindexFormula lift it under binders. Corrected head
  9dc6365, Tests run 46156244509, is in progress.
- PR #78 (capture-safe element-binder shadowing) has exact-head Tests run
  46155483400 in progress; Mathlib run 46155483398 passed.
- PR #81 (root context identity across reordering) has exact-head Tests run
  46156165809 in progress. It matches only unique parsed name/type signatures;
  duplicate signatures remain unmatched.
- The latest Pages deployment confirmed before PR #79 was run 46153554874 and
  succeeded. The current deployment could not be queried with the available
  workflow-run connector, which exposes PR-triggered runs only.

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
A structurally complete draft, an open proof obligation, Lean elaboration,
kernel checking, and author-intent fidelity are separate states.

The Lean Scoped model proves renaming/substitution and selected Nat/Prop
denotation and erasure laws. Browser context projections remain a narrow
fragment: explicit Nat contexts, no dependent domains or arbitrary Lean
expressions. Reindexing uses an explicit identity map and a formal
substitution law; it is not a general editor synchronization engine.

Mathlib integration cases cover set membership, compact images, subgroup
closure, linear-map additivity, continuous composition, derivatives, and
proof-shape counterexamples. They are a small regression corpus, not broad
natural-language coverage. Incremental tests compare selected cached edits
against cold evaluation; nested case and lemma blocks still recompute
substantial subtrees.

## Next queue

1. Complete exact-head checks and review/merge #77, #78, and #81 only after
   their full Tests pass. Resolve base-branch mergeability before merging.
2. Verify post-merge main checks and the GitHub Pages deployment.
3. Extend context identity reconciliation to dependent declarations only with
   explicit dependency evidence; do not infer identity when the mapping is
   ambiguous.
4. Test and improve incremental reuse within nested branch and local-lemma
   blocks, requiring warm results to equal cold recomputation.
5. Extend structure-level operation candidates only where goal, context, and
   follow-up constraints can propagate without merging distinct identities.
6. Grow the reviewed real-math acceptance corpus and distinguish statement
   alignment, proof-route alignment, Lean compilation, and semantic fidelity.

The original eight-stage dependency order remains in
docs/IMPLEMENTATION_ORDER.md: semantic representation and identity; scopes;
candidate constraints; declaration dependencies; proof fidelity; bidirectional
edits; incremental evaluation; broad mathematical acceptance. This checkpoint
tracks current work but does not replace that plan.
