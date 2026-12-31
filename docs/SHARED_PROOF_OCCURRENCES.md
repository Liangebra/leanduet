# Shared native proof occurrences: research and migration experiment

This is a phase 3 migration increment, based on #157, not a new kernel or a second type checker.

## Source audit and decisions

- Lean 4.19.0, the toolchain pinned by LeanDuet:
  - [Meta.Basic](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean), lines 554–561, 796–824: native saved metavariable state and context-local creation. Do not transport a free-variable ID or metavariable outside its owning context; restore failed speculative projection work.
  - [InfoTree.Types](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/InfoTree/Types.lean), lines 68–73, 124–129, 236–242: elaborated expressions carry a local context; tactics retain before/after metavariable contexts and goals. Source positions and proof occurrences are separate evidence. A draft proof term has no original Lean tactic range.
  - [widgets.lean](https://github.com/leanprover/lean4/blob/v4.19.0/doc/examples/widgets.lean), lines 115–145: RPC references or annotated pretty text are context-sensitive projections. Neither display strings nor paths are persistent mathematical identities.
  - [Metaprogramming in Lean 4: Expressions and MetaM](https://leanprover-community.github.io/lean4-metaprogramming-book/main/04_metam.html): use native scopes and elaboration rather than reconstructing types in JavaScript.
- [Pantograph, TACAS 2025](https://doi.org/10.1007/978-3-031-90643-5_6), and [Goal.lean](https://github.com/leanprover/Pantograph/blob/dev/Pantograph/Goal.lean), inspected GoalState and GoalState.create: useful distinction between presentation, exploration and kernel state; the goal state includes saved tactic state and the root metavariable. Adopt that separation, not its automated proof search or a dependency on its moving dev branch. Persistent native sessions are a later measured engineering task.
- [Lean4Lean, TYPES 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol384-types2025/html/LIPIcs.TYPES.2025.2/LIPIcs.TYPES.2025.2.html): the translation judgment is indexed by environment, universes and local context. Use context-indexed representation and structural correspondence, not another type checker. Its theory is not a proof of LeanDuet correctness.
- [Alectryon, SLE 2020](https://dspace.mit.edu/entities/publication/764b1fb3-9c87-466e-bd32-83542e470c18), [core.py](https://github.com/cpitclaudel/alectryon/blob/main/alectryon/core.py) (inspected repository default branch, classes Hypothesis, Goal, Sentence, RichSentence): separation between proof-state evidence and enriched presentation. Its literate round trips preserve document/proof fragments, not arbitrary natural-language mathematical meaning. Do not import the Coq-specific driver.
- [MMT language](https://uniformal.github.io/doc/language/): generic term/notation and declaration layers rather than per-theorem algorithms. LeanDuet remains intentionally Lean-specific in the checked layer; no additional foundation framework needed here.

No third-party code copied, no new dependency introduced. External moving branches were inspected for design, not used as build dependencies; a pinned reproduction and license review would be needed before code reuse.

## Implementation

Both the pre-existing Lean proof inspector and the native draft checker call projectRecursiveProof, reusing recursiveProofNode and the existing context-indexed judgment codec. The draft path is explicitly marked draft, not an invented Lean source location. Decoded native evidence is projected inside its live context; the root term and context must match the original checked judgment and its conclusion must be definitionally equal. A failed/bounded projection is reported separately from failure to prove the goal.

The browser uses reconstructProofIR and proofDependencies, the same consumers used for existing Lean terms, to verify occurrence structure, binder extension, and dependencies. It does not infer types or identify proofs by pretty text. An optional expanded view presents checked term occurrences and dependency slots. The original native candidate list and proof-block source mapping remain as compatibility data. Context slots and occurrence paths are snapshot-local, not cross-revision IDs.

The existing 24-depth/48-node inspection bounds apply per tree. Additional serialized projections are bounded by 96 KiB; unavailable projections keep their checked judgment, with no false claim of complete occurrence coverage. The service's original response and execution limits still apply. Opaque nodes retain native complements. The browser never labels this as verified sentence-level alignment or a fully faithful natural-language round trip.

## Acceptance

Extend native_draft_integration.py to exercise both origins, structural reconstruction of the same explicitly checked application, exact dependency identities, tampering rejection, unavailable projection handling, and binder/exists continuations. Independently compile the exported term. Extend the actual authoring browser test to expose the common projection. CI is required; the existence of tests is not evidence of passing.

## Next migration

Replace duplicated legacy draft inference incrementally using this boundary, rather than adding new inference schemas. Before expanding language coverage, introduce a shared representation for open obligations and context-indexed references, with revision and environment identity. Distinguish native proof checking from graph projection and source alignment. Eventually retain occurrence edges with source anchors and reconcile them conservatively after edits. Native RPC/session performance and richer source recovery remain subsequent experiments.
