# Incremental shared mathematical obligations

## Research basis and design decisions

- Abel and Pientka, [Explicit Substitutions for Contextual Type Theory](https://arxiv.org/abs/1009.2789), and [Beluga contextual LF](https://beluga-lang.readthedocs.io/en/latest/common/contextual-lf.html): distinguish creation context from each occurrence, and retain explicit substitutions. Do not use a Lean MVarId as a document identity.
- Hammer et al., [Adapton](https://matthewhammer.org/adapton/) (PLDI 2014) and [Incremental Computation with Names](https://arxiv.org/abs/1503.07792) (OOPSLA 2015): demand-driven caching, reverse dependency edges and comparison with from-scratch computation. Current identities are explicit result-local IDs, not yet reconciled across arbitrary text edits.
- Omar et al., [Live Functional Programming with Typed Holes](https://arxiv.org/abs/1805.00155) (POPL 2019), and Porter et al., [Incremental Bidirectional Typing via Order Maintenance](https://arxiv.org/abs/2504.08946) (OOPSLA 2025): preserve meaningful incomplete states, and update fine-grained typing information. [Hazel](https://hazel.org/) and the [artifact](https://zenodo.org/records/16922160) are useful subsequent implementation studies. Do not transplant simply typed typing rules into dependent Lean.
- [Lean Language snapshots](https://lean-lang.org/doc/api/Lean/Language/Basic.html), [Isabelle/PIDE document model](https://arxiv.org/abs/1905.01735), and [Pantograph](https://doi.org/10.1007/978-3-031-90643-5_6): separate asynchronous document versions from native proof state; preserve native dependencies and reject stale results. The current Python service still starts a new Lean process per request; it is not an incremental Lean language server.

This slice borrows concepts, not third-party implementation code. Native Lean remains the typing authority. A structural cache is not evidence that a native result is still valid.

## Implemented slice

A shared session owns a single creation telescope and a dependency DAG of
explicit named application obligations. A candidate solution is a closed-in-
the-creation-context expression. Each occurrence has an explicit context
morphism and a selected dependency-closed subset of application obligations.
Setting or withdrawing a solution invalidates the reachable obligation nodes
and reverse-indexed occurrence views, then reevaluates only on demand.
Independent views and independent obligations keep their cached values.
A dependent candidate is withheld until its expected type contains no named
holes. Candidate solutions are not automatically proved or certified.

The native adapter checks candidate solutions in a reconstructed creation
telescope, and separately in each live target telescope. It checks exact
transported expression structure, actual expected types and residual hole
identity. A successful check of an open or closed term is not a theorem
export, and proofChecked remains false. Native results can be attached only
to a matching still-live computed occurrence revision. An unaffected
occurrence retains its earlier valid result; a late response for a changed
occurrence is rejected.

## Acceptance

Unit tests require that a change affecting two of three projections
reevaluates exactly two obligation nodes and two projections; the unrelated
view is not reevaluated. Replacing a target mapping recomputes just one
projection. Repeated edit/withdrawal results are compared with a cold
session, and stale checks are rejected. Native integration uses dependent
R ?h and two different actual Lean telescopes, checking partial and fully
filled terms, withdrawal and a wrong solution. Run node --test
tests/shared-obligation-session.test.mjs and python
tests/contextual_obligations_integration.py. Do not claim a wall-clock
speedup from these small operation-count tests.

## Next acceptance boundaries

This is not yet a general document dependency engine. Changes to source
definitions, new assumptions, imports, name resolution and competing
interpretations require conservative invalidation, persistent semantic
identity reconciliation, and native environment/revision tracking.
Changing the creation telescope currently requires a new session. The
new session is an internal component, not yet used by the default editor.
A persistent native server, asynchronous cancellation, and native
incremental recomputation are separate work. Future tests must include
negative dependencies (adding a same-typed hypothesis changes candidate
sets), binder insertion/shadowing, definition edits, import revisions,
source preservation, and real Mathlib/RH proof edits. The public claim
requires end-to-end cold-equivalence and measured native reuse, not
just a graph or JavaScript cache.
