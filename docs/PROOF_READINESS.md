# Proof readiness and frozen draft targets

Inspired by collaborative Goldbach formalization: separate open obligations, dependency blockers, and candidate proofs from actual kernel verification. The deterministic document compiler exposes `readiness` and `targetContract` as additive data, including incomplete named sections. The raw draft API remains unchanged; `projectDraftReadiness` computes the projection on demand for other consumers.

- `readiness.obligations`: located open draft obligations with graph-dependent counts; nested aggregate failures are collapsed where a child blocker explains them.
- `readiness.entries`: revision-local identity, type, structural state, and blocking identities. Candidate and constraint edges are intentionally excluded. The existing graph may contain conservative scope dependencies, so counts are not claims of minimal logical dependence.
- Missing graph references and duplicate introduction identities are reported separately. An inherited open binding with no located cause remains open.
- `targetContract`: exact ordered root context and goal, independent of proof edits. `sameDraftTarget` compares surface contracts; this is not alpha-equivalence, definitional equality, environment fingerprinting, or a replacement for native type verification.

No candidate is marked kernel-verified. This change does not modify the existing compiler acceptance policy, add new natural-language grammar, or perform automatic proof search. Native proof audit, cross-file dependencies, and typed cut composition remain future integration points. Run `node --test tests/proof-readiness.test.mjs` and the normal CI suite.
