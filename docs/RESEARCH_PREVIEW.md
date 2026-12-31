# Research preview: try it, reproduce it, contribute

LeanDuet treats traditional mathematical writing and Lean as two editable views of mathematical structure. The compiler is partial; the preview is not a general textbook translator.

## 1. Try the browser in two minutes

Open the [online editor](https://liangebra.github.io/leanduet/) and expand Explorer and choose **Try guided proof**. The Chinese sample proves a disjunction elimination: given (P ∨ Q), (P → R), and (Q → R), conclude (R). Both cases must be handled independently.

1. Read the Markdown and formula preview. Change the proposition names consistently (for example P, Q, R to A, B, C).
2. Select **Compile locally**. Review the generated candidate and its source-linked steps.
3. The static editor loads the candidate into the Lean pane; in the local editor, review and apply it. No external model is used. The static editor cannot run Lean; it must not display a fresh Lean verification result.
4. To check a changed argument, follow the [installation instructions](../README.md#install) and repeat these steps in the local editor. Click **Check in Lean** and inspect the axiom report.
5. For the other direction, use the example library or the local workspace reader to inspect a Lean proof's typed structure. A regenerated reading is not yet a round-trip guarantee for original wording.

## 2. Research cases beyond elementary logic

| Case | What is exercised | Boundary |
| --- | --- | --- |
| [Alexander cover contradiction](../research/tychonoff/CoverContradiction.md) | Dependent witnesses and scoped evidence | Independently written controlled Chinese fragment, not a textbook transcription |
| [Finite intersections](../research/tychonoff/FiniteIntersection.md) | Nested classical argument and dependent projection | One coordinate argument |
| [Compactness and choice](../research/tychonoff/CompactCoordinateChoice.md) | Native Mathlib declaration application and dependent instances | Explicit named declarations |
| RH valuation theorem | Typed Chinese reading of an unmodified upstream supporting proof and source jumps | One theorem, not the full Riemann hypothesis project |

See the [development checkpoint](DEVELOPMENT_CHECKPOINT.md) for exact commands, pinned upstream versions and prior observed test results. The composed Alexander integration still includes a handwritten Lean bridge. An axiom report and successful Lean check establish neither textual fidelity nor proof-route equivalence on their own.

## 3. Release acceptance

Before calling a tagged build a research preview:

- Record the exact tested main SHA and the supported scope of each demonstration.
- Exercise the guided example with a changed argument in both static and local browser tests; retain unresolved cases rather than silently choosing or inventing a proof.
- Reproduce the pinned RH and Alexander scenarios with providers disabled; document failures and unverified stages separately.
- Review the actual generated mathematical reading and source correspondence, not merely whether the Lean code passes.
- Complete the [distribution procedure](DISTRIBUTION.md), including its existing manual review gate, archive and container tests; do not advertise a downloadable release until the assets actually exist.

## 4. Participate

Mathematicians can contribute readable examples and counterexamples; Lean developers can work on native declaration recovery, elaboration and proof evidence; language and type-theory researchers can work on shared grammar, contextual substitution and proof abstraction. See [the research architecture](ARCHITECTURE.md), [core research task](https://github.com/Liangebra/leanduet/issues/127) and [contribution guide](../CONTRIBUTING.md).
