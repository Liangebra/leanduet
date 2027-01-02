# Editing a native argument

In the local workbench adopt this theorem, open the typed reading, select
Chinese, extract, and edit the application of And.intro. Use **阅读与编辑推理段落**.

```lean
theorem duet_and (P Q : Prop) (h k : P ∧ Q) : Q ∧ P := by
  exact And.intro (And.right h) (And.left h)
```

Change the first field's final h to k. With optional GF change 取 h 的右合取项
to 取 k 的右合取项. Check the paragraph and inspect the export before applying.
The application of And.right and its parent must change. The second premise
stays And.left h. Lean produced `⟨k.right, h.left⟩` on desktop and mobile-sized
Chromium. A full term export can reformat a tactic proof and header.
Keep the original source for tactic-level history.

In a local application of Exists.intro, change the explicit witness x to y
and its justification hx to hy together. See [the test](../../tests/paragraph_integration.py).
A missing reference, mismatched dependent type, changed hidden argument or
changed intermediate reference blocks this edit. Use the concept checker for
a new rule. Try 取 h 的一项 with h : P ∧ P to see both candidate projections.
An empty proof body stays an obligation. Edited paragraphs never trigger search.

## Contract

* The complement is the existing checked recursive proof, including the
  selected path, universes, types, local slots, inserted arguments and proof
  edges. Only application trees headed by named constants with explicit
  evidence and unique accessible locals are edited here. A binder, opaque
  edge, local function or unsupported identifier calls for a smaller selection.
* Rows follow argument edges in postorder. A head edge identifies the
  function. It contributes no additional premise. Every displayed reference
  must parse to its original position or an explicitly chosen local slot.
  The expected term changes at exactly these occurrences and their ancestors.
  Shared local names do not authorize global replacement.
* The workbench checks the replacement and whole export, reads the resulting
  judgment again and compares it to the expected syntax. The only quotient
  on proof terms erases binder names in lambda, pi and let. Local slots,
  binder visibility, levels and every application remain significant. The
  selected context and proposition must match exactly. When untouched, keep
  the original source. The existing document sessions handle definition
  invalidation and unrelated sections. This gives no general incremental
  parser or global correctness result.
* Chinese sentences are for reading. Controlled citations and explicit
  object fields are the editable projection. InfoTree line hints only
  identify tactics with an observation of the same declaration. Informath
  comparisons require the existing ordered natural deduction match. Both
  can be absent. No model is used.

## Reproduction

Use the pinned Lean 4.19 toolchain. Run from the repository root.

```sh
python tests/paragraph_integration.py
python integrations/paragraphs/edit.py
python integrations/mean/check.py
(cd "$MATHLIB" && lake exe cache get Mathlib/Topology/Compactness/Compact.lean Mathlib/Algebra/Group/Subgroup/Basic.lean Mathlib/Algebra/Module/LinearMap/Defs.lean Mathlib/Analysis/Normed/Operator/ContinuousLinearMap.lean)
python integrations/paragraphs/run.py "$MATHLIB"
```

[Cases](Cases.lean) and [output](results.json) use Mathlib v4.19.0.
Six selected proof bodies contain 18 applications. All six gave bilingual
controlled readings and the same Lean candidate in both languages.
Fresh Lean runs with the original headers checked six propositions and six
proof routes, including all local slots and hidden arguments. Five terms
matched exactly. The anonymous function in kernelSum changed a hygienic
binder name. No optional grammar runtime was needed. These small cases
were selected for replay, so rates cannot estimate coverage elsewhere.
The continuous linear operator example uses preservation of zero. It does
not establish any analytic norm bound. The algebra display still contains
a beta redex. See [document edits](edits.txt) for three complete admissions.
The output statements there are headers, and admission includes the proofs.

For larger proofs use the separate Alexander composition and pinned RH
workflows. Their existing checks cover composition, imported expressions
and axiom auditing. They do not imply paragraph replay. The Gauss port
comparison remains limited to the previously recorded rename. In
[LeanDiracDerivation](https://github.com/gpartin/LeanDiracDerivation/blob/49e97c28ed121359bfa89af73fa08d9b95c75902/LeanDirac/SubstrateActionFreeDirac.lean#L186-L193)
the source introduces the radius, momentum bounds and smallness condition
and uses two rewrites with the reference-mode theorem. Source inspection
only. No Lean 4.37, Physlib, C19Core or TauCeti verification is claimed here.

For the optional browser test, install GF as in the parent guide and install
Playwright Chromium. Start the local server and run
`python integrations/paragraphs/browser.py http://127.0.0.1:8765`.
When a Lean edit changes one premise, reopen the same selection to compare
the last paragraph. Only the last reading is held in memory. An edited
citation can survive on an unchanged sibling if it still parses to the
same declaration and ordered references. Conflicting wording is shown
separately. A change of context discards that association.

### Preview gate

The package version remains 0.1.0-alpha.2. These experiments use no model.
They do not fulfill the separate real-provider review in
[Distribution](../../docs/DISTRIBUTION.md). No provider endpoint or model
was configured for this run. Keep publication blocked until that review,
the precise main revision checks and the release workflow gates are met.

### Mathlib compatibility

For the same generated Alexander argument on v4.19.0 run
`python tests/alexander_composition_integration.py "$MATHLIB" --lean419`.
This opt-in mode supplies [a proof](Compact419.lean) of the closed-family
intersection lemma missing from that release using the compact-universe
finite-intersection criterion. Three generated lemmas and the handwritten
cylinder bridge compose. The cover contradiction has no axioms. Lean
reports propext, Classical.choice and Quot.sound for the other four
declarations, including the auxiliary lemma. The newer project test
continues to use its own library theorem.

A cold adapter compilation exceeded 45 seconds on the test host. The
typed editor requests used for paragraph edits allow up to 180 seconds
per native invocation. The operator projection needed about 760 kB.
The recursive endpoint allows 2 MiB and retains the depth and node limits.
The six-case batch uses a standalone Lean file and independent replay.
