# LeanDuet mathematics case corpus

This corpus records what each example actually demonstrates. A source scan,
Lean elaboration, a readable proof, and fidelity to an author's route are
separate claims; passing one does not certify the others.

## Cases

| Case | Statement | Proof route and prose | Lean status | Conversion / alignment |
|---|---|---|---|---|
| Riemann-hypothesis repository, current pinned snapshot `3c4390f` | The index locates `riemannHypothesis` in `src/Main.lean` and `New.grh` in `src/New/Reduction/OneSidedBound.lean`. The opt-in backend builds only a selected declaration's module and dependency closure. | The Chromium flow opens the unmodified directory, navigates to `New.grh`, selects the source range, and marks the legacy `Challenge.lean` sorry separately. The extractor obtains actual imported proof terms, bounded typed trees, visible project references and transitive axioms; the InfoTree path separately observes tactic ranges and goal/context changes. Neither reconstructs polished author-faithful Chinese proof prose. | The pinned selected-module and source-trace workflows are pending exact-head results. The earlier browser run timed out waiting 120 seconds for the extracted-proof view; the browser budget is now aligned with the backend's longer extraction and trace limits. The project is not described as a completed or independently confirmed proof of RH. | The index has no complete tactic-to-paragraph or proof-term-to-source-range alignment. The local Node harness measured 806 Lean files, 29,776,238 Lean-source bytes, 22,509 declarations (17,675 theorem/lemma and 4,834 definitions), 5 visible `sorry`/`admit` markers, 10 Lake dependencies and 4,952 import edges (2,029 resolved locally) in 2.047 seconds. This is lexical indexing, not compilation or proof checking. |
| Tychonoff product theorem, Alexander route | `compactSpace_pi_via_alexander` states compactness of an arbitrary dependent product of compact topological spaces and compiles at the Mathlib revision pinned by the RH project (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`). | The Lean proof applies the open-cover form of Alexander's subbasis theorem, proves the coordinate-cylinder finite-subcover condition from compactness of each factor, and assembles a product point using choice. The accompanying Chinese text is an independently written sample, not a quotation from Zhang Dexue's textbook. | Exact pinned Mathlib workflow `46263284708` passed on head `0f84827240c7cc757f1906c6dbb044528a909a15`. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`; the explicit `sorryAx` rejection passed, and the source scan found no `sorry` or `admit`. The workflow rejects direct calls to the existing product-compactness shortcuts. | The document analyzer returns 29 source-ranged spans, 33 formula occurrences and 28 surface-cue observations for the independent Chinese sample, including a displayed equation. It generates zero Lean code and performs zero Lean checks. The Chinese prose and Lean proof have not been generated from each other or aligned. |

## Measurement boundaries

- **Statement accuracy:** confirmed by Lean elaboration for the Tychonoff
  sample. The RH browser index is lexical; selected RH declaration extraction
  still needs its exact-head pinned workflow result.
- **Proof-route fidelity:** the Tychonoff code uses the stated Alexander
  route, but it is an independent implementation, not a translation of a
  particular textbook passage. RH proof fidelity is not measured.
- **Chinese narration quality:** the Tychonoff draft has not received an
  independent mathematical or editorial review. RH's term-driven reading is
  bounded and is not yet assessed as a polished traditional proof.
- **Lean compilation:** measured for the Tychonoff sample at the exact pinned
  Mathlib revision. The Chromium RH index does not compile declarations; the
  separate selected-module extraction job is pending exact-head CI.
- **Automatic conversion coverage and unresolved obligations:** no unrestricted
  Chinese-to-Lean conversion is implemented. The discourse layer only detects
  surface candidates; mathematical types and omitted proof obligations remain
  unresolved, and Lean generation/check counts are zero. The sample has zero
  explicit proof holes. The exact transitive axiom set is recorded above; the use of
  `Classical.choice` is required by the point-assembly step, while `propext`
  and `Quot.sound` are inherited from the checked Mathlib topology library.
- **Local edit latency:** not measured for semantic edits because the two
  authored documents are not connected by a translator.
- **Large-project opening:** only source indexing/navigation is measured; no
  `.olean` loading, elaboration cache, or background build is implemented.

## Next experiments

1. Complete the exact-head RH selected-module build and extraction, inspect
   the actual proof trees and transitive axiom lists for both declarations,
   and record truncation and source-mapping boundaries.
2. Reconstruct Chinese proof paragraphs from elaborated proof structure only
   where the semantic evidence supports them; expose opaque tactics and
   unresolved obligations instead of inventing reasoning.
3. Paste a user-supplied Tychonoff passage into the Markdown editor, identify
   candidate semantic nodes and exact Lean goals, and preserve ambiguity and
   failed steps in place. The independent sample is a benchmark, not evidence
   that this conversion already works.
