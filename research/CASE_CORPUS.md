# LeanDuet mathematics case corpus

This corpus records what each example actually demonstrates. A source scan,
Lean elaboration, a readable proof, and fidelity to an author's route are
separate claims; passing one does not certify the others.

## Cases

| Case | Statement | Proof route and prose | Lean status | Conversion / alignment |
|---|---|---|---|---|
| Riemann-hypothesis repository, current pinned snapshot `3c4390f` | The index locates `riemannHypothesis` in `src/Main.lean` and `New.grh` in `src/New/Reduction/OneSidedBound.lean`. The opt-in backend is intended to build only the selected declaration's module and dependency closure. | Earlier Chromium work validated source indexing/navigation on an unmodified RH checkout. Imported proof extraction and source InfoTree tracing on RH remain unverified. The current implementation has not produced polished, author-faithful Chinese proof prose. | A fixture browser run found the extraction issue: Lean's `#print axioms` says `'<name>' does not depend on any axioms` for an axiom-free theorem, but the prior parser only recognized the nonempty list form. The new code handles both forms and adds a regression test. Latest exact-head Tests `46282205750`, Mathlib `46282205748`, and pinned RH extraction `46282205869` are running; no final results are available yet. The project is not described as a completed or independently confirmed proof of RH. | The index has no complete tactic-to-paragraph or proof-term-to-source-range alignment. The local Node harness measured 806 Lean files, 29,776,238 Lean-source bytes, 22,509 declarations (17,675 theorem/lemma and 4,834 definitions), 5 visible `sorry`/`admit` markers, 10 Lake dependencies and 4,952 import edges (2,029 resolved locally) in 2.047 seconds. This is lexical indexing, not compilation or proof checking. |
| Tychonoff product theorem, Alexander route | `compactSpace_pi_via_alexander` states compactness of an arbitrary dependent product of compact topological spaces and compiles at the Mathlib revision pinned by the RH project (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`). | The Lean proof applies the open-cover form of Alexander's subbasis theorem, proves the coordinate-cylinder finite-subcover condition from compactness of each factor, and assembles a product point using choice. The accompanying Chinese text is an independently written sample, not a quotation from Zhang Dexue's textbook. | Exact pinned Mathlib workflow `46263284708` passed on head `0f84827240c7cc757f1906c6dbb044528a909a15`. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`; the explicit `sorryAx` rejection passed, and the source scan found no `sorry` or `admit`. The workflow rejects direct calls to the existing product-compactness shortcuts. | The document analyzer returns 29 source-ranged spans, 33 formula occurrences and 28 surface-cue observations for the independent Chinese sample, including a displayed equation. It generates zero Lean code and performs zero Lean checks. The Chinese prose and Lean proof have not been generated from each other or aligned. |
| Project source/proof navigation fixture, `Sample.importedIdentity` | The fixture has an explicit hypothesis `h : P` and theorem `P → P`. | The source InfoTree path is intended to observe `exact h`, while imported proof extraction records the hypothesis occurrence. The previous browser run built the fixture module but returned no rendered tactic row within 360 seconds. A new test calls the backend directly before checking the UI; exact-head CI is pending. The candidate matcher exists only in the local PR #121 prototype and uses exact name/context-index evidence. | Unit tests cover unique declaration matches, repeated-reference ambiguity, exact local identity and no shared evidence. The selected-source trace reached the browser and yielded observations; the `have` proof-term classification still needs its corrected exact-head browser rerun. | This small fixture tests navigation evidence only. It does not show mathematical prose alignment or tactic intent recovery. |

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
- **Source-to-proof-term links:** the local candidate matcher has bounded
  synthetic unit coverage; the fixture source trace currently fails its
  browser acceptance, and no RH trace has been evaluated for candidate
  precision. A unique shared-name match is navigational evidence, not a
  semantic proof-step equivalence.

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
