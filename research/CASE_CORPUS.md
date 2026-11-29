# LeanDuet mathematics case corpus

This corpus records what each example actually demonstrates. A source scan,
Lean elaboration, a readable proof, and fidelity to an author's route are
separate claims; passing one does not certify the others.

## Cases

| Case | Statement | Proof route and prose | Lean status | Conversion / alignment |
|---|---|---|---|---|
| Riemann-hypothesis repository, snapshot `b18c37e` | The browser index finds `riemannHypothesis` in `src/Main.lean` and `New.grh` in `src/New/Reduction/OneSidedBound.lean`. Neither statement was elaborated by the project reader. | The source-only browser opens a declaration range and follows an in-project import. It does not produce a Chinese proof or establish that the repository proves the Riemann hypothesis. | No project build or dependency audit. The scanner reports visible `sorry`/`admit` tokens only. | Real Chromium workflow `46256193150` passed at reader branch head `bb337639`. No generated narrative or proof/source alignment exists. Local Node indexing measured 806 Lean files, 29,725,849 source bytes, 22,413 named declarations and about 2.6 seconds. |
| Tychonoff product theorem, Alexander route | `compactSpace_pi_via_alexander` states compactness of an arbitrary dependent product of compact topological spaces and compiles at the Mathlib revision pinned by the RH project (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`). | The Lean proof applies the open-cover form of Alexander's subbasis theorem, proves the coordinate-cylinder finite-subcover condition from compactness of each factor, and assembles a product point using choice. The accompanying Chinese text is an independently written sample, not a quotation from Zhang Dexue's textbook. | Exact pinned Mathlib workflow `46263284708` passed on head `0f84827240c7cc757f1906c6dbb044528a909a15`. `#print axioms` reports `[propext, Classical.choice, Quot.sound]`; the explicit `sorryAx` rejection passed, and the source scan found no `sorry` or `admit`. The workflow rejects direct calls to the existing product-compactness shortcuts. | The Chinese prose and Lean proof have not been generated from each other or source-aligned. No automatic natural-language conversion, user-text evaluation, or edit synchronization is claimed. |

## Measurement boundaries

- **Statement accuracy:** confirmed by Lean elaboration for the Tychonoff
  sample; not yet checked for RH declarations by the project reader.
- **Proof-route fidelity:** the Tychonoff code uses the stated Alexander
  route, but it is an independent implementation, not a translation of a
  particular textbook passage. RH proof fidelity is not measured.
- **Chinese narration quality:** the Tychonoff draft has not received an
  independent mathematical or editorial review. RH narration is not
  implemented.
- **Lean compilation:** measured only for the Tychonoff sample at the exact
  pinned Mathlib revision. The RH project browser workflow does not compile
  declarations.
- **Automatic conversion coverage and unresolved obligations:** no unrestricted
  Chinese-to-Lean conversion is implemented. The sample has zero explicit
  proof holes. The exact transitive axiom set is recorded above; the use of
  `Classical.choice` is required by the point-assembly step, while `propext`
  and `Quot.sound` are inherited from the checked Mathlib topology library.
- **Local edit latency:** not measured for semantic edits because the two
  authored documents are not connected by a translator.
- **Large-project opening:** only source indexing/navigation is measured; no
  `.olean` loading, elaboration cache, or background build is implemented.

## Next experiments

1. Run the indexed RH declarations through a project-aware Lean server and
   retain the elaborated theorem type, proof term, InfoTree observations,
   axiom list, and original source ranges as separate records.
2. Reconstruct Chinese proof paragraphs from elaborated proof structure only
   where the semantic evidence supports them; expose opaque tactics and
   unresolved obligations instead of inventing reasoning.
3. Paste a user-supplied Tychonoff passage into the Markdown editor, identify
   candidate semantic nodes and exact Lean goals, and preserve ambiguity and
   failed steps in place. The independent sample is a benchmark, not evidence
   that this conversion already works.
