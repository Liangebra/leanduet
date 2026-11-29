# Lean project reader: current contract

Updated 2026-11-29. This records the first project-level reading path, its
measured input and its limits. The reader does not claim to translate a Lean
proof into traditional mathematics.

## Opening a project

In the workbench, choose **Open Lean project folder** in the Explorer rail.
The browser asks for a directory. LeanDuet reads the selected files locally;
it does not upload them or remember the folder after a reload. The same entry
is available from the **Lean project** tab.

The first index pass reads `lean-toolchain`, `lakefile.lean` or
`lakefile.toml`, and `lake-manifest.json`; scans source declarations and
imports; then provides a searchable source tree, declaration list and
in-project import links. Selecting a declaration opens its containing file in
the right source pane and selects its source range. The source pane is
read-only while the project reader is open. Closing the reader restores the
previous proof workspace.

This is a browser file reader and lexical index, not a Lake project loader.
It does not load `.olean` files, run a build, elaborate a declaration, query
the Lean server, reconstruct a proof term, or check the imported dependency
closure. Every theorem and definition is visibly marked as source-only and
not Lean-checked. `axiom` and `constant` declarations are shown as assumptions;
visible `sorry` and `admit` tokens are called out. The scan cannot establish
that a theorem is free of indirect axioms, custom elaborators, or hidden proof
holes.

## Bounded and lazy work

- At most 50,000 selected file entries and 128 MiB of project `.lean` source
  are indexed. A source file above 8 MiB is left in the tree but skipped by
  the declaration scanner; files above 32 MiB cannot be opened in the source
  pane.
- `.git`, `.lake`, `node_modules`, `build`, and `dist` directories are skipped.
  Dependency names and revisions are read from the Lake manifest, but files
  under `.lake/packages` are not indexed.
- Lean source text is read a file at a time for lexical indexing and is not
  retained in the returned index. Only the selected source file is loaded into
  the editor; temporary text is left for the browser to collect. UI progress
  yields to the browser every eight Lean files.
- The declaration scanner masks nested block comments, line comments, and
  quoted strings before finding named `theorem`, `lemma`, `def`, `abbrev`,
  `opaque`, `structure`, `inductive`, `class`, `axiom`, and `constant`
  declarations. It is not Lean's parser: anonymous examples, macro-generated
  declarations, unusual syntax extensions, and elaborated dependencies may
  not appear in the index.

## Unadapted Riemann-hypothesis repository sample

The real repository was indexed without changing or adding annotations to its
source. At the snapshot used for this checkpoint (`leanprover-community/
riemann-hypothesis`, `b18c37e`), the reader's lexical pass processed 806 Lean
files and 29,725,849 source bytes in about 2.6 seconds in the local Node
runtime. It found 22,413 named declarations: 17,584 theorem/lemma declarations,
4,829 definitions, no source-level `axiom`/`constant` declarations, and five
visible `sorry`/`admit` markers. These counts describe the scanner, not
elaboration, proof validity, or independence from imported axioms.

The reader finds `riemannHypothesis` in `src/Main.lean` and links the file's
imports. That public theorem is a short application of `New.grh`; the central
proof declaration is `New.grh` in
`src/New/Reduction/OneSidedBound.lean`. The imported source is shown and
selectable, but its proof is not yet rendered as a normal Chinese proof. The
legacy `Challenge.lean` also contains a visible `sorry` in its own
`riemannHypothesis` declaration; the index marks that declaration separately
and does not conflate it with `src/Main.lean`.

This gives the project-level path—open directory, inspect Lake metadata,
search declarations, follow local imports, and jump to source—but does not
meet the principal A2/A3 acceptance test of a faithful, source-aligned Chinese
proof. A next implementation needs Lean's project-aware server and elaborated
declaration data, plus narrative reconstruction that retains dependencies and
marks all unresolved proof obligations. It must not turn the source index's
keyword counts into proof-status claims.

## Tychonoff: confirmed library routes

The pinned Mathlib dependency in the Riemann-hypothesis repository is
`leanprover-community/mathlib4@31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Its `Mathlib/Topology/Compactness/Compact.lean` source contains
`compactSpace_generateFrom`, the open-cover form of Alexander's subbasis
theorem: a cover by members of a generating subbasis must have a finite
subcover. It also contains `compactSpace_generateFrom_of_compl_mem`, a
specialized FIP corollary whose generating family is itself closed under
complements. That extra hypothesis does not hold for the ordinary product
subbasis when the factors are arbitrary compact spaces, so the FIP corollary
cannot directly serve as the Tychonoff proof. The faithful route is to apply
the open-cover theorem to the coordinate-cylinder subbasis and prove its
finite-subcover condition from compactness of each factor: a cover with no
finite subcover would give, in each factor, a family of closed coordinate
sets with the finite-intersection property. Compactness gives one point in
each factor's intersection; choice assembles these into a product point
outside every cover member, a contradiction. The source inspected is
[here](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Topology/Compactness/Compact.lean).

Mathlib also has `isCompact_pi_infinite` and `isCompact_univ_pi`. The former
proves compactness of a dependent product by using ultrafilter convergence and
the product neighborhood filter; the latter calls it. That is a valid library
route, but it does not preserve a user's Alexander-subbase proof narrative.
The Tychonoff acceptance sample must use `compactSpace_generateFrom` and
prove the coordinate-cylinder finite-subcover obligation above. LeanDuet has
not completed that sample yet; it must not call `isCompact_pi_infinite` and
describe the result as the user's proof.

## Related work and reuse decision

- Ranta's type-theoretical grammar work motivates a compositional layer in
  which mathematical phrases have syntactic categories and typed meanings;
  quantifier scope and anaphora matter to meaning. This supports keeping
  LeanDuet's object identities, binder scopes, and dependency graph below the
  authored Markdown text. It does not supply a Chinese-to-Lean translator.
  See [Type theory and the informal language of mathematics](https://ncatlab.org/nlab/files/InfLang.pdf)
  and [Type-Theoretical Grammar](https://academic.oup.com/book/53885).
- Naproche accepts LaTeX documents with a controlled natural mathematical
  language and checks their formal content. Its literate document workflow
  and the separation of narrative from proof obligations are useful design
  references; its input is still a controlled language and it is not a
  drop-in parser for unrestricted Chinese or Lean proof terms. See
  [Naproche](https://naproche.github.io/) and its
  [publications](https://naproche-net.github.io/publications.html).
- Grammatical Framework and Informath model multilingual grammar and
  structured semantics, which is relevant to typed, partial mappings and
  language-specific realization. Their grammar and runtime components have
  component-specific licenses. The Informath repository and Naproche
  repository have no root `LICENSE` file exposed through the GitHub contents
  API snapshot checked for this note. No code is copied from either project;
  a future dependency or code reuse needs a package-level license review.
  See [GF](https://github.com/GrammaticalFramework/gf-core) and
  [Informath](https://github.com/GrammaticalFramework/informath).
- The Mathlib source itself documents the exact Alexander API and the
  ultrafilter-based product proof at the pinned revision. We use those source
  declarations as verified targets, not theorem-name guesses.

No external renderer or parser was added. The Markdown preview uses a small,
presentation-only LaTeX subset and safe MathML construction; unsupported
formula source is retained and displayed verbatim. This is a source editor and
reader foundation, not a general TeX engine or a natural-language formalizer.
