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

The browser index by itself is a file reader and lexical index, not a Lake
project loader. Until the user explicitly extracts a selected theorem, it does
not load `.olean` files, run a build, elaborate a declaration, query the Lean
server, reconstruct a proof term, or check that declaration's imported
dependency closure. The whole project remains marked as not checked after a
single theorem is extracted. `axiom` and `constant` declarations are shown as
assumptions; visible `sorry` and `admit` tokens are called out. A source scan
cannot establish that a theorem is free of indirect axioms, custom
elaborators, or hidden proof holes.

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

## On-demand imported theorem extraction (experimental)

Start the local backend with the project directory:

```sh
python server.py --project /path/to/project
```

Open that same directory in the browser, select a theorem or lemma, and choose
**Extract elaborated proof structure**. The browser sends the selected relative
path, qualified declaration name, and a SHA-256 digest; it does not send source
text for execution. The backend checks the digest against its configured
project, builds only the selected module and its Lake dependency closure with
`lake build +Module`, then imports the module and asks Lean's elaborator for
the stored theorem value. It emits a depth-bounded typed occurrence tree and
runs `#print axioms` on that declaration. A project file changed during the
build is rejected and must be re-indexed.

The returned reader is a separate view; the source pane remains read-only and
still shows the selected declaration. The generated Chinese reading uses the
existing type-driven vocabulary over the actual elaborated term. It is not a
reconstruction of the original tactic sequence or a polished textbook proof.
The imported theorem value does not retain original tactic ranges; in this
view, the selected declaration range is its only source association.

## Source-level tactic tracing (experimental)

For a selected theorem, **Trace source proof steps** asks the local backend to
build its module and re-elaborate a temporary copy of the selected source file.
The copy preserves the original imports, earlier commands, namespaces,
sections, notation, and declaration text; it inserts the trace adapter after
the Lean header and wraps only the selected theorem command. The configured
project file is never rewritten. A SHA-256 check rejects changes to the
selected source during the operation.

Lean's resolved InfoTree observations include tactic syntax, source ranges,
goals before and after a step, local context, and recorded references. Ranges
are mapped back through the inserted adapter and command prefix to half-open
UTF-8 byte offsets in the browser's original source. Opening a trace row selects
and scrolls the matching text in the read-only source pane. A separate
`#print axioms` audit supplies the declaration's transitive axioms and marks
`sorryAx` as unfinished.

This is source provenance, not prose reconstruction. A tactic row may cover a
nested block or expose no useful expression; opaque rows remain tied only to
their syntax range. Term-style proofs may have no tactic observations. The
adapter can fail on project-specific elaborators or a module whose syntax
conflicts with the injected command; it does not silently substitute an
imported proof-term range. Re-elaborating the selected whole file can take
time, and it is not run on each keystroke. The temporary file stays beside the
selected source to preserve directory-relative resources, but its basename
differs, so custom macros that inspect `__FILE__` may behave differently. A
source trace still does not align Chinese paragraphs or determine the author's
intended mathematical explanation.

The backend reports the transitive axiom list. A declaration whose list
contains `sorryAx` is marked unfinished. Other axioms remain visible for
review; a successful elaboration alone does not establish that imported
assumptions are mathematically justified. The project status badge continues
to say that the project as a whole was not checked.

This route requires the exact source tree to match between the browser and the
`--project` path and a working Lean/Lake installation. It can build the
selected module and its dependency closure on demand, which can take time for
large libraries; it does not build every project module. `lake build` and Lean
elaboration are local computations, not sandboxed execution. Use trusted
projects only. The 300-second module-build and source-re-elaboration timeouts,
180-second imported-term inspection timeout, 8 MiB selected-source limit and
2 MiB proof-tree/trace limits are explicit current prototype bounds.

The end-to-end fixture builds and imports declarations from a small Lake
project, including a theorem that uses a cross-file helper, a local `have`,
and a type-class binder. The source-trace browser check also opens a fixture
theorem, captures its InfoTree row, and verifies that clicking the row selects
the original `exact` source. The pinned Mathlib integration also imports
`IsCompact.inter_iInter_nonempty` from the actual Mathlib 4.19 source tree
and checks that Lean emits a transitive axiom audit. The browser-only RH
acceptance opens the unadapted project in Chromium. The selected-module
extraction workflow is pinned to the current upstream snapshot. These cases do
not yet meet the polished A2/A3 narrative and prose-to-source alignment
acceptance criteria.

## Evidence-cited Chinese reading draft (experimental)

For a selected theorem, **Read Chinese proof** combines local structural
extraction and the optional Chinese narrative in one action. Alternatively,
after extracting a selected declaration, **Draft Chinese reading** can ask
the configured AI provider for a paragraph-based Chinese draft. The request
requires a separate browser confirmation. It contains only the selected
declaration's source excerpt (including its doc comment when part of the parsed command),
the imported Lean proof-term nodes, that declaration's InfoTree observations,
and its transitive axiom list. It does not send other project files. The
source digest is checked again while the evidence packet is built. The exact
command extent is obtained from Lean's syntax range and mapped back to the
original UTF-8 source; if no range is available, the provider request is refused.

The packet is capped at 96 KiB. If the selected source, term or trace exceeds
that budget, the backend drops lower-priority trace/term nodes or shortens
the source excerpt, marks coverage as partial, and requires the draft to
disclose the omitted evidence. Individual clipped text fields, omitted proof
arguments, and shortened goal contexts also mark coverage as partial, even
if the packet remains within budget. Term evidence includes binder visibility,
reference types and bounded, node-local context records with type/value
dependencies. Local indices are not global object identities; identical names
or indices in different branches must not be identified automatically.
Omitted local context or hidden dependencies are also flagged as partial.
Citations must name an evidence ID produced by
LeanDuet; the UI can jump to the cited source range or proof-term node. Unknown
evidence IDs are rejected. If the axiom audit reports `sorryAx`, the backend
also rejects a draft that does not explicitly disclose the unfinished proof.

This draft is not a theorem checker or a proof of prose fidelity. Lean
elaboration validates the original declaration value; it does not validate
that each Chinese sentence faithfully expresses the intended mathematical
argument. The structural Lean reading and axiom panel remain visible if no AI
provider is configured or a request fails. Set
`LEANDUET_AI_URL`, `LEANDUET_AI_MODEL`, and optionally
`LEANDUET_AI_KEY` as described in [Configuration](CONFIGURATION.md).
This remains an opt-in manual reading step; opening a project does not
automatically send its source to an AI provider.

## Unadapted Riemann-hypothesis repository sample

The real repository was indexed without changing or adding annotations to its
source. At the earlier measured snapshot (`leanprover-community/
riemann-hypothesis`, `b18c37e`), the reader's lexical pass processed 806 Lean
files and 29,725,849 source bytes in about 2.6 seconds in the local Node
runtime. It found 22,413 named declarations: 17,584 theorem/lemma declarations,
4,829 definitions, no source-level `axiom`/`constant` declarations, and five
visible `sorry`/`admit` markers. These counts describe the scanner, not
elaboration, proof validity, or independence from imported axioms.

The current reproducible browser and selected-module workflows are pinned to
upstream commit `3c4390f22a75b8bb51188586c5d7b42efd908d73` (the upstream
main head observed on 2026-11-29). The browser acceptance checks that this
unadapted snapshot still exceeds 800 Lean files and 22,000 declarations and
prints its exact observed counts; it also navigates the same named declarations.
The earlier `b18c37e` counts above remain a separately measured performance
baseline rather than a claim about the newer checkout.

The reader finds `riemannHypothesis` in `src/Main.lean` and links the file's
imports. That public theorem is a short application of `New.grh`; the central
proof declaration is `New.grh` in
`src/New/Reduction/OneSidedBound.lean`. The imported source is shown and
selectable. A repeatable Chromium acceptance test opens the unmodified
snapshot, checks that the current project remains above the large-project
thresholds, jumps from the public
statement to `New.grh`, selects the theorem's actual source range, and keeps
the legacy `Challenge.lean` sorry visibly separate. The selected theorem is
not compiled by this browser-index test. The legacy `Challenge.lean` also
contains a visible `sorry` in its own
`riemannHypothesis` declaration; the index marks that declaration separately
and does not conflate it with `src/Main.lean`.

This gives the project-level path—open directory, inspect Lake metadata,
search declarations, follow local imports, and jump to source. The experimental
extraction path now builds one selected module, obtains the stored elaborated
proof term, displays a bounded type-driven reading, resolves visible theorem
references back to the project index, and prints the transitive axiom list.
The selected-modules RH workflow tests `riemannHypothesis` and `New.grh` at
the pinned project revision. Even when that passes, it will
not meet the principal A2/A3 criterion: the reading remains a partial
proof-term explanation, not a polished, author-faithful Chinese proof with
tactic-to-paragraph alignment. The index's lexical counts remain separate from
proof-status claims.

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
An independent Tychonoff sample now lives in
`research/tychonoff/TychonoffAlexander.lean`. It uses
`compactSpace_generateFrom`, proves the coordinate-cylinder finite-subcover
condition factor by factor, and assembles a product point using choice. The
exact Mathlib-pinned workflow passed and reports `[propext, Classical.choice,
Quot.sound]`; it rejects direct calls to `isCompact_pi_infinite`,
`isCompact_univ_pi`, and `Pi.compactSpace`, and reports no `sorryAx`. Its
paired Chinese document is an independently written development sample, not a
quotation from Zhang Dexue, and neither document was generated from the other.
This verifies the proof route but does not show that LeanDuet can translate
free Chinese text or synchronize the two documents.

## Editing Chinese and LaTeX documents

Choose **New math document** from the Explorer rail, or open a `.md` file.
The left editor accepts ordinary Chinese, Markdown, Unicode mathematics and
LaTeX. **Source** edits the Markdown directly, **Split** shows the live
rendering beside it, and **Reading** emphasizes the rendered document. Click a
rendered formula to edit its LaTeX source; the editor writes the change back
into the same Markdown document. Workspace save and Markdown export preserve
that authored document independently of the Lean source.

The collapsed **Proof structure candidates** panel runs a deterministic,
local first pass over the current document. It records source-ranged cues such
as theorem/proof boundaries, assumptions, object introductions, references,
goal reductions, finite-intersection statements, choice, contradiction and
proof closure. It also stores formula source ranges and, when the small formula
parser can parse an expression, an untyped Lean-expression candidate labeled
as not inserted into Lean code. Inline and display-math blocks use the same
candidate path and source ranges. Clicking a row selects its exact original
text in the left editor. Formula names and
types, omitted premises, object identity, quantifier scope and proof validity
remain unresolved obligations; the panel always reports zero generated Lean
code and no Lean verification.

The current Tychonoff authoring fixture is the independently written
`research/tychonoff/TychonoffAlexander.md`; it is not Zhang Dexue's textbook
wording. The parser recognizes surface cues in this proof and renders common
product, projection, intersection and set-difference notation. It does not
formalize the prose, reconstruct hidden steps, or assert that the checked Lean
sample was generated from the Chinese text. This panel is an inspectable
discourse representation beneath ordinary Markdown input, not a controlled
language users must learn.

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
- Dedukti's λΠ-calculus modulo theory is useful as a reference for proof
  interoperability and explicit translation between logical frameworks. It
  does not provide a reason to replace Lean's native elaborator or to route
  ordinary mathematical prose through a second proof checker; Lean remains
  the final type-checking boundary for this project. See the
  [Dedukti tutorial](https://github.com/Deducteam/Dedukti/blob/master/TUTORIAL.md)
  and its [logical-framework paper](https://arxiv.org/abs/2311.07185).
- Lens laws such as GetPut and PutGet offer a useful contract for editing a
  generated view while retaining source context. A mathematical prose/Lean
  relation is partial and many-to-many, so it cannot satisfy a global
  one-to-one round trip. LeanDuet should apply local contracts only where an
  object identity and dependency context are stable, and preserve both drafts
  when a conflict or unresolved interpretation prevents a safe update. The
  incremental bidirectional-transformation literature is a design reference,
  not evidence that the editor already implements a general lens. See
  [Incremental Updates for Efficient Bidirectional Transformations](https://mengwangoxf.github.io/Papers/ICFP11.pdf).
- Lean's own [language-server implementation notes](https://github.com/leanprover/lean4/blob/master/src/Lean/Server/README.md)
  and `InfoTree` utilities are the preferred source for project-aware
  references, ranges, local context, and elaboration observations. InfoTree
  evidence is captured during elaboration; an imported declaration's stored
  proof term alone does not recover original tactic ranges.
- The Mathlib source itself documents the exact Alexander API and the
  ultrafilter-based product proof at the pinned revision. We use those source
  declarations as verified targets, not theorem-name guesses.

No external renderer or parser was added. The Markdown preview uses a small,
presentation-only LaTeX subset and safe MathML construction; unsupported
formula source is retained and displayed verbatim. The discourse analyzer
reuses the project's bounded formula parser; it is not a general TeX engine or
a natural-language formalizer.

The structural Chinese reading action does not call a provider. It uses the
existing imported proof-term renderer. The separate optional AI narrative
still requires explicit consent and configured credentials. The structural
reading is not yet a fluent, complete reconstruction of arbitrary proofs.
