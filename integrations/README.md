# Native evidence and optional language adapters

The default path needs no model, GF service, Mean installation or Informath
binary. LeanDuet still targets Lean 4.19.0. All source execution, including
optional exporters, is for trusted local files.

See [checked paragraph edits and mathematical results](paragraphs/README.md).

## Where data flows

1. Markdown and delimited mathematics enter `math-discourse.mjs`,
   `math-formula.mjs`, `natural-draft.mjs` and `document-compiler.mjs`.
   The existing scope graph, draft identity reconciliation, open obligations
   and native document sessions own edits. `Scoped.lean`, `Dependent.lean`
   and `TMN.lean` retain their formal substitution, interpretation and
   proof models. They are not runtime parsers.
2. The local project environment chooses the imports, revision and Lean
   worker. Declaration signatures and exact application plans go through
   `semantic.py` and `Extract.lean`. LibrarySearch remains a bounded source
   of candidates. `expression-realizations.mjs` handles notation and
   `proof-route-realizations.mjs` checks the selected route.
3. Kernel judgments retain levels, local slots, original terms and types.
   A recursive application can now include `applicationInfo`. Lean calls
   `getFunInfoNArgs` on the actual head, including local functions, for the
   applied prefix. Its bounded telescope supplies zero-based backward and
   result dependencies. We instantiate each domain with the preceding
   arguments, check types by definitional equality, and ask whether the
   domain is a proposition. A proposition passed as a parameter is distinct
   from a proof. An instance can itself be a proof. Visibility and proof
   edges are therefore independent. The unbounded declaration telescope
   is still used for planning whole applications.
4. Browser reconstruction checks scope, dependency indices and proof-edge
   coverage. Explicit null means unavailable, e.g. more than 128 arguments
   or an abstract result that becomes a function after specialization.
   Only legacy snapshots without the field use the local syntactic preview.
   Compact benchmark projections are unchanged. Transport uses
   `proof-context-transport.mjs`, never a pretty-printed variable name.
5. Inspect a recursive proof in the workbench. For flat sequences of
   supported inference citations the text can be edited and staged as a
   replacement. The ordered premises and rules must survive parsing. A
   staged term is a candidate. The normal Lean check and explicit apply
   remain separate. The standalone patch exporter still has restrictions
   on universe-polymorphic theorems. The integration test re-elaborates
   the entire declaration and compares universe, context, term and type.
6. InfoTree records UTF-8 ranges and pre/post states. Under each tactic,
   `goalChanges` relates a before index to visible after indices through
   actual assignments, including a delayed introduction. Introduced and
   removed slots are computed by FVarId within those two local contexts.
   Unassigned goals have no edge. An empty target list with closed=false
   means unresolved. Conflicting wrapper observations give null. These
   are local transitions, never a global argument ordering or stable IDs.

## Reproduce

Run all commands from the repository root unless noted. Start with
`node --test tests/*.test.mjs`, `python -m unittest discover -s tests`,
`python tests/kernel_rule_bridge_integration.py` and
`python tests/semantic_integration.py`. See the root CI for project tests.
Optional adapters are source-checkout experiments. No upstream executable,
PGF runtime, Mathlib checkout or alternate toolchain ships in the package.

### Informath

Use the source revision below and the [0.5 release](https://github.com/GrammaticalFramework/informath/releases/tag/informath-0.5).
Extract Informath-grammars-0.5.tgz into its share directory and install
RunInformath-0.5-linux-x86.tgz separately. Tested SHA-256 values for the
grammar and Linux tarballs, respectively:

    6e2a6eec60108eec3a6dba8a63888eae3001f6124213eae0633058e1567c487c
    9a8936f1861abff70abd360f02fca68189e57dc8caafb65f09de4ccba4208c89

```sh
export LEANDUET_INFORMATH_ROOT=/absolute/path/to/informath
export LEANDUET_INFORMATH_BIN=/absolute/path/to/RunInformath
export LEANDUET_INFORMATH_TOOLCHAIN=leanprover/lean4:v4.36.0
python integrations/check_informath.py
```

The last variable selects an installed elan toolchain in the subprocess.
With standalone binaries, point the BIN variable to a wrapper that prepends
the 4.36 bin directory to its PATH and invokes RunInformath. The parent
stays on 4.19. The upstream Export.lean uses String.ofList and
String.Pos.Raw.extract, which failed here on 4.19. The adapter sets
INFORMATH_ROOT, uses a disposable export directory and retains a theorem
manifest and source digest alongside the full narrative.

Run Informath, select the body of the conjunction example on the same
revision, and inspect its recursive proof in Chinese. The adapter compares
one natural deduction table, one assumption and ordered andEl/andEr/andI
references to native occurrences. It rejects swapped lines and wrong rules.
The Chinese wording uses the existing language pack and native types.
The result does not certify the informal formulas, general proof folding,
tactic alignment or equivalence of two Lean environments. Multi-file
projects and additional tables remain unsupported.

### Mean

The isolated MIT port adapts the definition/theorem macros, natural number
quantifiers, recursive rendering and expression checks from Syntax, Render
and RoundTrip. Its command keywords never enter user projects.

```sh
cat integrations/mean/MeanFragment.lean integrations/mean/example.lean.txt > /tmp/DuetMean.lean
lean /tmp/DuetMean.lean
```

Run `python integrations/mean/check.py` to project two definitions and two statements through the document compiler. Statements remain open until a proof is supplied. The four LEANDUET_JSON records carry expression text and the original
declaration name. Parsing and re-elaboration check inferred type, binder
visibility and definitional equality. This fragment does not compare
proof terms or all declaration metadata. The full upstream library
requires Mathlib and Lean 4.35.

### GF

Use GF 3.12 with RGL 20260403 (alltenses and prelude on GF_LIB_PATH).
The Chinese concrete syntax uses StructuralChi's noun-phrase conjunction.
Build the small grammar with the native compiler and use a separately
installed TypeScript runtime. The following Node 24 command makes the
upstream type-only import explicit in a disposable copy.

```sh
cd integrations/gf
gf -make -f json DuetEng.gf DuetChi.gf
echo 'p -lang=DuetChi "由 hab 和 hbc 及等式的传递性"' | gf --run Duet.pgf
sed 's/^import \* as JSON/import type * as JSON/' "$GF_TYPESCRIPT/src/index.ts" > /tmp/gf-runtime.ts
node check.mjs /tmp/gf-runtime.ts
```

The TS adapter uses parseTree because this revision's variadic Fun
constructor drops its first argument. It normalizes quoted identifier
literals before reparsing. Fourteen inference rules pass both directions in
Chinese and English. “取 h 的一项” keeps both conjunction eliminations.
`planGFCitations` feeds each reading to the existing typed planner, then
the caller applies plans in Lean and uses `resolveCheckedConcept`.
The remaining GF sentence forms are syntax probes with one-token formula
slots. The small browser runtime is injectable and offline. The native
compiler remains a build tool. Neither executes as part of normal startup.

For local editor use, run `node install.mjs "$GF_TYPESCRIPT"` in integrations/gf
after the GF build with Node 24. Restart the local workbench and enable
GF in the typed editor. The generated grammar and LGPL runtime stay in
web/local-gf and are excluded from version control and packages.
Turn GF off to use the built-in grammar. Rebuild after upstream changes.

### MathGloss

```sh
python integrations/mathgloss/import.py "$MATHGLOSS/data/database.csv" b8f659605486f80f2816515f525af2c395c711fa --reviewed
```

Omit --reviewed to obtain the full candidate list (298 eligible rows at
this revision). The seventeen reviewed pairs include Chinese terms, symbols,
conditions and related QIDs. Use `lookupConceptResources(resource, query,
fetchSignatures)` in typed-concept.mjs with the current document signature
service. Importing Mathlib.Topology.Compactness.Compact at Mathlib v4.19.0
linked Continuous and TopologicalSpace, leaving MetricSpace and
IsTopologicalGroup unresolved. Even a linked signature is only a candidate.
For example the general Q207643 label and the more specific
ContinuousLinearMap link must not justify treating a linear map as continuous.

### Gauss and source evidence

[Recorded run](gauss-whole-path.json) uses the pinned disposable Mathlib
checkout described in [the experiment](../research/gauss-reference/README.md).
The six statement comparisons succeeded. Independent proof alpha comparison
and matching paths gave one alignment of 168 ports for the rename. The
extracted step and pairing cases remained unresolved. No source range
or high-level assertion correspondence follows from this count.

## Source and integration decisions
These are source inspection pins. The tested release binaries and their versions are listed above. Unselected projects were inspected, not installed or benchmarked.

| Upstream revision | License | Source or test entry points | Decision |
|---|---|---|---|
| [mean bcc6b85b](https://github.com/edemaine/mean/tree/bcc6b85b59e29c9209ecbd0024e413f6e201571c) | MIT | Mean/Syntax.lean, Render.lean, RoundTrip.lean, test.py | Port only the checked expression fragment. No Mathlib 4.35 dependency in the editor. |
| [informath 4d76732a](https://github.com/GrammaticalFramework/informath/tree/4d76732acb31f91d36abb37846ca01f38f452788) | BSD-3-Clause with third-party exceptions | scripts/lean/Export.lean, mapping.tsv, src/InformathAPI.hs, ProofText.hs, share/nd.dk, scripts/lean/tests | Use the binary and exporter independently. Keep Dedukti as supplementary evidence. |
| [gf-core 4ffebc77](https://github.com/GrammaticalFramework/gf-core/tree/4ffebc771ea050250d3cc61ff7354b03a121a7e3) | GPL compiler, LGPL/BSD runtime | src/runtime/haskell/PGF.hs, compiler output, testsuite | Build and cross-check PGF outside the server. |
| [gf-rgl 00759dab](https://github.com/GrammaticalFramework/gf-rgl/tree/00759dabaf62b7ace86fe1d191bb21f512b6c0fe) | LGPL/BSD with grammar API exception | src/chinese/StructuralChi.gf, ResChi.gf, ParadigmsChi.gf | Reuse the Chinese conjunction. No lexicon redistribution. |
| [gf-typescript af978f4d](https://github.com/GrammaticalFramework/gf-typescript/tree/af978f4d0ca9bf084ab188f50d9fbdf579b7d4c7) | LGPL-3.0-or-later | src/index.ts, pgf-json.ts, test/grammars | Inject separately into the optional editor. No runtime bundle. |
| [verbose-lean4 ea52f4bf](https://github.com/PatrickMassot/verbose-lean4/tree/ea52f4bf6c60d986cb3fa2a5b7d7a8429b886eed) | Apache-2.0 | Verbose/English/Fix.lean, Assume.lean, Claim.lean, Lets.lean, Examples.lean | Adapt typed and bare Fix/Assume into existing scoped introductions. Keep existing witness, cases, chain and local fact operations. No dependency on its Lean 4.31 macros or automatic tactics. |
| [MathGloss b8f65960](https://github.com/MathGloss/MathGloss/tree/b8f659605486f80f2816515f525af2c395c711fa) | MIT repository, check linked sources separately | scripts/building/build_database.py, data/database.csv | Import exact URL fragments and QIDs. Preserve ambiguous labels. |
| [paperproof 86dd2b80](https://github.com/Paper-Proof/paperproof/tree/86dd2b804aec63768b6f2359f570c912abfdbf06) | MIT | lean/v4.27.0/Paperproof.lean, lean/Tests.lean | Adapt assignment-based transitions and common-goal exclusion to existing InfoTree capture. Avoid coupling to the extension or its 4.29 RC pin. |
| [LeanDojo 7a9f600b](https://github.com/lean-dojo/LeanDojo/tree/7a9f600b250a89a62e991c05ffe81ba033018e6e) | MIT | traced_data.py get_premise_full_names and get_premise_definitions, tests/data_extraction | Useful for offline corpora. Avoid whole-project tracing and converting its 4.20 snapshots into editor identities. |
| [LeanInteract 768e18eb](https://github.com/augustepoiroux/LeanInteract/tree/768e18ebcb5c7ec34d308768a785389eeac37798) | MIT | src/lean_interact/server.py, tests/test_server.py | Session cache and restarts overlap NativeDraftWorker. A second Python session owner could mix environment revisions. |
| [repl 2fcea873](https://github.com/leanprover-community/repl/tree/2fcea87375902135ed734335dfbe21f2025ce548) | Apache-2.0 | REPL/JSON.lean, Main.lean, Snapshots.lean, test | Commands and proof steps use session-specific indices. Retain the existing LSP worker instead of a second 4.38 RC state store. |
| [doc-gen4 d419356b](https://github.com/leanprover/doc-gen4/tree/d419356b254f443bf2d82e33da6b5b9f09325965) | Apache-2.0 | DocGen4/Process/Analyze.lean, DocInfo.lean, DB.lean, test | Potential offline documentation index. Generated pages cannot substitute for signatures in the active file, and the checkout targets 4.38 RC. |
| [ProofWidgets4 1e899575](https://github.com/leanprover-community/ProofWidgets4/tree/1e899575261fdacba2dfae571817964af264aee9) | Apache-2.0 | ProofWidgets/Component/HtmlDisplay.lean, Demos, test | Infoview RPC would require a 4.38 RC client bridge. Keep standard browser rendering and source navigation. |
| [MathlibExplorer 1bc55858](https://github.com/Crispher/MathlibExplorer/tree/1bc55858d64952cf3b3992e589c9f6a6b25510ef) | No top-level license found | script/gen_graph.py, release data | Import graph layout via NetworkX does not supply proof dependencies. Do not redistribute assets. |
