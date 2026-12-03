## Multi-proof documents and project selections (2026-12-03 UTC)

[PR #145](https://github.com/Liangebra/leanduet/pull/145) is on
`cloud/multi-proof-documents`, stacked on [PR #144](https://github.com/Liangebra/leanduet/pull/144).

- **Named proof sections, `3389153`.** Separate named scoped theorem
  sections in one Markdown file share a Lean source file. In the browser
  regression, the first proof offers two projections and the second cites
  the first theorem. The editor checks and audits both named declarations.
  Duplicate names or unresolved sections block the combined output.
  Unit checks cover UTF-8 Lean ranges and original document ranges.
- **Project reading and selection, `1dce61d`, `42081ee`.** The file
  explorer reports native reading progress per file and remembers selection
  across path filters. The browser regression selects proofs in different
  subdirectories, then exports them together with generated Lean files.

The file checker distinguishes placeholder tokens in Lean code from the
same words in comments and strings. The browser test checks and exports a
manually annotated proof, and Lean 4.19.0 independently rejected an actual
unfinished tactic while accepting the documented proof.

Reproduce with `python tests/file_workspace_browser.py` and
`node --test tests/document-compiler.test.mjs`. The pinned RH and Mathlib
scenarios use the commands below. The current authoring grammar is bounded
to explicit proof contexts and cited inferences. Extending semantic
coverage and full-project throughput remains open.

## Codex Cloud file workspace (2026-12-03 UTC)

[PR #144](https://github.com/Liangebra/leanduet/pull/144) uses
`cloud/file-workspace` and is stacked on #143. The editor mounts an explicit
local folder, edits arbitrary Lean or Markdown source without requiring a
controlled-language parse, and reuses the existing scoped compiler and native
Lean proof extractor for conversions.

| Milestone and source commits | Reproduction and verified behavior | Scope and next work |
| --- | --- | --- |
| Mounted file editing and paired project exports · `c8709e9`, `d2ee016`, `0ddafbe` | `python tests/file_workspace_browser.py`. A real Lake fixture verifies creation, side-by-side counterparts, Markdown and Lean saves, conflict recovery, source jumps, two linked Lean-to-Markdown readings, and a ZIP containing two Markdown-to-Lean modules that build with a cross-file import. | Files are edited under the mounted directory. Lean readings cover supported public theorem/lemma occurrences; per-file results and incomplete proofs are reported. Further work is richer reversible editing from proof occurrence evidence. |
| Native scoped authoring · `93d5d7f`, `0a4b427` | `python tests/scenario_browser.py ../riemann-hypothesis --scenario compact-choice` and `python tests/alexander_composition_integration.py ../riemann-hypothesis`. Qualified citations, instance and universe binders, and multiple imports work through the existing graph. Mathlib verifies the generated compactness and choice argument; the composed harness uses the three generated lemmas. | The harness still defines the closed complement family and transports the finite intersections in Lean. The editor can compile bounded explicit proofs with these generic declarations. |
| RH workspace export and packaging · `0a4b427`, `9b0b2b2`, `b339834` | `python tests/scenario_browser.py ../riemann-hypothesis --scenario rh-archive`. The real RH project ZIP contains the unmodified valuation proof's reading and a separate report-bearing Markdown file for definitions-only `Statements.lean`. Docker includes the workspace backend. macOS archive smoke uses the launched server's actual address and waits for it to become ready. | The full RH source-build job runs separately and should be checked at the live head. One extracted proof and a definitions-only file were verified for this export. |

Additional browser coverage keeps an explicit proof interpretation when
switching files, exports that choice from an inactive document, and verifies
that an incomplete Lean theorem is listed without counting it as an extracted
proof. File reading shares one Lean process and module preparation for up to
eight declarations, while audits remain attached to each declaration.

For the full reproduction, use the pinned RH checkout and cache commands in
the prior checkpoint, adding `Mathlib.Data.Set.Finite.Basic` and
`Mathlib.Topology.Compactness.Compact` to the targets. Then run:

```sh
python tests/file_workspace_browser.py
python tests/scenario_browser.py ../riemann-hypothesis
python tests/alexander_composition_integration.py ../riemann-hypothesis
node --test tests/*.test.mjs
python -m unittest discover -s tests -p 'test_*.py'
gh pr checks 143
gh pr checks 144
```

Remaining editor work includes scaling full-project conversion, binding
markdown inferences to original Lean evidence, and expanding the supported
authoring fragment with native declaration inspection.

## Codex Cloud continuation (2026-12-03 UTC)

[PR #143](https://github.com/Liangebra/leanduet/pull/143) remains stacked on #142. On recovery, head `6883368` passed Tests, the pinned editor scenarios, topology, the independent Alexander proof job, and release archives and container checks. The full RH extraction job [47071797596](https://github.com/Liangebra/leanduet/actions/runs/47071797596) reached its 90-minute limit during the source build, before extraction. Commit `5aa5ac6` raises that job's budget to 180 minutes and retains the source build and audit. The new run still needs confirmation.

- **Finite intersection, `9c21913`.** [The independent Chinese document](../research/tychonoff/FiniteIntersection.md) takes an arbitrary coordinate and finite subfamily. The scoped compiler derives a product point outside those cylinders by classical reductio, projects to the chosen coordinate, and supplies that value as the dependent witness in all corresponding complements. Playwright renames the finite-set hypothesis in the editor before generating and checking the proof. Lean reports `propext`, `Classical.choice`, and `Quot.sound`.
- **Composition, `4abd3c2`.** Explicit declaration names let the two generated documents participate in a single Lean file. [The integration test](../tests/alexander_composition_integration.py) invokes the same document compiler as the editor, then appends a handwritten Lean bridge. It turns the coordinate result into the closed-family finite intersection property, invokes `CompactSpace.nonempty_sInter` and `Classical.axiomOfChoice`, and applies the generated cover contradiction. Lean confirmed the three expected axiom reports. The cover contradiction alone has no axioms, while the finite-intersection and composed proofs use the three standard axioms listed above.
- **Remaining scope.** The integration covers the contradiction for a cylinder cover under explicit compactness, openness, and no-finite-cover premises. The topological subbase reduction remains in the independently compiled Lean sample. Continue by expressing the compactness-and-choice bridge in the document editor with native declaration evidence, then connect the Alexander subbase reduction.

From the LeanDuet root, follow the pinned checkout instructions below, adding `Mathlib.Data.Set.Finite.Basic Mathlib.Topology.Compactness.Compact` to the cache command. Run:

```sh
python tests/scenario_browser.py ../riemann-hypothesis --scenario finite-intersection
python tests/alexander_composition_integration.py ../riemann-hypothesis
python tests/scenario_browser.py ../riemann-hypothesis
node --test tests/*.test.mjs
python -m unittest discover -s tests -p 'test_*.py'
gh pr checks 143
```

The four combined Playwright scenarios, the Mathlib composition, 412 Node tests, and 94 Python tests passed in Cloud.

## Codex Cloud checkpoint (2026-12-03 UTC)

The cloud branch `cloud/proof-scenarios` is [PR #143](https://github.com/Liangebra/leanduet/pull/143), stacked on #142. Base `main` was `2bee4978` and already contains #135 and #136. The live heads and GitHub checks on recovery were:

| PR | Head | Checks observed |
| --- | --- | --- |
| #134 | `8a7f4eebd` | Tests, topology, RH extraction, release archives and container passed |
| #137 | `5c0aa815a` | Tests, topology, RH extraction, release archives and container passed |
| #138 | `756fa6447` | Tests, topology, RH extraction, release archives and container passed |
| #139 | `adec960b3` | Tests, topology, release archives and container passed |
| #140 | `45d450834` | Tests, topology, release archives and container passed |
| #141 | `03a389af8` | Tests, topology, release archives and container passed |
| #142 | `a852f63d7` | Tests, topology, release archives and container passed |

The publish jobs were skipped. Main Tests run [46663847246](https://github.com/Liangebra/leanduet/actions/runs/46663847246) passed. Main Pages run [46663847252](https://github.com/Liangebra/leanduet/actions/runs/46663847252) passed the browser smoke and artifact steps, then failed at Deploy. The job log download returned HTTP 403. This is outside the stacked PR's verification. No base PR was merged or rewritten.

### Reproduce on a fresh Cloud checkout

Use Lean via elan, Python with Playwright Chromium, and Node. From the LeanDuet root:

```sh
git clone https://github.com/leanprover-community/riemann-hypothesis.git ../riemann-hypothesis
git -C ../riemann-hypothesis checkout --detach 3c4390f22a75b8bb51188586c5d7b42efd908d73
(
  cd ../riemann-hypothesis
  lake exe mathlib/cache get Mathlib.RingTheory.Valuation.LocalSubring Mathlib.Data.Set.Basic
  lake build +Lib.General.Algebra.ValuativeIntegrality
)
python tests/scenario_browser.py ../riemann-hypothesis
node --test tests/*.test.mjs
python -m unittest discover -s tests -p 'test_*.py'
```

The upstream checkout pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Cloud used `LEANDUET_CHROMIUM_PATH=/usr/bin/chromium`, and the GitHub job installs Playwright's Chromium. No model provider was configured for the scenario test. The existing disjunction document was first compiled and checked through Lean before the new scoped document support was added.

| Milestone and commit (PR #143) | Reproduction and verified behavior | Boundary and next step |
| --- | --- | --- |
| RH reading `a54108e` | `scenario_browser.py … --scenario rh`. Open the pinned source directory, choose `RingHom.isIntegralElem_iff_forall_valuationSubring`, and use structured Chinese reading. The right editor shows the original file. The left shows the local `h_image` context and a selectable source observation for `exact Subring.integralClosure_le_iff`. Lean reported 77 trace observations and `[propext, Classical.choice, Quot.sound]`. | One supporting proof in the RH project. InfoTree observations are scoped tactic evidence, and the term-derived Chinese has its own structural granularity. Next test a longer analytic proof and reduce noise from implicit elaboration evidence. |
| Alexander cover contradiction `a323e01` | `scenario_browser.py … --scenario tychonoff`. Edit the Chinese and LaTeX to rename the coordinate witness. Generate Lean using the existing graph, then compile and audit the generated theorem. The dependent set has type `Set (X j)`; the final contradiction uses the avoidance premise at `j` and that set. Lean passed with no transitive axioms. | Labeled independent Chinese restatement for the Alexander route. It formalizes the final cover contradiction from explicit premises. The prior finite-intersection and compactness-to-coordinate-choice steps are the next fragment. |
| Ambiguous citations `6c1ac1e` | `scenario_browser.py … --scenario alternatives`. Both projections of `h : P ∧ P` remain selectable, generate distinct proof terms, and independently pass Lean with no axioms under the same telescope. The original wording remains in the editor. | Candidate discovery is bounded by the existing graph. Lean success verifies each proof candidate. Mathematical fidelity still requires connecting the choice to the source evidence. Next reuse native declaration instantiation for less explicitly named mathematical citations. |

Cloud's final combined scenario run passed all three browser cases, 412 Node tests and 94 Python tests. GitHub Actions is enabled on #143, including the pinned editor scenario job. Query `gh pr checks 143` for the latest head before changing the stack.

## Recovery checkpoint (2026-11-30 UTC)

PRs #116 and #117 are merged into `main`; #118 was merged as
`9c2a71fcefb5d11e90344f827622ed22d92699b5` after all exact-head checks passed.
The remaining dependency stack is #119 → #120 → #121 → #122 → #123. Merge only
after exact-head checks pass in dependency order.

- #119 `fb1bb6ebf3e759b04b728af1040b2763671f3fab`: Tests `46408603552` and
  Mathlib `46408603501` passed; its base has been retargeted to `main` after
  #118 merged. Pinned RH extraction `46408603502` was cancelled before
  proof-term extraction; attempt 2 is rebuilding the dependency cache.
- #120 head `8ebcf6058ce464540e88d4ddae0234966a1d9c11`: Tests
  `46423494381` and pinned RH extraction `46423494151` are in progress;
  Mathlib `46423493979` passed. The browser regression now selects the actual
  proposition-valued local binding node after verifying the outline behavior.
- #121 head `ac6dd95d7d8b3479a1776cbce723ffcb76c84aee`: Tests
  `46423759461` is in progress on the new restack; local checks passed 388 Node
  and 47 Python tests.
- #122 head `ab33964380aa76babb7d43c3b8ec3ce2325fc4d9`: Tests
-  `46423956453` and pinned RH extraction `46423956459` are in progress;
  Mathlib `46423956434` passed. Local checks passed 388 Node and 56 Python
  tests.
- #123 source follow-up `919b5d0ecacd358274ade780834a01913beb115d` updates the
  independent Tychonoff prose and checkpoint on top of prior head
  `d49c158bdaa0c32b82decc530786ca7a6d808118`. Its exact-head Tests
  `46425564875`, RH extraction `46425564885`, and Alexander Lean proof
  `46425564893` were started; Alexander proof passed. A metadata-only
  checkpoint commit follows that source commit and has triggered another
  exact-head CI cycle, so query the current branch head before merging. The
  source follow-up contains the complete verified 121,166-byte web/app.mjs blob
  `b8a4eb0e70840f9abbe677265f0e0389a41dff26`. Earlier tests
  `46423054211` and `46423054255` used a superseded browser assertion; runs
  `46424193392` and `46424193432` on the parent head are superseded too.

The published #123 integration source passed 389 Node tests and 70 Python
tests, Python compilation, all web-module syntax checks, and `git diff --check`.
Local Lean/Lake and Chromium are unavailable. No AI provider is configured,
so no actual RH narrative has been generated and reviewed for fidelity. The
Tychonoff browser fixture still checks honest no-candidate handling using
independently written prose; it neither formalizes Zhang Dexue's text nor
claims successful Chinese-to-Lean translation. The prose sample now states
the empty-index case separately and derives factor nonemptiness from the
assumed absence of a finite subcover before using the empty finite intersection
in the FIP argument. Source coverage, proof-term
extraction, Lean checking, and prose fidelity remain separate results.

The current #123 exact-head Tests and RH extraction are from the checkpoint
refresh immediately before this record; any checkpoint-only commit on the PR
branch starts a fresh exact-head run. Always query CI by the live head SHA
before merging. Local test results apply to the source tree and are unchanged
by checkpoint-only commits.

Next: finish #119 attempt 2 and exact-head CI from #120 onward in dependency
order, review and merge only fully validated heads, then continue both
real-use scenarios.

Updated 2026-11-30 (UTC). Historical notes below may contain older heads; this
section is the authoritative resume point.

## Current product state and next work

PR #116 (“Add Markdown authoring and Lean project reader”) merged into `main`
as `abb965a26a33735e6613c4c076d7bee19f51ec13`. It adds the persistent
Markdown + LaTeX document model, source/split/reading views, formula-source
editing, local persistence and Markdown export. It also adds a browser-local
Lean project index and source navigation. The editor does not yet turn
unrestricted Chinese prose into Lean.

PR #117 (“Add independent Alexander proof of Tychonoff”) merged as
`7a1203d3dc17cc0a556ad59199db5b54314ef161`. Its exact-head Tests run
`46263548680` and pinned Mathlib proof run `46263548629` passed. The
independently written proof uses the open-cover form of Alexander's subbasis
theorem, factor-wise compactness, and choice. The transitive axiom list is
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx`. The accompanying
Chinese document is not a quotation from Zhang Dexue and was not generated
from the Lean file. See `research/tychonoff/TychonoffAlexander.md` and
`research/CASE_CORPUS.md`.

The unadapted RH source snapshot `b18c37e` indexes 806 Lean files,
29,725,849 source bytes, and 22,413 named declarations in about 2.6 seconds
in the local Node runtime. A Chromium acceptance opens the directory, follows
the public theorem to `New.grh`, selects its source range, and separately
flags the legacy `Challenge.lean` declaration containing `sorry`. It does
not compile the project or produce a complete Chinese proof. The actual
browser flow is recorded in `research/CASE_CORPUS.md`.

The current follow-up work adds an opt-in, local imported-declaration path:
build only the selected module, obtain Lean's actual elaborated theorem value,
render a bounded type-driven reading, resolve visible references to indexed
source declarations, and report transitive axioms. It also preserves whether
a binder is an instance and whether a local proof binding has proposition
type, so a class parameter is not described as “任取” and a `have` result is
not presented as an arbitrary data `let`. These descriptions remain bounded
inferences from Lean terms, not recovered tactic intent. The prototype must
still be tested against selected RH declarations at the pinned project
revision, and it does not yet provide tactic-to-paragraph source alignment.

PR #118 is open at head `576fe57b1b3309cb69c795ef23a1fd35bfc42349`, pinned to
the upstream RH snapshot observed on 2026-11-29. The exact-head Mathlib run
`46386554794` passed; Tests `46386554634` and selected RH module
build/extraction `46386554671` are running. The browser regression now returns
from the extracted proof detail to the project view before closing the folder.

PR #119 is open at head `bc18904e120e3123da2101c32941bd2fc22f1eee`. It builds
on #118 with InfoTree source observations for the selected declaration,
remaps byte ranges to the original UTF-8 source, exposes goals/context and
references in the project panel, and keeps the transitive `sorryAx` audit
separate. On a real imported RH declaration, the browser test selects the exact
`exact h` source span from nested InfoTree observations. It also adapts the
helper declaration to the selected project's Lean parser version (repository
Lean 4.19 versus RH Lean 4.37). Exact-head Tests `46387477305`, Mathlib
`46387477364`, and RH extraction `46387477276` are running. This is
tactic/source provenance, not a Chinese proof narrative.

External design comparison is recorded in `research/MATHEMATICAL_LANGUAGE_SYSTEMS.md`.
It recommends a partial identity-aware mapping between Lean expressions,
discourse nodes, and Chinese wording; it specifically rejects treating either
Naproche's controlled language or Informath's existing language coverage as
the user's only input route.

No A2/A3 polished proof, free Chinese-to-Lean conversion, or Zhang-textbook
translation is claimed. The browser-verified Markdown/LaTeX editor and
project-folder reader are live on the deployed site; the editor still does
not synchronize document prose into Lean.

Next: finish and review exact-head CI for #118 and #119, then publish #120's
merged dependency tree with the axiom-audit regression and refresh #121. For
the RH flow, inspect the actual rendered source trace against the imported
proof-term tree; neither currently provides a complete polished Chinese proof.
For authoring, continue from the independent Alexander proof route and treat
discourse candidates as unresolved obligations until Lean validates a
generated proof. Do not use `isCompact_pi_infinite` as a substitute for that
route, and do not claim unrestricted Chinese-to-Lean conversion yet.

## Repository state

- PR #109 (“Record proof-alignment corpus validation”) merged as
  `753f37a1a7b5512b2c9054a7ac575ac695d9c291`. It records PR #108's
  checked Lean source-range alignment and keeps independent human review as an
  explicit boundary. Exact-head Tests run `46220265516` passed; merged-main
  Tests run `46221853602` and Pages deployment `46221853670` passed.
- PR #110 (“Bind operation candidates to referenced context identities”)
  merged as `b91c4ebed9498ebf2f3eb65a2bc261c2d8e84940`. On exact head
  `c1aeb33b4da2d6cd55dd13202b3fc442d26ff450`, full Tests run
  `46222695858` and pinned Mathlib run `46222695869` passed. Element
  request candidates now retain identities for referenced local objects and
  do not guess among duplicate names; root proof scopes accept validated
  caller-supplied IDs. This does not implement general node reconciliation or
  two-sided edit conflict resolution. The post-merge Pages deployment `46224323560` and main Tests run
  `46224323562` both passed; the main suite completed all 29 steps.
- PR #111 (“Preserve element-operation choices across binder renames”)
  merged as `ccc86a515c05859f5b537b20be66e0951b37550c`. Exact-head Tests run
  `46225547594` passed on head
  `16b7bf41cdf148aecb10e84be4bcb47bfc63cc3e`. The bounded browser path
  preserves a universal/existential element-operation choice through a binder
  rename and retires it when the property changes. Post-merge main Tests run
  `46227064947` passed all 29 steps; Pages run `46227064944` passed.
- PR #113 (“Verify concurrent edit conflicts preserve both drafts”) merged as
  `4d57aef0239c3dd0d49e2b9fbbe8f5a1286c2b5d`. Exact-head Tests run
  `46227542798` passed on head
  `507bd48efa0d40dd3b56c4102d2059a3a10f7847`. Its browser regression
  confirms that both sync directions refuse overwriting simultaneous edits,
  keep both dirty drafts, and recover them after workspace reload. Post-merge
  main Tests run `46229164138` passed all 29 steps; Pages run
  `46229164141` passed.
- PR #114 (“Test identity across safe proof-row moves”) merged as
  `26b429071b13aa02f2c73d261b87ed2afe19d906`. Exact-head Tests run
  `46229576214` passed all 29 steps on head
  `4667349f3e7504fa6616e5b81b6ad47fc93bc6e5`. The regression swaps two
  independent, explicitly typed proof facts under an unchanged context and
  checks that each object's identity, an explicit `And.right h` choice and an
  unchanged continuation follow their corresponding proof rows. This is a
  bounded safe-move case, not a general correspondence for arbitrary edits.

- PR #102 (“Prove round-trip laws for inverse context reindexing”) merged as
  `66ef46ae29570d0d987525f4195e6dbaded6b228`. Its exact-head Tests run
  `46208152033` passed. The Lean model proves identity, composition and
  inverse round-trip laws for the bounded scoped Nat/Prop syntax, and keeps a
  counterexample showing that a non-injective slot map can collapse distinct
  variables. This is not a proof about the browser's persistent identity
  matcher or dependent contexts.
- PR #104 (“Report ambiguous names in existential source selection”) merged
  as `300c8f21fdb07839271c14b0275e10c7c681a8bb`. Its exact-head Tests run
  `46212026494` passed. The merged-main Tests run `46213226755` and Pages
  deployment `46213226768` passed. Duplicate visible source names now produce
  an actionable `ambiguous-context` status in the editor rather than being
  reduced to `no-supported-match`.
- PR #103 (“Verify browser-generated proof operations against Mathlib”) merged
  as `e79da0490c575f12c43e472814c2bd4e5855c0d7`. On exact head
  `b6fbf4b7b1890004122371285a7596f80bbf930e`, Tests run `46213776465`
  and pinned Mathlib run `46213776472` both passed before merge.
- Earlier merged work and baseline validation records follow.

- PR #88 (“Propagate open case obligations to later proofs”) merged as
  `5e255125244a812d4807ea3ad7ff9c18a53874b3`. Its exact-head Tests run
  `46176111545` passed, including a browser-generated sequential case term
  compiled by Lean.
- PR #91 (“Check dependent existential construction against Mathlib”) merged
  as `15d23bc38a4fa90d5d5aa072eb9769bf92c22901`. Tests run
  `46178002754` and pinned Mathlib run `46178002762` passed.
- PR #90 (“Add submodule addition to Mathlib language corpus”) merged as
  `549906a4aee3102ec1d5c459c82ca045cb09ed6b`. Tests run
  `46178134758` and pinned Mathlib run `46178134753` passed.
- PR #89 (“Preserve open-proof status across nested scopes”) merged as
  `e6f35dedb600ed438ca8693f3db038561b319bd6`. Its exact-head Tests run
  `46180052716` and pinned Mathlib run `46180052781` both passed. Full Tests
  included Node tests, latency/cold-result comparison, Python unit tests,
  Lean models, semantic/search/LSP/interpretation/IR integrations, browser
  smoke, static-browser checks, demo-tree generation and screenshot upload.
- PR #93 (“Centralize identity-based open proof propagation”) merged as
  `126c1f64d888e9f5f570a9fd190a7f6dfde89586`. Its exact-head full Tests run
  `46182728266` passed, including browser smoke, static-browser checks, and
  screenshot upload. No separate Mathlib workflow was triggered because this
  change only centralizes browser scope identity handling.
- PR #94 (“Keep qualified Lean names stable during local renames”) merged as
  `bedf5b8cb8d31d62e5efc08a3a5b0c5389ea5f5c`. Its exact-head full Tests run
  `46185851912` passed. The regression preserves a selected candidate when an
  unqualified local binder is renamed, while a changed qualified theorem name
  retires the old choice.
- PR #64 (bounded Nat induction) and PR #65 (explicit Nat existentials for the
  scoped IR) are merged. Their exact-head Tests and pinned Mathlib runs passed:
  `46142088815` / `46142088884` for #64 and `46125273495` / `46125273505` for
  #65.
- PR #22 is merged. Its exact-head Tests run `45965395531` passed; its
  physical source-line mapping, residual-goal matching and local-object
  lifetime fixes remain part of the baseline.
- PR #94's merged-main push Tests run `46187967094` passed all 29 steps, and
  Pages deployment `46187967101` passed.
- PR #95 (“Cancel stale browser Lean checks on edits”) merged as
  `2ee3b3afa23610554661d2676a43cff4045d3f69`. Exact-head full Tests run `46190505705` passed, including
  the Playwright out-of-order-response regression. That test uses controlled
  synthetic responses to validate UI freshness; it does not use them as Lean
  verification results.
- PR #95's merge triggered main push Tests run `46192648205` and Pages
  deployment run `46192648215`. These are post-merge workflow records,
  distinct from the exact-head PR run above.
- PR #92 (“Refresh semantic checkpoint after scoped proof work”) merged as
  `d08d8711fb840fdce4151d3c488d9600a2204353`. Its exact-head Tests run
  `46192807248` passed. The resulting main Tests run `46194514032` and Pages
  deployment `46194514017` also passed.

## Incremental performance baseline

The CI benchmark in run `46224323562` used Node 22 on a GitHub-hosted Ubuntu
24.04 runner. It took 160 samples per case and deep-compared every session
result with a cold `compileNaturalDraft` result (ignoring only the reuse
counter). These are synthetic latency measurements, not browser end-to-end
latency and not a guarantee for user hardware.

- 16 proof lines and 62 typed locals: cold median/P95 `2.11/3.64 ms`;
  exact replay `1.85/2.88 ms`; a final-premise edit `1.58/2.85 ms` while
  reusing 15 rows.
- 41 lines and 8 nested case levels: cold median/P95 `8.92/10.96 ms`;
  exact replay `1.77/2.41 ms`. A one-branch conclusion edit measured
  `10.27/14.56 ms` with 16 mean reused rows; a source shift plus a
  sibling-preserving edit measured `10.21/12.52 ms` with 8 mean reused rows,
  versus `8.54/9.29 ms` for the cold shifted edit.

Exact replay benefits from caching, but some nested edits cost more than cold
recomputation. The next performance task is to trace cache invalidation and
scope keys across shifted parent proof objects before claiming local-edit speed
ups.

## Proof scopes and open status

The browser evaluator represents child goals and disjunction arms as isolated
lexical scopes. Each local object has an identity distinct from its display
name; parent identities are inherited, sibling objects do not cross, and
child-local declarations are discharged at closure. A branch conclusion must
match its residual goal before the result returns to the parent. This is a
structural check in the supported formula grammar, not Lean definitional
equality.

PR #88 lets an open case result remain visible to later prose. Later proofs
carry a dependency on that result, and the incomplete branch, later branches
and continuation stay represented. PR #89 resolves inherited open bindings
against parent object identities before entering case or child-goal scopes.
Thus a nested binder that shadows an open parent's spelling does not inherit
the parent's status. PR #93 centralizes this resolution and child projection
in `proofScopeOpenIds` and `projectOpenProofBindings`, used by case, child-goal
and local-lemma operations. Ambiguous root names map to no open identity. A
direct hole is `open-obligation`; a structurally
usable proof depending on an open parent object is `depends-on-open`. The
labels describe draft status, not Lean verification or mathematical fidelity.

PR #94 also tightens cross-revision candidate migration: only unqualified
identifier tokens are normalized for a local alpha-renaming. Dotted names such
as `Foo.image` remain fixed. This avoids carrying a choice across a changed
global theorem merely because a local binder acquired the old final component.
Without Lean name resolution, this policy can conservatively fail to preserve a
choice for field notation; it does not claim to distinguish field notation
from a qualified declaration.

PR #104 tests the same-name existential-source boundary through
`createDraftSession().evaluate`: two distinct binding identities with the
same display name remain ambiguous, produce no selected witness operation,
and do not prevent a later independent proof row from retaining its candidate.
The labels for the generalized ambiguous-local-name status are checked in
English, Chinese and Japanese. The evaluator does not guess which binding the
author intended.

The full Tests run exercised direct holes, nested conjunctions, case branches,
a classical reductio binder and a universal binder that shadows an open name.
Lean model and backend integration steps passed. The generated browser term is
still independently validated by Lean; a structural draft marked complete is
not itself an elaboration or kernel-check result.

## Asynchronous Lean check freshness

PR #95 binds each browser check response to its editor revision and request
generation. An edit aborts the browser fetch and releases the check control so
the new revision can be checked immediately. A late response is ignored even
if the transport resolves after abort. The browser regression resolves the old
synthetic response after a newer request and verifies it cannot replace the
current status. This establishes client display consistency, not Lean
verification. Aborting the browser request does not guarantee cancellation of
an already-running Lean subprocess; the backend keeps its existing 30-second
timeout.

## Supported operations and boundaries

The supported scope-aware operations include universal and implication
introduction, intuitionistic negation introduction, explicit contradiction
elimination, binary disjunction elimination, conjunction and equivalence
introduction, explicit existential witnesses, local lemmas, explicit
classical reductio, and bounded induction for an explicit universal Nat goal.
No classical principle is inserted implicitly. Existential elimination is
limited to typed local premises; arbitrary dependent pattern matching and
unrestricted inductive elimination remain unsupported.

A bounded element request can retain both universal introduction and
existential extraction when the typed goal and context support both. Set
restrictions preserve membership obligations and require an explicit type
when the carrier is not known. These operation readings are finite candidates,
not a shared general parse forest. Local definitions, subtype coercions,
unrestricted natural prose and general structure unification are not inferred.

## Mathlib corpus and semantic dependency evidence

The reviewed natural-draft fixtures cover five Mathlib examples: compact
images, subgroup multiplication, linear-map additivity (including a variable
order edit), continuous composition, and submodule addition. The pinned
Mathlib integration compiles generated candidates and checks selected context
and type-class dependencies for these cases. Separate proof-refactoring
fixtures cover derivatives, compact images, submodule addition and dependent
`Fin (n + 1)` witnesses, including local-let shape changes and distinct
same-typed premises. PR #90 checks the cited `h2` identity rather than
same-typed `h1`; PR #91 compiles the bounded dependent existential candidate
against pinned Mathlib.

These are reviewed acceptance examples, not broad natural-language coverage.
Statement matching, candidate structure, context dependency, Lean elaboration,
kernel verification and narrative fidelity remain separate checks. The
curated aliases are not a general mathematical concept ontology.

The scoped typed fragment now has explicit Nat existentials. A separate
bounded browser proof operation handles an explicit universal Nat goal. The
browser-to-IR regression checks the supported formula projection, binder
shadowing and context reindexing against the Lean model. It still excludes dependent domains, arbitrary predicates, open terms
and general Lean expressions.

## Incremental evaluation

PR #86's synthetic benchmark used a 41-line, eight-level nested case fixture
with 160 samples per scenario:

| Scenario | Median | P95 | Mean reused rows |
| --- | ---: | ---: | ---: |
| Cold evaluation | 8.6873 ms | 12.6420 ms | 0 |
| Exact replay | 1.7225 ms | 2.3566 ms | 25 |
| One branch conclusion edit | 9.9603 ms | 10.9856 ms | 16 |
| Cold source shift plus edit | 8.1315 ms | 8.7229 ms | 0 |
| Cached source shift plus sibling-preserving edit | 10.0362 ms | 11.0940 ms | 8 |

These measurements show row reuse, not an end-to-end speedup for edited
cases. Exact replay uses the root-result cache, so its result cannot be
attributed only to branch-row reuse. This synthetic workload does not
establish general browser latency or scaling. The current evaluator rebuilds
the semantic graph after structural edits; further reuse needs cold-result
parity tests for each dependency class. PR #89's latency comparison step
passed for both PR #89 and PR #93, but no new performance numbers are
recorded here.

## Current eight-stage position and next work

The original dependency order in
[`IMPLEMENTATION_ORDER.md`](IMPLEMENTATION_ORDER.md) remains authoritative.
Current work advances from scope/context into bounded identity migration and
local edit preservation; performance reuse and broader candidate solving still
depend on precise object correspondence.

1. PR #22's source-line mapping, residual-goal matching and local-lifetime
   repairs are merged. The current tree also has isolated branch scopes,
   bounded proof operations and explicit witness discharge.
2. Issue #4 now has browser coverage for simultaneous edits that preserves both
   drafts across reload, plus identity/candidate migration for a safe move of
   two independent typed proof rows. Repeated or context-changing moves remain
   conservative and are not claimed to correspond automatically.
3. The measured incremental baseline shows exact replay gains but some nested
   edits cost more than cold computation. Trace invalidation and scope keys
   across parent source shifts; every reuse change must retain cold-result
   structural equality.
4. Extend operation-level candidate constraints only where target, type,
   context and later proofs justify propagation. Preserve unresolved readings
   and distinguish missing information, unsupported rules, contradictions and
   search-budget exhaustion.
5. Enrich concept retrieval from Lean environment data while separating
   declaration types, values, instances and proof dependencies.
6. Continue local two-way edits under Issue #4 with explicit conflict reporting,
   round-trip checks and preservation of unrelated prose and Lean code.
7. Expand the checked analysis, topology, algebra and set-theory corpus; assess
   proof-route fidelity separately from Lean compilation and retain independent
   human review as a separate status.

## Structured goal operations across browser and Lean backend

The browser draft already models conjunction introduction, equivalence
introduction, explicit classical reductio, existential introduction, and
natural-number induction as parent goals with isolated child proofs. The
Lean `infer_chain` adapter now accepts the same bounded operation shapes,
checks operation metadata, ordered child-goal labels and local-context
deltas against the generated Lean scope. In natural induction, an explicit
Lean change command checks that the planned induction-hypothesis type matches
the recursor-generated hypothesis; constructor introductions reject spurious
child-local declarations. Its emitted
`show` obligations and the independent Lean elaboration check keep metadata
from being treated as a proof. Reductio emits
`Classical.byContradiction` only for an explicitly classical operation;
intuitionistic negation introduction remains separate.

This aligns a previously missing backend path; it does not add arbitrary
tactic translation or type-check the browser's semantic graph. Candidate
generation, Lean elaboration, and mathematical-narrative fidelity remain
separate statuses. The associated PR adds unit rejection tests and actual Lean
integration examples for all five operations, plus an intuitionistic
negation-introduction regression. Chromium smoke sends browser-generated
conjunction and Nat-induction plans through the local /api/structure and
/api/chain endpoints; the backend status is checked separately from the
browser draft's structural completion.

## Dependent Mathlib witness operation bridge

The pinned Mathlib integration extends the existing existential example over
`Fin (n + 1)`: the browser emits an `exists-intro` operation, the extracted
Lean tree selects the scoped `Exists.intro` occurrence, and `infer_chain`
replaces that occurrence with the same plan. Lean elaboration checks the
witness-property child under the dependent context. This checks the bounded
browser/backend operation contract on a real dependent carrier; it does not
type-check the browser's full semantic graph or establish narrative fidelity.

## Browser proof operations checked against Mathlib

PR #103 exercises the disjunction-split operation through the browser draft,
Lean tree extraction and `infer_chain`. The generated candidate proves a Nat
bound by splitting `a ≤ b ∨ a ≤ c` and using the explicit branch-local
premises `leftMax` and `rightMax` with `le_trans`. A separate theorem then
discharges those bounds with Mathlib's `Nat.le_max_left` and
`Nat.le_max_right`. This keeps the browser's contribution distinct from
library theorem discovery.

The same pinned Mathlib test compiles intuitionistic negation introduction
and contradiction elimination without classical reasoning, and compiles
double-negation elimination only through an explicitly classical reductio
candidate containing `Classical.byContradiction`. Lean prints `¬ P` using
a definitionally equivalent arrow form in some extracted targets; the test
harness permits a unique editable occurrence only under the exact expected
local context, then relies on `infer_chain` and actual Lean compilation. It
does not treat printer text as semantic equivalence or relax product
validation.

The browser regression also confirms that sibling case branches may reuse the
display name `hx` while retaining distinct branch and binding identities
with types `P` and `Q`. These are bounded operation-bridge examples, not
general natural-language proof parsing or a proof of narrative fidelity.

## Research relation

The scope model and operation candidates continue the original dependency
plan. Binding-aware syntax and the scoped Lean models motivate identity and
capture-safe scope transitions; Ranta and Grammatical Framework motivate
separating abstract mathematical structure from concrete language; Naproche
motivates explicit proof obligations. The current implementation adopts only
bounded parts of those ideas. It is not a full dependent elaborator, a general
mathematical parser, a verified two-way lens, or an automated proof system.
See `RESEARCH.md`, `RESEARCH_METHODS.md`, `SEMANTIC_IR.md` and
`SEMANTIC_ROUNDTRIP.md` for the detailed model boundaries.

## Active continuation (2026-11-29)

- PR #105 merged as `44e266063f53eacd694e32bd8d2462ccc93f4e6e`; exact-head
  Tests run `46215769055` passed.
- PR #106 merged as `9469a4fb63c48de4c7fe42ce8af77667a30dbcac`; exact-head
  Tests run `46216324759` and pinned Mathlib run `46216324642` passed.
  Changes to the Lean counterexample file and both Mathlib JSON fixtures now
  trigger the pinned integration workflow.
- PR #108 merged as `76054d0fcf5847c8cdf83b51b05611fae22aadef`. On final head
  `6e204eca1286475dc6359c12a8b0a60202a24ff2`, full Tests run
  `46218466014` and pinned Mathlib run `46218466023` passed. It adds one
  source-range alignment candidate for submodule addition and closes Issue #9.
- The alignment distinguishes explicit rule premises `h2` and `hy` from
  claim references `S`, `x`, and `y`; unused same-typed `h1` remains
  excluded. The general prose does not select between `h1` and `h2`; only
  the explicit aligned sentence names `h2`. This remains a curated candidate,
  not a general semantic lens or a human-reviewed result.
- Issue #2 remains open because narrative fidelity still requires independent
  human review. PR #107 was a superseded, unmerged attempt; its initial test
  caught an assertion that confused claim dependencies with proof premises.
- Next: trace why nested edits after parent source shifts can be slower than
  cold evaluation. Preserve conservative identity matching and require
  incremental/cold structural equality before claiming a latency gain. Issue
  #2 still needs independent human review for proof-narrative fidelity.

## LeanDuet two-way conversion recovery (2026-12-01)

The recovery was performed from GitHub branches, not a prior Work session.
PRs #119–#123 remain open drafts; no PR was merged because the required exact
head checks have not all completed. Their dependency refs now match the latest
remote heads:

- #119 `c94eb0042bc201d514116e194a28fad61c58918c` targets `main` at
  `9c2a71fcefb5d11e90344f827622ed22d92699b5`.
- #120 `ff6ee997c18e84a3ea83c2d2d1323a226733206e` targets #119 at `c94eb00`.
- #121 `7c54fa547d2a2dd3a4e854b7f00d8e27868339ce` targets #120 at `ff6ee99`.
- #122 `7ed8f679087afb656df4d1402efb1199eb64ae5c` targets #121 at `7c54fa5`.
- #123 `36f5f0feb7d38eda1909fe1795e0d64ac633889a` targets #122 at `7ed8f67`.

All five GitHub PR records currently report `mergeable: true`. At this
checkpoint, #119 Tests and pinned RH reading are in progress; #120 Tests,
pinned RH reading and Mathlib integration are in progress; #121 Tests are in
progress; #122 Tests, pinned RH reading and Mathlib integration are in
progress; #123 Tests, pinned RH reading and the Alexander-route Tychonoff job
are in progress. The #119 Mathlib integration passed, as did the #123
Alexander-route job on the previous head. Integrated local validation on the
same source tree before the final ref-only restack passed 389 Node tests, 71
Python tests, Python byte-compilation, and `git diff --check`. PR #123's Lean
topology job passed on its previous head.

The source-trace adapter now marks both InfoTree traversal helpers `meta` for
Lean 4.37 and inserts its command before an attached Lean doc comment. The
regression fixture includes that doc comment; an isolated Lean 4.37 Lake
project produced source-mapped observations. The discourse browser selector
now clicks the candidate row rather than its nested jump button. A local
typed replacement reproduction for intuitionistic contradiction compiles.

Browser inspection of the deployed static editor confirmed direct Chinese and
LaTeX editing and live formula rendering/editing. It did not exercise the
unpublished PR stack, project-backed Lean verification, or successful prose
formalization. The current environment has no `LEANDUET_AI_URL`, model, or key;
therefore no real RH Chinese narrative or unrestricted Tychonoff conversion
was generated. The Tychonoff browser fixture deliberately exercises an
explicit no-candidate result. No claim of successful free-prose conversion is
made. Playwright Chromium could not be installed from its CDN in this
environment (HTTP 403), so final branch browser acceptance remains pending.

Next: wait once for the current exact-head runs, repair only concrete failures,
then merge in dependency order only if all required checks pass. To complete
the two real conversion scenarios, first make an OpenAI-compatible provider
available through the documented server environment settings; then generate
and manually review source-linked prose and a Tychonoff candidate, check each
candidate with Lean, and repeat browser acceptance on the resulting exact
head. If CI remains in progress, leave this branch chain intact and record the
check state rather than polling indefinitely.

## CI repair follow-up (2026-12-01)

Two failures on the previous exact heads were reproduced from GitHub Actions logs
and fixed in the current branch trees:

- The RH InfoTree trace adapter marked `traceTacticJson` and
  `collectTacticTrace` as `meta`, but omitted their called helper
  `referencesFromAssignedGoals`. The Lean 4.37 re-elaboration then failed and
  the trace command appeared unimplemented. The toolchain-specific adapter and
  unit assertions now include that helper.
- The imported-project browser test expected one source-to-proof candidate even
  when the re-elaborated local-context index differed from the imported proof
  tree. Navigation now uses an exact binding match when available; if indices
  differ, a name-based candidate is shown only for a referenced local name,
  and repeated/shadowed names remain ambiguous. Unit tests cover both cases.

A transient malformed upload of `semantic.py` and an over-broad copy of later
narrative tests into #119 were caught by CI. The source file was re-published as
UTF-8 and each PR tree was rebuilt from that stage's prior branch content, so
#119 no longer carries #122's server tests. The current remote files decode as
UTF-8; all branches remain mergeable.

Current dependency heads and checks at this checkpoint:

- #119 `33ffc399d4d09e8b5b4b6e23f6d7902b6836d21a`: Tests
  `142401684391`, pinned RH extraction `142401684497`, and Mathlib
  `142401684369` are in progress.
- #120 `c010b861954002725858436a546974987abdc796`: Tests
  `142401750348`, pinned RH extraction `142401750358`, and Mathlib
  `142401750179` are in progress.
- #121 `5b91d4adf7804e74032a6bcb8610f60a760a26b6`: Tests
  `142401800817` are in progress.
- #122 `21b011e7c0ba7ecf926ecda4090af659f0ebb8ce`: Tests
  `142401953185`, pinned RH extraction `142401854059`, and Mathlib
  `142401854102` are in progress.
- #123 `b96c6cee6293386faeccb6ca7afbb58b57e0d2cb`: Tests
  `142402021466` and pinned RH extraction `142401920780` are in progress;
  the independent Alexander-route Tychonoff check `142401925029` passed.

The local integrated tree passes 391 Node tests, 71 Python tests, Python
byte-compilation, and `git diff --check`. These local results do not replace
the pending exact-head CI. Do not merge while any required exact-head check is
pending or failed. Next, inspect the current runs once; repair only a concrete
new failure, then merge in dependency order if all exact-head checks pass.
