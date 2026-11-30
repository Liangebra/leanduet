# Development checkpoint

## Recovery checkpoint (2026-11-30 UTC)

PRs #116 and #117 are merged into `main` at
`7a1203d3dc17cc0a556ad59199db5b54314ef161`. The active dependency stack is
#118 → #119 → #120 → #121 → #122 → #123. PR #123 is a draft on branch
`codex/free-chinese-proof-formalization-20261130`, stacked on #122. Merge in
dependency order only after exact-head tests, Mathlib checks, and the pinned RH
extraction pass.

Current remote heads and observed CI:

- #118 `576fe57b1b3309cb69c795ef23a1fd35bfc42349`: Tests
  `46386554634` and Mathlib `46386554794` passed. The rerun of pinned RH
  extraction `46386554671` is still building Tau Ceti dependencies; actual
  imported-term extraction and axiom audit have not run yet.
- #119 `fb1bb6ebf3e759b04b728af1040b2763671f3fab`: Tests
  `46408603552`, Mathlib `46408603501`, and pinned RH extraction
  `46408603502` are in progress. This includes the project-reader scroll fix
  and uses Lean's `LocalDecl.index` consistently for InfoTree local references
  and proof-tree scopes. Exact-head browser validation is pending.
- #120 `6e190c8c282c8996392b4e85a8f42d466068d39f`: the Lean `have`/`letFun`
  extraction and its browser assertion are updated. GitHub has not returned a
  workflow run for this exact head yet. Its earlier Tests run `46396438058`
  exposed the misclassification; do not count that older run as validation.
- #121 `92f8f152ff6dccce95de0503833740bf301b1b6d`: Tests
  `46396435010` failed because a local source reference produced no unique
  proof-tree candidate. The `LocalDecl.index` correction is now in #119; this
  downstream PR still needs an exact-head run against the corrected base.
- #122 `2a4020ce4ac6b5b251f3ab098507504aee6f1d7e`: Tests
  `46398187631` failed on the same earlier source/proof alignment path, Mathlib
  `46398187700` passed, and pinned RH extraction `46398187679` remains in
  progress. Its evidence-cited narrative remains an opt-in prototype; no real
  RH Chinese narrative has been generated in this environment.
- #123 initial code head `23b68797ae7c6b3f61ab439042bceb7166c6b976`:
  Tests `46409058911` and pinned RH extraction `46409058963` started after the
  draft was opened. A checkpoint-only commit is being added, so record fresh
  exact-head checks after that commit.

The current failures are concrete acceptance defects, not merely stale
checkpoint statuses: project imports were clipped (scroll fix in #119),
proposition-valued `have` can be encoded as `letFun` (type-checked extraction
fix in #120 awaiting exact CI), and local context indices used by source
tracing diverged from proof extraction (canonical-index fix now in #119).
None of these navigation candidates or AI-written explanations certifies that
Chinese prose faithfully states the Lean proof.

The independent Tychonoff source at
`research/tychonoff/TychonoffAlexander.md` is a development specimen, not a
Zhang Dexue quotation. PR #123 adds a configured-provider path from ordinary
Chinese, Markdown, LaTeX and Unicode prose to source-linked Lean candidates.
Its Tychonoff browser fixture deliberately has the provider mark every
mathematical span unresolved. This checks transparent failure and preservation
of both editors, not successful formalization. No candidate code is loaded or
executed in that fixture, and there is no theorem-name matcher or whole-proof
template. The route to a generated Lean derivation remains open.

Latest local checks on the authoring worktree: `node --test tests/*.test.mjs`
passed (387); `python -m unittest discover -s tests` passed (70); Python
compilation, JavaScript syntax, and `git diff --check` passed. The worktree has
no Chromium executable or configured AI credentials; exact browser, Lean/Lake,
and RH project paths require GitHub Actions. Local checks do not establish
Chinese-source fidelity.

Next: finish #119's exact-head checks, trigger #120–#122 against the corrected
dependency, and fix any remaining failures before merging. Run #123's browser
case on the exact pushed head. Then continue beyond these PRs toward a real
source-grounded Tychonoff derivation and end-to-end RH Chinese reading. Keep
Lean correctness, source fidelity, and editor usability as separate acceptance
checks. Refresh this section after each pushed stage so another session can
resume from branch heads, active failures, and unresolved math work.

Updated 2026-11-30 (UTC). Historical snapshots below may contain older branch
heads and CI IDs; this is the authoritative resume point.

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
