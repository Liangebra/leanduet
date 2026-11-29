# Development checkpoint

Updated 2026-11-29 (UTC).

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
- PR #111 (“Preserve element-operation choices across binder renames”) merged
  as `ccc86a515c05859f5b537b20be66e0951b37550c`. Exact-head Tests run
  `46225547594` passed on head `16b7bf41cdf148aecb10e84be4bcb47bfc63cc3e`.
  The browser path selects between universal introduction and existential
  extraction, renames the request binder and later proof use, and checks the
  resulting Lean term. A changed property retires the selection. The migration
  rule remains limited to the supported formula grammar and does not claim
  general alpha-equivalence or a bidirectional lens. Post-merge main Tests
  run `46227064947` is in progress; Pages deployment `46227064944` passed.
- Current follow-up branch `test/sync-conflict-on-current-main-20261129`
  adds browser coverage that both sync directions refuse concurrent edits,
  preserve the two text buffers and dirty states, and restore both drafts after
  a workspace reload. It is being prepared against the merged #111 tree so the
  exact-head run covers the combined editor state.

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
Current effort is centered on stage 2 (scope/context), with bounded work in
stages 3, 4, 5, 6, 7 and 8.

1. Confirm PR #111's merged-main Tests run `46227064947`; its Pages deployment
   `46227064944` has passed.
2. Finish the browser regression on
   `test/sync-conflict-on-current-main-20261129`. It checks explicit conflict
   refusal from both sync directions, retention of both edits, and workspace
   reload recovery.
3. Continue Issue #4 with unambiguous insertion, deletion and move identity
   cases, repeated proof steps, and explicit two-sided conflict behavior.
   Keep ambiguous repeated occurrences fresh rather than guessing.
4. Use the benchmark baseline above to improve nested-scope cache reuse after
   parent line shifts; require incremental/cold structural equality and report
   median/P95 before claiming an improvement.
5. Broaden structure-level candidates only where goal, type, identity and
   later-proof constraints justify propagation; preserve unresolved readings
   and distinguish unsupported rules from missing information and budget
   exhaustion.
6. Enrich concept retrieval from Lean environment data and declarations,
   keeping type, value, instance and proof dependencies distinct.
7. Grow the real-mathematics corpus with checked analysis, topology, algebra
   and set-theory examples; assess proof-route fidelity independently of Lean
   compilation.
8. Advance local two-way edits under Issue #4 only with identity evidence,
   conflict reporting, round-trip checks and preservation of unrelated text.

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
- Next: keep stage 2 scope/context work first; continue Issue #4 only with
  conservative identity evidence and cold-versus-incremental result equality.
  Then broaden stage 3 from type candidates to operation-structure candidates
  under explicit budgets and unresolved-state reporting. Keep stage 6 claims
  bounded to checked local correspondences until reviewed mappings and genuine
  two-way edit laws exist, following `IMPLEMENTATION_ORDER.md`.
