# Development checkpoint

Updated 2026-11-28 (UTC).

## Repository state

- `main` is `73a0af51f48ea9f1543d8843625cc758f5fe212d` (PR #86, squash
  merge). PR #21 and PR #22 are merged; #22's physical source-address,
  residual-goal matching, and scoped-name lifetime corrections remain in the
  baseline.
- PR #84 is merged at `9098b7da4f7fec62ed35070a0d829cb4ceb7c7ec`. It preserves
  an explicitly named proposition object's identity across a proof-route
  change only when the name, scoped proposition, and parent scope are stable;
  proof-dependency edges are recomputed. A dependent choice migrates only when
  selected term and dependency identities still match.
- PR #85 was closed because its old-base cache work was superseded by PR #86.
- PR #86 (“Reuse proof branches on stable scoped identities”) is merged as
  `73a0af5`. Its exact-head full Tests run `46171174240` and pinned Mathlib
  run `46171174186` passed. Main's corresponding full Tests run
  `46173524126` is still running at this checkpoint; Node, Python unit,
  Lean model/adapter, semantic, search, LSP, and interpretation steps passed,
  while IR integration and browser steps were still in progress. The Pages
  deployment run `46173524065` succeeded after its failed deployment job was
  rerun successfully.
- PR #22 was inspected in its merged state before this work. No additional
  defect was found in the PR record; the cross-module follow-up in #86 adds
  cached-versus-cold identity regressions and a backend Lean integration case.

## Current proof-scope and identity behavior

Proof scopes are trees. Child contexts inherit parent identities; sibling
branches do not see each other's assumptions or declarations. Branch-local
objects expire when their scope closes, and only a result that matches the
residual or enclosing goal can return to the parent. Universal and implication
introduction, intuitionistic negation introduction, explicit ex-falso,
disjunction elimination, conjunction and equivalence introduction, explicit
existential witnesses, local lemmas, and named classical reductio have
separate scope-aware operations. Natural-number induction is bounded to an
explicit universal Nat goal. Classical reductio is explicit; no classical
principle is silently introduced.

Name resolution is lexical and identity-based within the supported browser
grammar. A same-spelled local name in a nested scope is a distinct object.
Cross-revision correspondence is conservative: an explicitly named proposition
may survive a changed proof route under the conditions above, while proof
dependencies are recalculated. Case correspondence requires the same resolved
source object, not just matching branch types or names. Candidate choices tied
to physical source locations do not migrate merely because text moved.

PR #86 adds bounded prefix-row reuse under a stable scope identity. A scope
cache key includes the resolved disjunction binding, explicit result name, and
branch constructor. Physical line addresses remain separate and cached graph
addresses are rebased after source-line shifts. Constraints whose candidate
relations depend on row offsets keep offset-sensitive cache keys. The semantic
graph is still rebuilt after structural edits; this is not a complete
dependency-driven incremental graph evaluator.

## Measured cache workload

The exact PR #86 CI benchmark used a synthetic 41-line, eight-level nested
case fixture with 160 samples per scenario:

| Scenario | Median | P95 | Mean reused rows |
| --- | ---: | ---: | ---: |
| Cold evaluation | 8.6873 ms | 12.6420 ms | 0 |
| Exact replay | 1.7225 ms | 2.3566 ms | 25 |
| One branch conclusion edit | 9.9603 ms | 10.9856 ms | 16 |
| Cold source shift plus edit | 8.1315 ms | 8.7229 ms | 0 |
| Cached source shift plus sibling-preserving edit | 10.0362 ms | 11.0940 ms | 8 |

These measurements show row reuse, but not an end-to-end speedup for the two
edited cases. Exact replay uses the root-result cache, so its improvement
cannot be attributed only to branch-row reuse. This synthetic workload does
not establish general browser latency or scaling behavior. The next performance
step is to avoid rebuilding unaffected semantic graph regions and benchmark
that separately against cold evaluation.

## Semantic conversion boundaries

The browser remains a controlled grammar rather than unrestricted mathematical
prose. It retains multiple supported operation interpretations when context
does not decide between them. A later target or typed context can constrain
bounded choices such as universal introduction versus existential elimination.
This is not yet a shared parse forest or a general structure unifier.

The typed browser projection to `ScopedSemantics` covers a closed first-order
Nat/Prop fragment and explicit Nat contexts; it is not a mapping for arbitrary
Lean `Expr`, dependent domains, arbitrary predicates, coercions, notation, or
the full Lean type system. The Lean model and the browser representation remain
separate, with a checked one-way bridge only for the documented fragment.

A structurally complete draft means an exportable candidate under supported
rules. It does not mean Lean elaboration, kernel checking, or confirmation that
the author's intended mathematics and proof route were preserved. The Lean
compiler and kernel remain independent validation stages. Full local
natural-language/Lean editing with conflict-aware two-sided patch propagation
is not implemented.

## Test and corpus evidence

The exact PR #86 CI run passed Node tests, Python unit tests, Lean example and
model checks, semantic adapter compilation, semantic/search/LSP/interpretation
integrations, IR integration, browser smoke, static-browser checks, demo-tree
generation, and screenshot artifact upload. Main's post-merge full run is
recorded above and must be checked to completion before relying on its final
browser result.

The checked fixture set includes compact image and subgroup-closure cases,
linear-map additivity with an edit, continuous-composition dependencies, and
nested scoped/case examples. This is a small regression corpus, not broad
coverage of analysis, topology, or algebra. Statement parsing, proof-route
structure, Lean compilation, and narrative fidelity are separate evaluation
dimensions.

## Work queue

The original eight-stage dependency order in
[`IMPLEMENTATION_ORDER.md`](IMPLEMENTATION_ORDER.md) remains authoritative.
Current work is centered on stage 2 (scope/context), with bounded contributions
to stages 3, 6, and 7.

1. Finish checking main run `46173524126` and retain its exact result here;
   then keep this checkpoint consistent with main and Pages deployment.
2. Audit resolution and source-to-identity migration in the draft graph after
   block insertion, movement, and deletion. Add a regression only where the
   structural resolver can identify the same object unambiguously; ambiguous
   matches must remain unresolved.
3. Profile semantic graph reconstruction on local branch edits, then implement
   dependency-scoped graph reuse only if cold-result parity can be asserted for
   the relevant dependency classes.
4. Extend structure-level operation candidates with shared substructure and
   explicit outcomes for no match, unsupported rule, missing information,
   budget exhaustion, and generated-but-unvalidated candidates.
5. Continue the real-mathematics corpus with independently checked Mathlib
   examples and source edits; keep prose fidelity claims separate from Lean
   compilation.
6. Advance two-sided local edits under Issue #4 only with conflict reporting,
   identity evidence, and preservation of unrelated text and Lean structure.

## Research relation

The scope and candidate work follows the project's original dependency plan.
Ranta/GF motivate separating abstract mathematical structure from concrete
language; binding-aware syntax and the scoped Lean model motivate identity and
capture-safe substitution; shared-forest and constraint ideas motivate retaining
alternative operations. None of these references implies that the current
prototype implements their full systems. See `SEMANTIC_IR.md`,
`SEMANTIC_ROUNDTRIP.md`, `RESEARCH.md`, and `RESEARCH_METHODS.md` for the
specific model boundaries and research basis.
