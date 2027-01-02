# Integration map: preserve and extend previous contributions

This document distinguishes reusable implementations from future integration
contracts. The new compiler direction does not invalidate earlier work.

## Community language contribution

The Urdu pack, contributed by **dharamdan01** in
[PR #44](https://github.com/Liangebra/leanduet/pull/44) (completed issue #8),
contains five exact Lean declaration mappings, localized proof phrases,
grammar tokens and regression tests. Keep its original JSON and authorship
intact. French and other schema-1 packs follow the same migration path.

The compatibility projection in `web/languages.mjs` exposes each existing
phrase with language, declaration identity and parse/render role. Both existing
lookup directions consume this lexical projection. These are lexical candidates,
not typed inference schemas. Preserve ambiguity; a rendering phrase is not
automatically an accepted inverse parse. When the shared grammar acquires
typed argument roles, attach them to the exact declaration identity and use
the original wording as reviewed concrete realizations. Retain import,
persistence, rendering and parsing tests as acceptance gates. Test new
realizations with the original community packs, not only built-in languages.

## Existing architecture assets

| Existing asset | Target role | Integration criterion |
| --- | --- | --- |
| `lean/Scoped.lean`, `Dependent.lean`, `TMN.lean` | Typed core IR specification | Preserve scoped substitution and context laws; connect only supported fragments to runtime judgments |
| `lean/Extract.lean`, `web/semantic-ir.mjs` | Lean adapter and kernel-judgment codec | Retain universe/identity/context information and actual Lean round trips |
| `web/proof-scope.mjs`, `draft-graph.mjs`, `context-extension.mjs`, `natural-draft.mjs` | Proof IR and lowering | Preserve branch boundaries, witnesses, open obligations and dependency identities |
| `math-formula.mjs`, `context-grammar.mjs`, `interpretations.mjs` | Concrete syntax and candidate constraints | Reuse formula parsing and contextual candidate retrieval; do not mistake surface shape for definitional equality |
| `languages.mjs`, `rule-intent.mjs`, `typed-narrative.mjs` | Shared lexical/grammar adapters | Preserve all reviewed wording; replace duplicated semantic rules incrementally; require typed inverse checks |
| `lean/InfoTreeTrace.lean`, `proof-trace-alignment.mjs` | Proof recovery and source provenance | Preserve real tactic evidence, distinguish opaque steps from recovered argument |
| `draft-identity.mjs`, `workspace.mjs` | Incremental editing | Preserve unambiguous IDs and conflicts, retain author wording and source complements |
| `math-document.mjs`, `math-discourse.mjs`, project reader | Application and concrete-language entry | Keep original Markdown/LaTeX and trusted project source; unresolved material remains editable |
| `lean/FidelityAudit.lean`, existing Mathlib and RH tests | Acceptance / verification | Test statement, route, scope and correspondence separately; no LLM required for the core |
| Existing AI provider prototypes | Optional extension | Separate from core and never silently called by deterministic conversion |

The Mathlib topology, submodule, linear map, real analysis and dependent
witness corpus, and independently written Alexander-route Tychonoff proof,
remain regression evidence. They are not proof of unrestricted textbook
translation. The existing RH extraction tests are real project checks, not
evidence of fluent Chinese output.

## Migration order

1. Keep existing data, tests and public interfaces operational.
2. Connect typed core and proof IR in a bounded fragment (#127).
3. Build shared compositional rules on exact declaration identities (#128),
   consuming existing lexical entries and newly reviewed examples (#130).
4. Reuse existing proof evidence and abstraction work (#129).
5. Extend incremental synchronization (#4) and preservation laws (#7).
6. Move optional AI assistance outside the default compilation path.

Do not mark a previously completed task incomplete simply because a broader
research problem remains. New contributions extend those foundations.

## Initial shared rule family

The five community Urdu declaration entries supply a useful multilingual
regression fragment. `inference-schemas.mjs` declares the scoped surface
patterns for equality symmetry/transitivity and conjunction introduction/
elimination. The existing contextual candidate engine uses these patterns;
`shared-rule-citation.mjs` uses the same matcher in both concrete directions
and accepts only reviewed aliases with ordered premise identities. It rejects
wrong goals/order and does not merge distinct equal-typed proofs. Lean checks
actual generated candidates in CI. This is an initial controlled citation
contract, not the complete typed Core IR, a general grammar, or fluent prose.

The reading adapter additionally recovers reversible citations from supported
actual Lean application nodes with explicit local-hypothesis arguments and
matching context indices. It leaves all other occurrences on the existing
reading path. The integration test begins from native Lean extraction, not
only synthetic formula trees; the result is a bounded structural round trip.

## Native kernel judgment bridge

The bounded native adapter (`kernel-rule-bridge.mjs`) matches the same five
abstract inference schemas on validated kernel-judgment snapshots rather than
pretty-printed formulas. It retains exact structural constant names, universe
levels, equality carriers, original proof term and ordered local slots. It
requires a native round-trip report and rejects ambiguous labels, unsupported
application shapes and local definitions used as proof arguments. Generated
citations resolve back through the same structural matcher; the integration
checks the resulting candidate in its original Lean context using the existing
`interpret` endpoint. This does not implement definitional-equality search in
JavaScript or establish general proof fidelity. JSON validation is not an
authentication mechanism; use trusted backend judgments. The bridge is a
library integration milestone, not yet the default editor reading path.

## Compositional native argument recovery (initial fragment)

The existing recursive proof IR is now projected into an ordered argument
by `recoverKernelArgument` in `kernel-rule-bridge.mjs`. The fragment covers
nested applications of the five shared inference schemas (equality
symmetry/transitivity and conjunction introduction/elimination) and local
hypothesis leaves, in one selected local context. Every step retains the
native result type, original expression, implicit arguments, ordered premise
occurrences and local slots. Step labels are presentation-local and never
used to infer mathematical identity across revisions.

`renderKernelArgument` generates controlled multilingual citations and
Chinese display sentences. `replayKernelArgument` parses the citations using
the existing shared grammar, checks the same ordered rule and premises,
and reconstructs a nested Lean term candidate. Changed or incomplete
citations are rejected. This is a first wording-edit/no-route-change
contract, not arbitrary proof editing or general natural-language parsing.

The existing CI integration script now exercises actual nested
universe-polymorphic equality and conjunction proofs: extract, render,
parse, locally check, and independently re-elaborate the candidate for an
exact native-expression comparison. Synthetic regressions cover omitted
proof edges, opaque evidence, label collisions and equal-type distinct
hypotheses. Unsupported regions are unresolved rather than replaced by
new proofs. No original source spans are inferred from occurrence paths.

This is a library-level bridge; it is not yet wired into the default
workbench. Lambda/let regions, general Mathlib application signatures,
prose grouping, source alignment, and new proof-route edits remain next
integration steps. No new Lean kernel or competing proof IR is introduced.


### Declaration-backed role evidence

The recursive argument reader now has an environment-backed enrichment
operation, `recoverArgumentRolesFromEnvironment`. It validates the native
recursive projection, deduplicates exact constant names, requests at most
16 signatures from the existing Lean environment service, and links the
ordered native argument expressions to the declaration telescope using
`recoverDeclarationApplication`. Types, objects, proofs and instances are
classified by the native signature, not by variable spelling. Each row
retains its original expression, argument index, local slot (if present),
visibility and proof occurrence (if extracted). No source alignment is
inferred from those paths.

Missing signatures, over-budget declarations and unmatched telescopes are
explicit unresolved rows. The role report can remain available even when
the more restricted compositional textual replay cannot represent a
nonlocal object or hidden argument. For uniquely named local proof
arguments, the existing `recoverProofCitation` creates a native application
plan, and `checkProofCitation` checks the complete re-elaborated expression
in the same context, including inferred objects and universe arguments.
A plan is not itself proof of a successful round trip.

Use the same trusted Lean project/environment for the signature query and
proof extraction; the JSON shape checks do not authenticate the environment.
Local dependent Pi applications retain their separate conservative
syntactic role projection. Further work should integrate the native
role report into the workbench, use native type evidence for local heads,
and introduce reviewed mathematical realizations for concepts rather than
hard-code individual proof strings.

The declaration application integration test now exercises this bridge
on polymorphic equality and, when run with a Mathlib project, the
continuous image of a compact set. It tests missing/inconsistent inventory
responses and native citation replay against the original expression.
These are new acceptance tests, not claims of already observed results.
