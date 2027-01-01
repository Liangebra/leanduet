# Integrated native mathematical editor

This integrates the previously separate native query session, shared
obligation session and native draft interface into the local Markdown
conversion path. The browser-only static site still has no native backend.

## Identity and invalidation

A local editor controller owns a bounded set of document identities
(workspace path and named declaration). The native query session caches
exact semantic inputs, not the formatted Lean statement. A user-selected
proof argument is anchored to the declaration, goal, application route,
proof position and an explicit local binding. Insertion of another binder
can change native slots: the controller reacquires the native candidate
domain and replays a choice only if the same binding still uniquely
matches the current obligation. Removed or changed bindings or routes
drop the choice. It never migrates an arbitrary native MVarId or silently
chooses another same-type proof. This is deliberately narrower than
general alpha-renaming or arbitrary source-to-source reconciliation.

For a selected local argument, the controller projects its solution through
the existing shared obligation session in the original creation telescope.
It then replays the explicit request in Lean; the latter is authoritative.
No fictitious checked proof target is fabricated. No source text is changed
by choice migration or propagation. Generated Lean remains a candidate
requiring independent compilation and fidelity review.

## Native environment and actual project dependencies

The local server offers a versioned environment preflight and a draft
incremental endpoint. For explicitly imported project modules, Lake builds
the selected dependency closure, so edits in transitive imported modules
are reflected in compiled artifacts rather than guessing from text names.
The epoch includes toolchain identity, source/configuration revisions and
compiled artifact metadata. Source digests are memoized by file metadata.
Untracked external paths, symlinked or oversized trees, missing toolchains
and unresolved package metadata disable cache reuse. Project epoch
invalidation is conservative across imports; it does not promise minimal
cross-file query invalidation. Native builds follow Lake's actual graph.

Reuse is an explicit contract on both ends: a cacheable request must return
an equally cacheable result for the exact epoch. A change in reuse eligibility
before or during elaboration invalidates the result, even if the digest
itself did not change. Nonreusable environments use isolated query keys and
the cold solver. The selection ledger is also scoped to the entire authored
application request, including explicit proof arguments; changing an authored
argument discards prior interactive selections rather than inheriting them.
Imported-reading source conflicts remain revision conflicts (HTTP 409), not
ordinary Lean errors. The Docker context includes the environment module.


A bounded single worker uses Lean's own LSP didOpen/didChange and
textDocument/waitForDiagnostics. The adapter/import prefix stays stable,
and the generated final native query changes. Versioned diagnostics are
checked before publication. The worker is restarted when the environment
epoch changes, and the server explicitly reports CLI fallback if this
transport is unavailable. It is not a replacement Lean elaborator.
Process reuse is measured independently from wall-clock speed or internal
snapshot reuse; no unmeasured performance claim is made.

References: [Lean server architecture](https://github.com/leanprover/lean4/blob/master/src/Lean/Server/README.md),
[Lean.Language.Lean](https://github.com/leanprover/lean4/blob/master/src/Lean/Language/Lean.lean),
[Lean LSP synchronization](https://github.com/leanprover/lean4/blob/master/src/Lean/Data/Lsp/Extra.lean),
[Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).

## User-visible supported edit

The existing native Markdown draft syntax now accepts a local definition,
for example:

    **定理** nativeLetExport
    定义 n：$Nat$ := $0$。
    假设 h：$0 = 0$。
    证明目标：$n = 0 ∧ n = 0$。

    **证明**
    由 $n = 0$ 且 $n = 0$，得 $n = 0 ∧ n = 0$。

Local definitions are elaborated with Lean withLetDecl and exported as let
expressions in the dependent theorem type and proof term, not as additional
assumptions. The deterministic browser fallback declines this native-only
fragment. The new export fragment does not yet support mixing let
definitions with instance binders.

## Acceptance and limitations

The new JS tests cover real controller behavior using a fixture native
response: selection, shared propagation, insertion, removed evidence,
independent file identity, environment invalidation and route change.
The native integration compares consecutive real LSP queries to cold CLI
results, asserts the same process is reused, edits an actual transitive
Lean definition in a copied Lake project, and independently compiles
Markdown-derived let export. Distribution includes the environment module.
The RH proof reader now uses its reading-only adapter and reports the
first successfully built module's actual inspection error rather than
masking it with an unrelated alternate module lookup.

Full CI is still the acceptance gate. The entire arbitrary natural-language
document, multiple interacting declarations, automatic alpha-rename
reconciliation, precise cross-file semantic invalidation, and general
bidirectional source edits remain research work. The worker is local,
serialized and bounded; no external AI or remote execution is required.
