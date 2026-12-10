# Declaration-level native document snapshots

Stacked on #167, using the existing bounded Lean worker and the same
native theorem-admission transition. No new type checker or theorem
rules are introduced.

## Native snapshot model

The mathematical state after declaration i is the environment E_i
produced by the native checked transition. Previously one generated
Lean command elaborated all sections. Now a guarded document header
is followed by one stable #duet_document_section command per declaration.
Each command takes only its own validated plan, index and ordered
preceding names. The guard rejects existing/duplicate names, and every
preceding document declaration must be a native theorem before a section
can elaborate. An unresolved predecessor remains absent, so its suffix
is explicitly not elaborated rather than assumed. Native kernel admission,
synchronous checking, recovery-axiom rejection, contextual obligations,
and direct declaration references are shared with the cold checker.

[Lean v4.19.0 FileWorker](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Server/FileWorker.lean)
describes a chain of tasks, one per command, and invalidation from the
edited task. Lean's own command snapshots own environment state. The
Python driver keeps identical imports, adapter, guard and preceding
commands byte-stable, sending a suffix replacement at the first changed
LF line with valid LSP positions. Changing document names/order or imports
may conservatively invalidate the whole prefix. It does not reconstruct
a parallel Lean environment in JavaScript.

## Correctness and instrumentation

The LSP worker accepts only diagnostics for the active URI and document
version, with a unique row at each expected section index and exact name.
Missing, duplicate or invalid rows fail closed. The existing environment
preflight and post-check cover both single and multi-declaration queries;
a change in epoch or reuse eligibility rejects the result. Unavailable
warm execution uses the independent one-command cold checker. The editor
and local file export share this path. The previous cold API stays
available for verification.

The unchanged section-prefix count measures input stability. Each
executed native section also emits a monotonic timestamp as diagnostic
metadata (not a proof ID or part of the semantic result). Comparing it
with the immediately preceding version's stamp for an unchanged command
measures observed reuse of execution diagnostics. These numbers are
separate from cold/warm mathematical equality, process reuse and wall
clock latency. They do not establish minimal recomputation, durable
identity or speedup by themselves.

The native integration runs actual edits on one Lean LSP worker and
compares each full semantic result to fresh cold elaboration, including
suffix proof-route changes, a blocked middle declaration, undo and a
changed earlier binding. It also requires at least one retained execution
diagnostic after an edit confined to the last theorem. The browser uses
the incremental API and keeps prior Lean text when an edited document
is blocked. CI, not presence of tests, establishes acceptance.

## Boundaries

This is conservative prefix/suffix native invalidation, not a scheduler
for independent declarations beyond an unresolved predecessor. The
direct declaration graph is informative but not a complete dependency
model: the visible environment can affect candidate search. Global
definition commands, arbitrary nested/open document structures, general
proof-choice migration across declarations, per-declaration source
round-trip fidelity and fine-grained cross-file invalidation remain
research work. No external provider is called.
