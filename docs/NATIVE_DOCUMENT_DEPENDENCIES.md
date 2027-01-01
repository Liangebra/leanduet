# Native document queries and negative dependencies

This slice follows shared obligation propagation (#164). The native
discourse engine searches the entire visible local telescope, including
definitionally equal evidence. A selected proof's free variables are
therefore insufficient to describe the dependencies of a candidate search:
a new local premise may create a candidate where none existed, or make
a previously unique candidate ambiguous.

The new nativeDocumentSession indexes scope ancestry and queries, and
memoizes the native draft response for the exact ordered visible telescope,
native query plan and explicit environment epoch. A definition includes
both type and value. Adding, removing or changing a binding invalidates
all queries in that scope and its descendants, but independent scopes
retain their cached responses. Scope topology changes invalidate descendants.
Failed queries are not cached. Identical in-flight requests are deduplicated;
an edit invalidates old promises even after undo. Native results are not
published after invalidation. No claim of dependency minimization within
a visible telescope: this is conservative negative dependency tracking.

The native draft API now elaborates explicit define bindings using Lean
withLetDecl, checks the declared type and value, and preserves the value
in the encoded native judgment. Definitions are not converted to theorem
assumptions. No new mathematical inference rule or type checker is added.
This is an internal draft API: the Markdown parser and Lean export do not
yet emit these let bindings, and the default editor has not been connected
to the session. The environment epoch is supplied explicitly by the caller;
a future project integration must derive it from actual Lean toolchain,
imports, file revisions and options, rather than rely on an arbitrary token.
Each cache miss still invokes a fresh native process.

## Related systems

- [Salsa: memoized queries and tracked inputs](https://salsa-rs.github.io/salsa/tutorial/parser.html)
  and [Salsa algorithm](https://github.com/salsa-rs/salsa/blob/master/book/src/reference/algorithm.md):
  separate mutable input identity, query keys and invalidation. This slice
  uses explicit scope dependencies instead of automatic dynamic read tracking.
- Mokhov, Mitchell, Peyton Jones, [Build systems à la carte](https://www.microsoft.com/en-us/research/publication/build-systems-la-carte/):
  separate scheduling from rebuilding. Here demand-driven scheduling
  and conservative cache validity are separate from native inference.
- [Incremental shared obligations](INCREMENTAL_SHARED_OBLIGATIONS.md):
  shared proof solutions and the query layer are complementary, not two
  independent proof engines. No third-party code imported.

## Acceptance

Four JS tests exercise definition edits, adding new same-typed assumptions,
cold equivalence, scope topology, independent reuse, environment epoch
changes, concurrent requests and stale response rejection.
The native integration runs an actual Lean let definition n : Nat := 0
and proves n = 0 /\\ n = 0 from h : 0 = 0, changes n to 1 (no matching
premise), adds evidence, then adds a second same-typed premise and checks
candidate ambiguity. It compares the incremental response to a fresh
native request and checks unrelated results are retained. This test is
wired into CI; full native verification is required.

Next: connect authoritative environment revisions, semantic identities
and source offsets to existing document and project readers; propagate
checked declarations between theorem queries; integrate the query session
with shared obligations and native persistent snapshots; benchmark actual
edits of Mathlib/RH proofs against cold native elaboration. This slice
does not establish arbitrary cross-file incremental translation.
