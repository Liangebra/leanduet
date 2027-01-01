# Native document declarations

A bounded migration from individual native proof queries to a shared ordered
mathematical environment, stacked on the integrated editor (#166).

## Mathematical model

A document is a telescope of declarations D1,...,Dn rather than a collection
of isolated proof texts. For each supported section we check
E_i; Gamma_i |- d_i : P_i, where E_i extends the imported environment with
the earlier admitted document theorems. Abstraction over the actual local
telescope (including let bindings) creates a closed theorem value/type.
Use Lean.addDecl with asynchronous preliminary admission and skipKernelTC
disabled. Check that the admitted constant is a theorem, not a recovery
axiom. Restore the original environment if admission throws: Lean's own
addDecl can install an axiom on failure, which must never be visible to
later document queries. No new axiom, fake proof, or sorry is introduced
for an unresolved document section.

The direct document references are the intersection of preceding
declaration identities with Lean Expr.getUsedConstants on the closed type
and term. The complete visible prefix is also recorded: proof discovery,
definitional equality, and candidate domains can depend on more than the
selected proof's constant references. Do not mistake the direct-reference
graph for a complete incremental invalidation graph.

References inspected at the pinned Lean v4.19.0 version:
- [Lean/AddDecl.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/AddDecl.lean): synchronous admission and recovery-axiom behavior.
- [Lean/Declaration.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Declaration.lean): TheoremVal and Declaration.
- [Lean/Meta/Basic.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean): mkForallFVars and mkLambdaFVars.
- [Lean/Util/FoldConsts.lean](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/FoldConsts.lean): exact constant references.

## Implementation

One temporary Lean invocation receives two to eight validated named
sections, with a shared import prelude (up to eight modules). Reuse the
existing draft context and proof checker. Only a unique, complete,
non-truncated candidate is admitted. Stop at the first open or ambiguous
section; report the remaining sections as not elaborated, even if they
might be independent. Invalid native input or kernel failures reject the
request rather than emitting a speculative suffix. No declaration persists
across requests. Explicit forward references and duplicate/existing
declaration names are rejected. Project import closure is delegated to
Lake, as in the single-draft system.

The editor and local file export invoke this same document endpoint for
documents entirely inside the supported native grammar. Multi-section
candidate loading remains atomic: blocked documents cannot be exported
as complete Lean proofs. Source ranges refer to declaration-level
spans, not verified sentence alignment. A separate Lean compilation and
transitive axiom audit of exported text remain required. The browser
does not invent types or infer the dependency graph.

For example, a theorem proved using And.intro can be referenced by the
next section through the ordinary explicit application grammar:
`应用 earlierTheorem | P | hp`. No special rule for the earlier theorem is
added to the compiler.

## Acceptance and limits

The integration test checks a three-theorem reference chain, exact direct
dependencies, independent Lean export, blocked predecessor, earlier
statement edit, duplicate and forward reference rejection, request
isolation and cold replay. Chromium tests exercise the actual editor and
verify no AI provider calls. Full CI required.

This is an ordered native document environment, not yet incremental
re-elaboration across declarations. Rechecking currently reconstructs the
whole admitted prefix in a fresh Lean process. A future native session
must retain versioned declaration snapshots and invalidate the relevant
search domain, not just the selected dependency edges. Global definition
editing, mutual recursion, universe polymorphism, independent suffix
recovery, ambiguity selection across sections and arbitrary natural
language remain outside this migration. The existing local let support
is reused; no new global definition grammar is introduced. No new external
dependency or theorem-specific inference rule.
