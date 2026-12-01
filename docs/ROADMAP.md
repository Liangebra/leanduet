# Roadmap

The current target architecture and priority order are in [ARCHITECTURE.md](ARCHITECTURE.md). The milestones below retain earlier research history; they do not supersede the model-independent compiler direction.

## Stable prototype

- Single-theorem workbench, controlled syntax and source-linked reading.
- Native Lean completion, bounded library search, checked local edits and formula-only proof sequences.
- Community-importable mathematical language packs.
- Checked dependency-closed lemma abstraction and two-theorem factoring previews.
- Scope-indexed substitution laws and native judgment encoding/decoding with fresh-context round-trip checks.
- Experimental binary disjunction elimination, named local-lemma subproofs, bounded conjunction/equivalence subgoals, and explicit Nat induction use nested, isolated scopes. Direct proof obligations remain distinct from results that depend on an open parent binding, including across later narration and lexical shadowing. Existential construction is limited to an explicit typed local witness. Classical reductio is available only as an explicit named operation; induction and case analysis for other inductive types remain open.
- Nat induction accepts only an explicit universal Nat target. Cross-revision candidate choices follow only uniquely matched unqualified local renames; qualified names remain fixed until Lean name resolution can establish otherwise. Structural comparison of extracted proof terms ignores binder names, binder visibility annotations, and source metadata while retaining proof constructors and bound-variable occurrences; Lean elaboration and kernel checking remain separate.
- Browser Lean-check results are revision- and request-generation-bound. Editing aborts the client fetch and permits a new check; late responses cannot update the new revision. This does not guarantee cancellation of a backend Lean subprocess, which retains its 30-second timeout.

## Experimental track

- Multi-theorem document inventory, direct/transitive references, native declaration ranges and checked single-declaration edits. These are under integration validation and not yet part of the stable workbench.

## Research priorities

- [Faithful proof presentations](https://github.com/Liangebra/leanduet/issues/7): define the right structural invariants.
- [Refactoring corpus](https://github.com/Liangebra/leanduet/issues/9): dependent types, Mathlib examples and counterexamples.
- [Typed interpretation and substitution](https://github.com/Liangebra/leanduet/issues/10): connect scope laws to actual IR.
- [InfoTree and source alignment](https://github.com/Liangebra/leanduet/issues/1): stable semantic source positions and incremental edits.
- Universe-polymorphic export, project-level LSP and richer mathematical narration.
- Community language resources, accessibility, packaging and interoperability.

No fixed release dates. Non-goals: claims of arbitrary natural-language equivalence, hard-theorem solving as the primary product, or public unsandboxed Lean execution.

See [community agenda](COMMUNITY.md) and [semantic IR design](SEMANTIC_IR.md).

## Core architecture decision: model independence

The primary research object is a partial bidirectional translation via a
versioned, typed, scope-indexed mathematical IR. Concrete grammars and Lean
elaboration map into this representation. Deterministic rendering and typed
local inference are core; unknowns remain explicit obligations. The core must
run without a provider, including regression tests. AI suggestions are an
optional, replaceable adapter with no authority to change assumptions or
certify fidelity, never a silent fallback. The present IR is still fragmented;
the first document bridge reuses the existing scope graph, not a new full IR.
Prioritize widening typed concrete syntax, elaboration and inverse rendering
before evaluating large model-assisted translations. Measure deterministic
coverage separately from optional model assistance. Authentication belongs to
the provider adapter, not the mathematical core.
