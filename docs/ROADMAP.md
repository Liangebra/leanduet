# Roadmap

## Stable prototype

- Single-theorem workbench, controlled syntax and source-linked reading.
- Native Lean completion, bounded library search, checked local edits and formula-only proof sequences.
- Community-importable mathematical language packs.
- Checked dependency-closed lemma abstraction and two-theorem factoring previews.
- Scope-indexed substitution laws and native judgment encoding/decoding with fresh-context round-trip checks.
- Experimental binary disjunction elimination, named local-lemma subproofs, bounded conjunction/equivalence subgoals, and explicit Nat induction use nested, isolated scopes. Existential construction is limited to an explicit typed local witness. Classical reductio is available only as an explicit named operation; induction and case analysis for other inductive types remain open.
- Nat induction accepts only an explicit universal Nat target. Structural comparison of extracted proof terms ignores binder names, binder visibility annotations, and source metadata while retaining proof constructors and bound-variable occurrences; Lean elaboration and kernel checking remain separate.

## Experimental track

- Multi-theorem document inventory, direct/transitive references, native declaration ranges and checked single-declaration edits. These are under integration validation and not yet part of the stable workbench.

## Research priorities

- [Faithful proof presentations](https://github.com/Liangebra/leanduet/issues/7): define the right structural invariants.
- [Refactoring corpus](https://github.com/Liangebra/leanduet/issues/9): dependent types, Mathlib examples and counterexamples.
- [Typed interpretation and substitution](https://github.com/Liangebra/leanduet/issues/10): connect scope laws to actual IR.
- [Stable proof IDs and incremental synchronization](https://github.com/Liangebra/leanduet/issues/4): preserve unrelated node identity across insertions and deletions, with explicit conflict handling when both sides edit. Recent scoped cache work does not satisfy this full bidirectional patch contract.
- Universe-polymorphic export, project-level LSP and richer mathematical narration.
- Community language resources, accessibility, packaging and interoperability.

No fixed release dates. Non-goals: claims of arbitrary natural-language equivalence, hard-theorem solving as the primary product, or public unsandboxed Lean execution.

See [community agenda](COMMUNITY.md) and [semantic IR design](SEMANTIC_IR.md).
