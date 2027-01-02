# LeanDuet: mathematical language compiler

**Design direction, December 2026 — not a description of completed functionality.**

LeanDuet aims to translate conventional mathematical proofs and Lean through a shared mathematical representation. The workbench is an application of that mechanism, not the mechanism itself. No model provider is necessary for the core. AI assistance should eventually live behind an optional editor extension interface, with explicit consent and provider-specific API key or officially supported OAuth authentication; no silent fallback, shared browser credentials or claim that every provider offers OAuth.

## Layers

| Layer | Responsibility |
| --- | --- |
| Application | Editable traditional mathematics (Markdown/LaTeX), Lean source, navigation and diagnostics |
| Concrete language adapters | Compositional parsing and generation for each human language; Lean elaboration/delaboration |
| Shared semantic relation | A typed, contextual mapping from mathematical structures to realizations, inverse candidate retrieval and constraints; Mathlib concept inventory |
| Proof IR | Assertion-level arguments, inference roles, scoped operations, proof-route provenance, partial obligations |
| Typed core IR | Terms, types, universes, dependent contexts, stable occurrence identities, renaming/substitution |
| Mathematical environment | Lean kernel, elaborator, InfoTree, Mathlib and user libraries |

The two IRs must have explicit, versioned partial lowering/recovery contracts. Reuse Lean for type checking and definitional equality, not a parallel handwritten type checker. Unresolved material remains visible, and the original source is retained as a complement.

For a mathematical environment Gamma, let R_Gamma relate a supported semantic structure to its concrete language realizations. Both recognition and generation derive from this relation; matching is not a global inverse function. Lexical regex may identify tokens and local phrases, but composition, scope and type constraints determine candidate structure. Rank only semantically admissible realizations. Preserve statement/type fidelity separately from proof-route and source-edit fidelity; Lean proof irrelevance does not recover a mathematical argument.

## Priorities

1. Reproducible reuse experiments with pinned Mean, Informath and GF revisions; inspect licenses and compatibility before importing any code or data.
2. Unify existing mathematical representations, using the formal models, kernel judgment codec and scoped proof graph rather than discarding them ([#127](https://github.com/Liangebra/leanduet/issues/127)).
3. Implement one shared compositional grammar and typed environment-driven declaration mapping, with ambiguous/unsupported cases retained ([#128](https://github.com/Liangebra/leanduet/issues/128), [#130](https://github.com/Liangebra/leanduet/issues/130)).
4. Recover mathematical arguments from Lean source and evidence, informed by PROVERB, Isar and Naproche ([#129](https://github.com/Liangebra/leanduet/issues/129)).
5. Extend both directions incrementally, preserving identities, wording and local source ranges ([#4](https://github.com/Liangebra/leanduet/issues/4)); discuss preservation laws in [#7](https://github.com/Liangebra/leanduet/issues/7).
6. Test on progressively richer algebra, analysis and topology proofs, including reading an unmodified RH-related Lean project and authoring a traditional Tychonoff proof. A checked theorem alone is not acceptance: examine statement, route, local correspondence, readability and edits with all AI providers disabled.
7. Separate existing experimental provider interfaces into optional editor extensions; authentication is not part of mathematical semantics.

## Current boundary

The repository already contains scope-indexed mathematical models, a native kernel-judgment codec, a bounded controlled-language proof graph and actual Lean extraction/InfoTree observations. These are distinct representations, not a finished common IR. Existing language packs have separate rendering and alias tables. Free-document AI generation is an experimental opt-in feature, not a deterministic compiler. A bounded model-independent document bridge is under review in [#126](https://github.com/Liangebra/leanduet/pull/126). Complete textbook proof translation, fluent Chinese recovery for large projects, unrestricted round trips and an OAuth plugin system are not implemented. Third-party integration proposals are not claims of working integration.

See [semantic IR](SEMANTIC_IR.md), [research references](RESEARCH.md), [research methods](RESEARCH_METHODS.md) and [community agenda](COMMUNITY.md).

## Implemented integration boundary

See [native evidence and optional language adapters](../integrations/README.md)
for the executable paths, pinned upstream sources, tests and limits. The
recursive projection and the trace report remain different views. Neither
external vocabulary nor natural deduction line numbers enter kernel terms.

## Editing a checked application tree

The [argument editor](../integrations/paragraphs/README.md) maps each
typed application to a row, with argument edges as references and explicit
data arguments as fields. The original judgment supplies the complement.
The reverse path rebuilds an expected native term and a Lean candidate.
After Lean checks the patch, the editor compares the exported occurrence
with the expected term modulo bound names. This comparison distinguishes
two witnesses or two hypotheses of the same type. Existing binder, scope,
trace and document editing paths remain separate when an application
cannot be projected safely.
