# General dependent proof substitution

This extends the existing recursive proof projection and dependency-closed
renaming. A substitution is an explicit list of source slots and expressions
well-scoped in the target context. Multiple slots may map to the same term,
and images may contain applications, constants, abstractions, or proofs.
The original telescope is checked in a freshly reconstructed context.

For Gamma = (x1 : A1, ..., xn : An), a substitution Delta -> Gamma must
satisfy Delta |- ti : Ai[t1/x1,...,t(i-1)/x(i-1)]. For a local definition,
the image must also be definitionally equal to its transported value.
The backend verifies each condition in telescope order, using the existing
Lean expression decoder with a map from source slots to target expressions.
Each image is independently decoded in Delta, so a parallel substitution
never recursively substitutes inside its own images. The transported proof
and type are checked in Delta and structurally compared with the browser
candidate. The existing declaration planner checks the resulting dependent
application as well.

The browser validates scoping, computes the dependency closure and plans
substitutions; it does not certify dependent typing. It supports composition
of substitution tuples. The existing shallow model in Dependent.lean now
has context-morphism extension, lifting, and compatibility laws for
dependent application. These laws concern that model, not a formal
correctness theorem for the entire JSON runtime or Lean kernel.

Research references:
- Lean.Expr native abstraction, instantiation and replacement:
  https://lean-lang.org/doc/api/Lean/Expr.html
- Autosubst 2: Reasoning with Multi-Sorted de Bruijn Terms and Vector
  Substitutions, CPP 2019: https://ps.uni-saarland.de/extras/autosubst2/
- Beluga, contextual objects and first-class substitutions:
  https://complogic.cs.mcgill.ca/beluga/
- Abstractions for Multi-Sorted Substitutions, ITP 2024:
  https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2024.32

No third-party code or dependency was imported. Substitutions remain
explicit; no automatic image discovery, universe-level substitution,
arbitrary cross-environment migration, equality transport between
non-definitionally-equal types, or whole-language translation is claimed.
