# Scoped expression realizations

The expression projection now visits explicit Pi binders and existential
lambda predicates, and applications of local functions or type families.
A bound occurrence is a native de Bruijn index. Local declarations retain
their slots. A binder domain is traversed before introducing its bound
variable; its body is traversed with the new binding. Thus a dependent
domain such as Y(x) is not a flat formula string.

Presentation names are selected without collisions with free locals or
enclosing binders. The native term still carries the original spelling.
The check distinguishes exact encoded syntax, alpha-equivalent syntax
(only binder annotations ignored), definitional equality alone, and a
different proposition. No source is automatically replaced.

Limits: explicit binders and explicit applications only; no inference of
implicit function arguments or coercions, no arbitrary constant notation,
no general type-universe presentation or free lambda syntax. Pi is rendered
as a typed binder; implication is not yet separately recognized. Lean
re-elaboration remains the authority for the candidate, not this projection.
