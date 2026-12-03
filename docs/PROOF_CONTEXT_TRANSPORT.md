# Dependency-closed proof transport

This extends the recursive native proof projection and the same declaration
application planner. For a checked judgment Gamma |- d : P, take the free local
slots in d and P, and recursively include the slots in their types and local
definition values. A transport request specifies an injective map of this
dependency closure into the selected target context Delta. In the usual
contravariant notation it is a restricted substitution Delta -> Gamma.

For each mapped source declaration x : A (or x : A := v), its target must
have exactly the renamed type A[sigma] and, for a let, the renamed value
v[sigma]. Binder mode must agree; internal declarations are not transported.
Free slot occurrences are renamed structurally; bound de Bruijn indices,
constant identities, universe levels, and constructor order remain unchanged.
Maps are explicit and never inferred from equal names or proof irrelevance.
Unreferenced locals do not need to be present in Delta.

The output is a candidate term and type, not a new checked judgment.
The existing declaration application planner can use it as a proof argument.
Lean decodes it in the actual target context, checks the full target context
against the plan, checks the dependent argument type, and checks the final
application. A stale target context or unresolved metavariable cannot be
silently accepted. Arbitrary substitutions by expressions and defeq-based
matching are intentionally not implemented yet. The proof slots are local to
a source revision; do not reuse a plan across revisions.

The operation supports composition of explicit injective maps. The composed
map still needs to be validated against the actual source and target.
Regression cases cover dependency closure, missing or mismatched mappings,
identity composition, scoped proof transfer and a nested lambda subproof.

Background: context morphisms and substitution stability in dependent type
theory (https://doi.org/10.1112/blms.12997), and native Lean expression
representation (https://lean-lang.org/doc/api/Lean/Expr.html).
No new third-party dependency. The structural checks are conservative and
are not a formal proof of a general substitution theorem.
