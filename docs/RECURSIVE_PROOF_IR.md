# Recursive proof IR: native judgments as composable evidence

Research basis: Lean MetaM's inferType, telescope operations and scoped
expressions (https://leanprover-community.github.io/lean4-metaprogramming-book/main/04_metam.html);
Isabelle/Isar's structured proof contexts
(https://isabelle.in.tum.de/dist/library/Doc/Isar_Ref/Proof_Script.html);
PROVERB's separation of assertion-level abstraction from verbalization
(https://escholarship.org/uc/item/3b11v83m).
Pantograph (https://github.com/leanprover/Pantograph) is relevant for future
persistent Lean sessions, not a dependency here. No third-party code copied.

The existing native judgment codec remains authoritative. The proof projection
adds occurrence edges for actual proof-valued application heads/arguments,
lambda bodies and local definitions. Each node has a checked judgment in its
own context. The original expression retains all non-proof arguments and
uninterpreted constructors, including implicit arguments and universe levels.
A browser reconstruction closes a newly introduced slot at the correct
de Bruijn depth and compares the exact encoded expression at each node.
This comparison is not proof by browser type checking: native Lean checks
every judgment and the declaration application engine checks each new argument.

The declaration application planner now accepts a reconstructed subtree
as an explicit proof parameter alongside existing local slots. The backend
decodes it in the live local context and checks the dependent domain, then
checks the whole application. No proof search or arbitrary Lean text is
required for this operation. Different contexts are not automatically
transported; local slots are revision-local, not globally stable.

The recursive inspector is bounded to 48 proof occurrences and depth 24,
with existing encoding and response limits. Opaque nodes remain explicit.
A full subtree may still be expensive; this is not a compressed graph or
incremental editor. Native metadata is omitted by the existing codec.
Projection paths are internal, not source ranges. This is an initial bridge
between native terms and compositional application, not yet a replacement for
the controlled-language proof graph, the Nat/Prop formal model, the narrative
reader or unrestricted natural-language compilation.
