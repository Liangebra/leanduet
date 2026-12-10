# Contextual open mathematical obligations

First implementation slice of phase 3, following #150 and the shared native proof projection (#158). This is not a separate theorem prover.

## Semantics

A checked judgment Gamma |- d : P cannot contain unsolved metavariables. In a draft, an obligation H is indexed by its creation telescope Gamma_H and its expected type. An occurrence of H carries a substitution from the occurrence context to Gamma_H. Initially, applications create holes in their live local context and carry only the identity substitution. IDs and local slots are result-local, not persistent cross-revision or native MVarId identities.

An open application retains the native term structure, including determined arguments and draft-only hole(id) nodes. The same expression encoder handles the constructors of checked and open terms, but the checked decoder and checked browser validator reject open syntax. Unknown implicit expressions and universe levels remain explicitly unresolved, not silently converted into evidence. The partial expected type of an obligation may refer to another hole; dependencies are taken from actual Lean metavariable occurrences. The checked type field remains null until the native type is determined.

The JSON contextual-obligation record contains schema, id, origin, context, type, partialType, typeStatus, proofIndex (if an application), substitution, requires, and native-matched local choices. Scope and structural validation reuse the checked judgment codec. Dependency cycles, stale slots, unknown hole references and incompatible occurrence contexts are rejected. Contextual obligation records never claim a checked term. A blocked scoped discourse retains the failing premise and conclusion in their creation context; the outside goal depends on those records without promoting their local variables or proofs. Remaining discourse steps are counted, not falsely elaborated.

## Implementation boundaries and references

- [Lean 4.19 Meta.Basic](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean): native local context, fresh metavariables, MVarId.withContext, state snapshots. Use the actual hole creation scope.
- [Lean CollectMVars](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/CollectMVars.lean): traverse native expressions to identify metavariable dependencies rather than matching pretty-printed names.
- [Contextual Modal Type Theory](https://www.cs.cmu.edu/~fp/papers/cmtt05.pdf): contextual metavariables and explicit substitutions motivate the obligation/occurrence distinction; this is a bounded implementation, not a formalization of the paper.
- [Pantograph GoalState](https://github.com/leanprover/Pantograph/blob/dev/Pantograph/Goal.lean): native state and root goals, not a second type checker. Rebuild the current bounded application from the explicit plan in a fresh Lean invocation; do not serialize native state handles as durable IDs.

Existing native declaration application and object construction routes emit the same obligation format; new mathematical drafts and scoped discourse use it as well. Old browser-only inference remains for not-yet-migrated syntax, not a fallback for admitted native drafts.

A controlled new document may contain the generic line `应用 And.intro | | hp ?`. This requests an exact native declaration, explicit object arguments (empty here), and explicit proof argument names or question marks. The UI offers matching local slots, retains the original source and reruns the whole native application with an explicit selection. Partial choices live in the current result; editing or recompiling the source invalidates them. The existing candidate-loading and independent Lean compilation/axiom audit remain mandatory. No tactic search, no fake assumptions, no sorry.

## Acceptance and next slice

Native/browser regressions cover same-typed evidence choices, genuine dependent proof types (R ?h), incompatible evidence, unknown references, cycle rejection, branch-local witness contexts, no export while incomplete, and independent re-elaboration after resolution. CI acceptance is required.

Not yet implemented: arbitrary context substitutions on hole occurrences, persistent cross-revision identity/reconciliation, dependency-aware incremental replay, complete partial trees for arbitrary nested discourse, editing proof evidence by arbitrary terms, general constraints between unknown types, and native sessions persisting across requests. The next slice should connect the existing checked context-transport API to open occurrences, not extend theorem-specific rules. No third-party code copied and no new dependency.


## Context morphisms (next migration slice)

The same simultaneous substitution planner now serves checked proof
substitution and single-context open applications. For a source telescope
Gamma and a target telescope Delta, a plan carries one explicit term per
source slot, scoped in Delta. It retains the original hole ID and creation
telescope; an occurrence is interpreted as H[sigma], not as a new unrelated
metavariable. Partial expected types and the application term are transported
structurally, preserving hole dependencies and bound indices. Substitution
images are inserted simultaneously, never recursively substituted into
themselves. Anonymous unresolved terms and universes are rejected until
they have an explicit identity. Scoped discourse with several creation
contexts is not supported by this slice.

The native adapter shares the existing dependent telescope check between
checked proof substitution and the new context-only check. The source
telescope is reconstructed in a fresh Lean local context; the target must
match the live target telescope exactly. Each image is checked against the
source type after the preceding images, including definitional preservation
of local let values. The result explicitly says context-checked and
proofChecked=false. This does NOT yet re-elaborate H[sigma] in a native
metavariable context or certify the transported partial term. Only structural
plans are returned by the browser; no executable Lean output or UI flow
is added in this slice. IDs remain result-local; callers must retain the
environment and revision, and no cross-environment equivalence is claimed.

Unit tests cover arbitrary scoped images, capture boundaries, simultaneous
substitution, identity preservation, anonymous unknowns and missing mappings.
The native integration test uses the original dependent proof application,
a larger target telescope, and both ill-typed and stale substitutions.


## Native reconstruction of one occurrence

A transported open application now includes the original term and type.
The native adapter reconstructs the target telescope, validates the
explicit context morphism, then decodes each named expected type in
dependency order and creates a fresh syntheticOpaque metavariable.
The same result-local ID is mapped to the same native Expr throughout
the reconstructed occurrence. Source expressions are decoded with the
checked substitution images, target expressions in the target slots;
both must preserve structure. The native checker verifies the open term
and expected type, checks that all explicit obligations remain unassigned
and occur in the term, and round-trips the encoded syntax. The state is
restored after the check. The response is open-checked, proofChecked=false,
not a checked judgment or a proof export. No implicit proof search occurs.

This is occurrence-local reconstruction only. It does not yet create
one abstract metavariable in Gamma and instantiate it across multiple
different substitutions, nor solve and propagate a shared assignment.
The supported fragment has a single creation telescope, explicit named
holes and determined universe levels. Anonymous unknowns, distinct
creation telescopes, cycles, missing dependencies and stale contexts
remain outside this slice. No native IDs are persisted. The Python
entry point is an internal integration interface, not a UI or HTTP route.
A native regression checks dependent R ?h, structural correspondence,
wrong dependency/order/type, detached holes, and stale/ill-typed mappings.
Full CI must pass before claiming native runtime acceptance.

Reference: Lean.Meta.Basic (https://lean-lang.org/doc/api/Lean/Meta/Basic.html)
distinguishes inferType from Meta.check; both are used here, as inference
alone does not validate all arguments.
