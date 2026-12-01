# Compositional expression realizations

Reuse the presentation AST and native kernel judgment, without introducing
a parallel type checker. Reviewed operator realizations identify exact Lean
declarations (Eq, And, Or, Inter.inter, Union.union, Set.preimage, Set.image).
The actual signature telescope supplies explicit argument positions; hidden
types, instances and universe parameters remain in the native expression.
Recovery recursively visits operands and retains each original expression.
Unsupported heads, ambiguous local names and partial applications fail visibly.

The existing Lean formula elaborator then rechecks the generated presentation
against the original selected goal. Separate exact native structure from
definitional equality; neither implies faithful unrestricted natural prose.

Traditional inverse notation is enabled only under an explicit set-preimage
interpretation. The explicit preimage macro and Lean notation are available
without that switch. No inverse-function semantics is inferred from typography.

This is a bounded goal-formula view, not arbitrary expression recovery, general
binder recovery, proof-route reconstruction or a complete textbook compiler.
