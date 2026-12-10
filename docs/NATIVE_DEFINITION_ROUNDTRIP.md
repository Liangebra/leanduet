# Native definition reading and exact closed-structure round trips

This is the first bounded reverse-language migration after #169. It
does not replace the existing expression realization or proof-reading
systems, and does not claim unrestricted mathematical prose generation.

## Native extraction

Read an explicit list of definitions from a trusted Lean source. Use the
actual ConstantInfo.defnInfo, lambdaTelescope, instantiateForall,
mkForallFVars and mkLambdaFVars. The checked context codec retains
parameter identities and their dependent types. Require the native
telescope abstraction to reproduce the original encoded closed type and
value exactly. The original declaration and the regenerated declaration
are compared using actual checked kernel expressions, not their names,
pretty text, or mere definitional equality.

References inspected: Lean v4.19.0
[Meta.Basic](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Meta/Basic.lean),
[Declaration](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Declaration.lean),
and the existing checked expression codec. No external dependency.

## Surface projection and reverse check

Use Lean's pretty-printed type/value and explicit parameter types as
candidate realizations, then the existing formula compiler and document
grammar. This is a controlled mathematical representation, not natural
language understanding. Generate a mathematical document with named
definitions, parameters, type and value. The editor requests an independent
fresh native document check in a separate environment containing only
the imports and selected declarations, in the authored order. Compare
the exact serialized closed types and values of the admitted native
definitions against the original native expressions. Reject differences
including reordered arguments, annotations encoded in the IR, and
missing source-local dependencies; no equivalence guesses. This also
allows a standalone single definition document.

The document toolbar action "Read definitions" requires explicit
confirmation before executing the trusted current Lean source, then
confirmation before replacing the left Markdown. The right source is
preserved; stale responses after source changes are discarded. The
generated candidate remains subject to separate Lean compilation and
transitive axiom audit. No automatic claim about fidelity to informal
mathematical meaning, code comments, modifiers, or attributes.

## Acceptance

Tests cover a constant, a parameterized predicate referencing it, a
dependent identity definition, exact closed expression comparison,
tampered results, standalone edits, missing dependencies, and rejected
nondefinitions/implicit parameters. The Chromium test reads a real
definition into the left document and retains the right source. Full CI
must pass before merge.

## Limits

The current reverse realization is deliberately conservative: explicit
visible parameters only, no universe parameters, unsafe definitions,
arbitrary let telescope recovery, recursive definitions requiring
unsupported syntax, notation inference, or unsupported expression
surface forms. Existing definitions from a file may depend on declarations
not selected or not imported; independent reconstruction rejects such
cases. This is an explicit read/reconstruct action, not continuous
bidirectional edit synchronization. The next migration should connect
the checked definition representation with compositional expression
realizations and stable occurrence/source anchors, retaining unsupported
syntax as complements instead of increasing ad hoc language rules.
