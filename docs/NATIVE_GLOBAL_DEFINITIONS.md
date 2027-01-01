# Global mathematical definitions in the shared native environment

Stacked on #168. A mixed document is an ordered telescope of declarations:
definitions extend the environment with typed values, and theorems extend
it with checked evidence. Both use the same local context abstraction,
kernel admission, dependency extraction and command snapshot boundary.

## Native semantics

For a definition Gamma |- v : A, close the existing explicit dependent
telescope with mkForallFVars / mkLambdaFVars, preserving local lets.
Use the native DefinitionVal with safe regular reducibility hints computed
by Lean.getMaxHeight, as in Lean v4.19.0's nonrecursive definition path:
[Declaration](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Declaration.lean),
[Environment](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Environment.lean),
[PreDefinition.Basic](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Elab/PreDefinition/Basic.lean).
Reuse the same synchronous kernel admission helper for definitions and
theorems. Reject unresolved metavariables, recursive references, recovery
axioms and transitive sorryAx dependencies. Restore the original environment
on failed admission. Only native theorem/definition constants satisfy
the subsequent-section guard. Exact direct dependencies come from the
closed native expressions, not text matching. Keep the entire visible
prefix as the conservative invalidation domain.

A definition result retains the same context-indexed checked judgment
codec as existing terms; it is not mislabeled as a proof of a proposition.
Definitions may produce data, types or predicates. Native definitional
equality handles their unfolding and downstream type constraints. No
additional JavaScript mathematical rewrite or inference rules.

## Example (bounded concrete syntax)

    **定义** nativeZero
    定义类型：$Nat$。
    定义值：$0$。

    **定义** nativeAtZero
    给定 x：$Nat$。
    定义类型：$Prop$。
    定义值：$x = nativeZero$。

    **定理** nativeZeroTwice
    假设 h：$0 = 0$。
    证明目标：$nativeAtZero 0 ∧ nativeAtZero 0$。

    **证明**
    由 $nativeAtZero 0$ 且 $nativeAtZero 0$，得 $nativeAtZero 0 ∧ nativeAtZero 0$。

Change only nativeZero's value to 1. Both definitions remain well typed;
the third declaration must be blocked because the available local proof
no longer matches its expected premise. Undo should restore the result.

## Integration and acceptance

A global definition uses a whole-line named heading, existing explicit
telescope syntax, and explicit type and value. The existing inline
local definition remains a let. Both the cold document checker and
versioned LSP commands call the same section transition. The editor
and file export share this endpoint; no separate inference path.
Export uses noncomputable def for checked definition candidates and
still requires independent Lean compilation and transitive axiom audit.
The declaration-level source map does not assert sentence-level fidelity.

Tests cover the actual mixed-document grammar, parameterized definitions,
dependent data parameters, exact native dependencies, transitive definition
value changes without edits to downstream text, invalid/recursive values,
request isolation, warm/cold equivalence and undo. A Chromium case
exercises the actual editor and preserves prior Lean text on failure.

Limits: two to eight named sections in the existing formula grammar,
closed nonrecursive definitions with explicit types and values. No
arbitrary inductive/recursive definitions, new universe polymorphism,
open definition values, arbitrary natural-language definitions, or
fine-grained dependency scheduling beyond Lean's conservative command
prefix. Local lets and instance binders cannot be mixed in the current
export fragment. CI is the acceptance gate; no performance claim.
