# Contextual declaration inference

This is the next conversion-driven step after #147–149. It extends the
existing declaration application pipeline, not a separate elaborator.
The user names a declaration or a known concept and ordered proof evidence.
In check mode, the selected judgment supplies an expected conclusion.
In infer mode, the selected judgment only supplies its context and a
staleness anchor; the actual conclusion is inferred from the application.
The native telescope, metavariables, isDefEq, and instance synthesis solve
object/type arguments. No theorem-specific algorithm is introduced.

An explicit ? in an ordered proof-premise list creates a syntheticOpaque
proof metavariable. It is not solved by proof search or exported as a
checked theorem. If the application is blocked, its unresolved proof
obligations are reported by binder index and type (when fully determined)
in the selected local context. Types with unresolved metavariables are
display-only diagnostics, not portable evidence. The browser keeps the
input query and requires the user to provide the missing premise.
This is not yet a persistent contextual metavariable graph or a complete
higher-order unifier. Instance errors and other failed native checks remain
not-validated; resource limits and missing data can also block inference.

The batched API preserves old check mode semantics, and snapshots/restores
native elaboration state across candidates. In infer mode the editor
displays a checked conclusion and term but does not stage an incompatible
replacement. Checked mode retains the existing replacement validation.
Regression tests start inference at an actual proof premise, whose type
differs from the declaration's conclusion; compare full native proof
structure, and require a typed missing premise without proof export.
Mathlib's IsCompact.union (pinned v4.19.0, Compact.lean) is exercised by
exact declaration name, without adding a custom inference rule or alias.
This is one controlled named-declaration case, not unrestricted prose.
