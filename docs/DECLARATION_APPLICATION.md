# Environment-driven declaration application

A bounded bridge from native declaration signatures to the existing kernel
judgment codec. The browser planner assigns telescope positions to local
slots; it does not generate arbitrary executable text or claim to check types.
The native adapter creates fresh universe metavariables, instantiates the
dependent telescope in order, checks selected arguments and unifies the
conclusion with the goal. It invokes Lean instance synthesis only for instance
binders. Unresolved metavariables are rejected; all proof arguments must be
supplied. The result is a round-tripped native kernel judgment.

Recovery preserves exact declaration identity, universe levels, full arguments
and local slots. Equal-typed hypotheses are not identified. Stale goal and
local name/type are rejected. Slots are revision-local.

Limitations: fully saturated proposition-valued declarations; visible local
arguments only; no nested supplied terms, general proof search, automatic
natural-language matching, server endpoint, or decoder into indexed Nat/Prop
Derivation. Completeness of constraint solving is not claimed.
