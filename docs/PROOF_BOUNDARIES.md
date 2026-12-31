# Local replacement in a proof-port projection

Use scripts/proof_boundary.py on a complete trusted proof_dependencies.project
snapshot. Edges point from producer to consumer. Each occurrence carries
its consumer, role, argument index, list position and evidence. Positions
are snapshot-local. Resolve transparent aliases before inspecting a region.

Let S = I ∪ {o}, where every interior event in I reaches the surviving
output o inside S. Deleting I and changing only o requires no edge
I → V∖S. Otherwise an untouched consumer refers to a deleted identity.
This is necessary and sufficient for avoiding dangling exterior proof
ports in this edit, assuming a valid replacement at o and a surviving root.
Every remaining exterior edge keeps both ends, role and multiplicity by
construction. No cycle arises when the new inputs are exactly the old
incoming producers, since each already reached o. Repeated uses of o are
safe. Two internal paths from one producer can still encode meaningful
sharing, so closure alone never licenses erasing them.

A rule witness must also exhibit a bijection from incoming occurrences
to replacement roles, preserve producer identity and verify the output
judgment Γ ⊢ d : P. Check actual typed terms in the recursive proof IR,
including instances, dependent types, binder ownership and any uses
outside proof ports. Transport between contexts needs a checked map of
the dependent telescopes. Printed names and equality of propositions
cannot identify producers. Missing evidence leaves the edit undecided.

With an escaping intermediate, retain its identity and all incident
occurrences in a larger view, for example by annotating a region without
deleting vertices. Duplicating it for each consumer changes the equality
relation on sources of port occurrences, even when Lean accepts both terms.
The inspector describes the original projection only. Keep derived
graphs separate and recompute downstream support after actual rewiring.
