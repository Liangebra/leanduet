# Comparing several proof outputs

Use scripts/proof_regions.py only with a complete native proof-ports-v1
projection. Run inspect_region before changing any edges. It reads
resolved producers, including transparent proof definitions. It reports
every role occurrence with its original consumer, position and evidence.
Event iteration order is immaterial. IDs and list positions are local to
a snapshot. Never align independent proofs by matching those IDs.

## Two separate checks

Let R be the union of internal events I and retained outputs O. Inputs
are edges into R from outside. An edge out of R must start in O if the
exterior stays untouched. Absence of edges from I to the exterior is
necessary and sufficient to avoid dangling exterior proof references
when removing I and replacing inputs at O. This assumes all outputs and
the original root survive. Exporting another producer changes the
interface. Check again with that producer retained.

Even a closed region can fail a different test. Replace R by one vertex,
discard internal edges and retain every crossing occurrence. In a DAG
this quotient is acyclic exactly when no directed path leaves R and
returns through one or more exterior vertices. Indeed any cycle must
pass through the new vertex. Removing it leaves the exterior segment,
and conversely that segment produces a cycle. For a → q → b, grouping
a and b alone fails. Keeping separate output dependencies or including
q can avoid the cycle. Neither test checks type or binder legality.

## Comparing a derived view

First align a declared set of sites by output, consumer, role and
occurrence. Keep direct references to the snapshot, original event and
proof port for hidden sites. Include output labels as sites even if two
outputs denote the same event. Distinguish virtual references from
actual direct uses. Supply the entire required domain to compare_sites.
An incomplete domain or unknown producer leaves sharing unresolved.

For each aligned site record one pair (old producer, new producer).
Include pairs for fixed objects under labelled anchors. The union of
these constraints is the graph of a bijection on observed supports iff
it is single-valued in both directions. These are exactly preservation
and reflection of equality of producers. An inconsistent forward map
witnesses a split, an inconsistent reverse map a merge. A single pass
checks both. Separately comparing many patches misses cross-patch
conflicts unless their maps and inverse maps agree wherever defined.
A partition alone records neither rule heads nor the order of inference.

The caller still owes a typed role correspondence. Check the dependent
telescope, introduction sites, substitutions, type-valued dependencies,
rule instances and output judgments in the original context. A
proof-port observation cannot authorize an edit in the recursive IR.
For an endpoint-only explanation one can hide sharing, provided later
reuse queries are explicitly unsupported or recoverable from evidence.
