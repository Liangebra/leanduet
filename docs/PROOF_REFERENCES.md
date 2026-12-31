# Which reference survives an edit?

Suppose an argument proves a fact once and uses it twice in `And.intro h h`.
After rewriting the proof, both argument ports still point to one result.
If either order of the two uses is admissible, we can identify the new
producer but cannot select a particular occurrence for a source highlight.
If the new proof instead derives two independent copies, a correspondence
preserving sharing is impossible even when Lean accepts the conclusion.

Use `scripts.proof_references.trace_reference` on two trusted
`proof_dependencies.project` snapshots. For example, suppose each root
consumes the same local fact twice. Positions are zero-based list offsets
within a snapshot, independent of Lean's argument indices.

```python
from scripts.proof_references import trace_reference

a, b = (before['root'], 0), (before['root'], 1)
x, y = (after['root'], 0), (after['root'], 1)
report = trace_reference(before, after, required=[a, b], focus=a,
                         candidates={a: [x, y], b: [x, y]}, complete=True)
assert report['decision'] == 'producer_only'
```

Keep the mathematical object ID in the caller. Retain both snapshots with
the returned witness maps. Each map takes old addresses to new addresses.
Look up the corresponding input rows for the raw evidence, role and index.
A witness demonstrates a possibility. Never silently pick the first one.

| Decision | What the supplied relation determines for the focused use |
| --- | --- |
| `unique_port` | One target occurrence, even if unrelated uses remain ambiguous |
| `producer_only` | One target producer with two witnessed choices of occurrence |
| `ambiguous` | Two witnessed choices with different producers |
| `conflict` | No alignment preserves the required uses and their sharing |
| `unresolved` | Incomplete relation or unavailable projection or port evidence |

## Contract and limits

The caller chooses the required old direct uses and supplies admissible
new uses for each. Extra new ports are allowed. A known empty set differs
from missing evidence. Only set `complete=True` after checking coverage
and eligibility for these exact revisions, including role, scope, type and
dependencies. The function cannot detect stale addresses that still exist.
Shared IDs, names or propositions alone cannot establish correspondence.

This checks only distinct occurrences and equality of their producers on
the declared domain. It assumes eligibility can be specified per pair.
Mutually incompatible scope transports, global proof-route constraints
and arbitrary virtual references need separate checks. No decision proves
mathematical identity, authorizes a rewrite or updates editor state.

## Why two matchings suffice

Group old uses by producer. An old group can travel to a new producer
exactly when its candidate ports there admit a matching covering the group.
Then match old groups to distinct feasible new producers. The chosen
inner matchings are disjoint because every new port has one producer.
Conversely any valid alignment restricts to these two kinds of matching.

Find one alignment, then forbid its focused producer at the focused use.
A second solution witnesses producer ambiguity. Otherwise forbid just the
focused port in the original options. A second solution now witnesses
occurrence ambiguity alone. Both checks concern the focused use, so an
unrelated symmetry cannot turn a forced answer into an ambiguous one.

Run `python -m unittest discover -s tests -p 'test_proof_references.py'`.

## From a reference witness to a complete family

A unique focus does not imply a unique global alignment. The matcher
returns at most two witnesses for the focused decision; another occurrence
can still have several admissible destinations. Never pass those witnesses
to `proof_certainty` as a complete family.

`enumerate_alignments(before, after, required=..., candidates=...,
complete=True, max_checks=10000)` enumerates the family under the same
sharing-preserving policy. It requires complete caller-supplied domains,
uses the existing joint matcher as a feasibility oracle, and returns
`decision='enumerated', complete=True, alignments=[...]` only after the
finite search is exhausted (including the known empty family).

Fix sites one at a time. Each partial assignment partitions the remaining
family by the next site's distinct candidate ports. The matcher rejects a
branch precisely when that restricted relation admits no joint alignment.
Thus every feasible leaf corresponds to one distinct total mapping, and
every admissible mapping belongs to exactly one leaf. The budget counts
feasibility calls, not elapsed time. On exhaustion, the result is
`decision='unresolved', reason='budget'`, with no partial family exposed.
The caller must still establish the completeness of the candidate relation
and independently checked scope, roles and type constraints. This helper
does not infer mathematical identity or authorize edits.

The returned total maps can supply the rows of the partial-certainty
checker after mapping each actual occurrence and its producer to claim
IDs. Do not declare completeness from a partial enumeration or from
candidate marginals. See [PROOF_CERTAINTY.md](PROOF_CERTAINTY.md).
