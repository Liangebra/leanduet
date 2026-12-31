# The geometry of partial certainty

## Which claims survive every alignment?

After a proof edit, a citation to the first use of `h` in `And.intro h h`
may point to either of two new occurrences. If both use the same producer,
the result can remain identifiable even when its highlight is ambiguous.

Try this from the repository root with Python 3.

```python
from scripts.proof_certainty import proof_certainty

rows = [['left'], ['right']]
rules = [(['left'], 'producer'), (['right'], 'producer'),
         (['producer'], 'citation'), (['left', 'right'], 'both')]
out = proof_certainty(rows, rules, complete=True)
assert out['certain'] == ['citation', 'producer']
assert out['contingent']['left'] == {'supported': 0, 'unsupported': 1}
assert out['unsupported'] == ['both']
```

Here `left` and `right` identify **where one old use went**. The rule
to `citation` presumes the caller already checked all other eligibility
conditions. `both` is a diagnostic for assigning that one use twice.

## Derive within each row, then intersect

A row lists facts from one entire admissible correspondence. The same
string must denote the same claim in every row. Use distinct IDs for
distinct revisions, roles and occurrences. Each positive Horn rule
requires all its premises in the same row. Several rules may support
the same head. An empty premise list asserts an unconditional fact.

For a nonempty family W and rules R, the greatest justified set is

    C(W) = intersection over w in W of closure_R(w).

Intersecting the inputs first loses the producer. Pooling the inputs
first invents `both`. Even keeping the frequency of each fact fails.
Consider two references whose destinations have labels 0 or 1.

| Admissible pairs | Labels of A | Labels of B | Do the labels agree? |
| --- | --- | --- | --- |
| (0,0), (1,1) | 0 or 1 | 0 or 1 | Always |
| (0,1), (1,0) | 0 or 1 | 0 or 1 | Never |

Encode agreement by two rules, one for each matching pair. Individual
labels are ambiguous in both families. The joint claim separates them.

## What the report licenses

- `certain` lists every atom derivable in all rows. Different rows may
  justify it by different routes. A common proof term need not exist.
- `contingent` gives a supporting row and a row without support for each
  remaining possibility. Retain the ordered input for inspection.
- `unsupported` lists mentioned atoms derivable in no row. Lack of
  support gives no proof of negation. Cycles alone supply no evidence.
- `unresolved` covers undeclared completeness and missing rows. A known
  empty family gives `conflict`. One row with no facts is still a world.

Only declare completeness for a checked, exhaustive family under one
fixed policy. Two example witnesses from a matcher need not exhaust it.
Omitting a single counterexample can promote a contingent claim to
certain. The checker cannot detect such an omission, stale evidence,
incompatible scopes, or unsound rules. It neither infers mathematical
identity nor authorizes an edit. There is no automatic UI change.

## Verification

[ProofCertainty.lean](../research/ProofCertainty.lean) defines a model as
any set containing a row's facts and respecting every rule. Each productive
round removes at least one missing rule head. After at most as many rounds
as rules, the closure is itself a model and lies inside every model.
Theorem `greatest` proves that a proposed list is contained in the output
exactly when all its members are justified in every model of every row,
with a nonempty family required for justification. Theorem `refinement`
preserves certainty when narrowing a family without emptying it.

The Lean proof covers the executable Lean core. Python also validates
inputs and reports witnesses. Its tests independently enumerate truth
assignments on three atoms, and use LeanDuet's native projector with a
policy that ignores argument position in the two-use example.

```sh
lean research/ProofCertainty.lean
python -m unittest discover -s tests -p 'test_proof_certainty.py'
```
