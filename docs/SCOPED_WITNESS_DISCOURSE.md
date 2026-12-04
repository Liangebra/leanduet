# Scoped witness discourse

A bounded extension of the existing checked discourse engine. The user
names an existing existential proof, chooses fresh local names, and states
the witness property. Native Lean inspects the existential's carrier and
predicate, opens the two locals with withLocalDeclD, checks that the stated
property agrees with the actual instantiated predicate, and runs the same
straight-line discourse checker inside that scope. Each checked branch is
abstracted over both locals and closed using Exists.elim. The result is
checked and encoded only after returning to the outer context.

The witness is not a global assumption and may not escape the branch.
No Classical.choose, automatic existence proof search or new axiom is
introduced. An unproved branch returns no closed proof. Name collisions,
non-existential evidence and mismatched predicates are rejected. The
browser retains alternative checked routes and requires the existing
replacement check before editing the source.

The controlled Chinese entrance is:
  由 h，取 $n$，使 $P$，记证据为 hp。由 $P$ 且 $Q$，得 $P \land Q$。
It requires an explicit local proof name and explicit witness property.
The branch currently uses up to three existing inference sentences and
one existential opening, not unrestricted natural language or nested
case analysis. The proof index is bounded and incomplete.

Engineering reference: Lean v4.19.0 RCases.lean and native Exists.elim;
use native local context creation, abstraction and elimination rather
than a separate scope calculus. See OBJECT_PRESUPPOSITIONS.md for the
related research on presuppositions. Tests cover actual local evidence,
dependent predicates, closed context, invalid evidence, name collision,
and an unresolved branch. CI must pass before merging.


## Dependent introductions and explicit witness reuse

The initial dependent-witness regression exhausted the declaration search
budget during existential reintroduction. Keep the selected witness
explicit: a discourse step can supply an exact declaration and ordered
explicit object names. The language realization "以 $n$ 为见证，" selects
Exists.intro with n, while the native telescope and existing builder
check its predicate and evidence. No enlargement of search limits or
unchecked witness assignment. The API also allows other exact declarations
with their explicit object operands.

The same passage checker now supports one to three goal-driven introductions
via /api/intro-discourse. An arbitrary object or assumed proposition must
match the next actual Pi domain of the selected goal. Its body is
instantiated with the fresh native local; the rest of the passage is
checked recursively, then closed with mkLambdaFVars. Neither arbitrary
objects nor assumptions are introduced globally. Negative tests reject
wrong domains and mismatched introduction roles. This is bounded and
goal-directed; nested mixed eliminations and full document compilation
remain future work. CI required.
