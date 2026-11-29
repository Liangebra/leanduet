# Source and proof-term correspondence candidates

When a project declaration has both an imported elaborated proof tree and a
source InfoTree trace, LeanDuet can suggest links between the two views. The
browser-side matcher uses only two concrete forms of evidence:

- the same fully qualified Lean declaration occurs in a source tactic's
  elaborated references and a proof-tree node;
- a hypothesis occurrence has the same local name and recorded context index
  as a source-trace local reference.

Each source tactic keeps its original UTF-8 source range. Candidate proof paths
are navigable in the extracted tree. A single candidate is labelled
`unique_candidate`; repeated uses remain `ambiguous_candidates`; no shared
evidence produces `no_shared_evidence`. “Unique” means unique under this small
matcher, not a certified correspondence between mathematical arguments.

The matcher deliberately does not infer a proof-node link from tactic spelling,
goal text similarity, or matching types. This avoids treating `simp`, `apply`,
or a goal-state change as a complete natural-language explanation. The source
trace and imported proof tree are still separate observations of Lean, and a
shared declaration name can appear in several proof-term locations.

This feature supports navigation and future review of source/proof structure.
It does not generate Chinese prose, recover the author's intended reasoning,
prove semantic equivalence of passages, or turn an InfoTree tactic into a
mathematical step. A missing link means only that this matcher found no shared
evidence.
