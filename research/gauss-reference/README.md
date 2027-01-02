# Gauss proof-reference calibration

This read-only experiment complements #129 with independent, nontrivial
Mathlib proofs from Nikolaos Nikolaou, [How Far Apart Are Two Proofs?](https://arxiv.org/abs/2611.31811v2).
The [original Lean corpus](https://github.com/nnikolaou/Proof-space-similarity/blob/c8c2fcf8df475c804a4940b0325832962e6f2737/ProofDist/Gauss.lean)
is MIT-licensed (license included in the reduced fixture). Upstream uses
Lean 4.37.0-rc1. This fixture retains the four selected proof bodies verbatim,
but selects narrow imports and omits the other proofs to run on LeanDuet's
Lean 4.19.0 and Mathlib v4.19.0.

We distinguish the theorem statement, the proof expression, the local direct
use of evidence and its source location:

| Rewrite of induction I | Kernel proof α-equivalent? | Focused direct use |
|---|---|---|
| Ialpha: rename | yes | Unique raw port under the checked path-preserving policy |
| I': explicit recursor and extracted step | no | Scoped candidate observed, transport unresolved |
| Gp: pairing | no | No selected induction hypothesis to carry over |

All six pairs have definitionally equal statements. Each proof and the extracted
step were accepted without sorryAx or additional axioms. The original and renamed
proofs have 332 raw projected nodes and 168 events each; the explicit recursor
has 320 and 160, pairing 124 and 63. These counts are observations, not a
proof similarity metric.

The induction hypothesis is consumed at zero-based Lean argument index 5 of
`congrArg` in the three induction proofs. In I' the
consumer context is different: the extracted step introduces `2 * (n+1)`
rather than `(n+1) * 2`, and the binder type contains a motive application.
The proof-route relationship is not established by simply pairing equal names,
slots or conclusion types. The raw port is **not** a source highlight: all
three local-use records had null source ranges, and the original-identifier
channel did not provide either `ih` or `IH`. This is a concrete reason to
retain a verified local mathematical reference independently of its exact
source location. No automatic editor update, new general matcher, or
mathematical equivalence between arbitrary proofs is claimed.

## Reproduce without a model

Use a disposable checkout, since copying the fixture into the project and
Lake's build will create files. From the LeanDuet repository root with the
Lean 4.19.0 toolchain on PATH:

```sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git /tmp/duet-gauss-mathlib
(cd /tmp/duet-gauss-mathlib && lake exe cache get \
  Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean \
  Mathlib/Algebra/BigOperators/Intervals.lean \
  Mathlib/Algebra/Group/Action/Defs.lean Mathlib/Tactic/Ring.lean)
python research/gauss-reference/run.py /tmp/duet-gauss-mathlib /tmp/duet-gauss-report.json
```

The pinned Mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The runner checks the actual statement comparisons, transitive axiom lists,
independent kernel expression alpha-equivalence, scoped direct use and
projection. It does not invoke a model. Add `--evidence NEW.json` to retain
the source/term evidence (large). An existing differing fixture is refused.
The observed report was run against LeanDuet main `98d69db`; assertion alignment
remained unresolved in all four cases. Candidate completeness is restricted to
the full alpha-renaming with exact raw path transport. The extracted-step and
pairing cases intentionally remain unresolved, not false proof claims.

## Whole-proof transport follow-up

The restricted exact-path policy now checks all projected ports, including
repeated uses of one producer, rather than only the selected induction
hypothesis. Given independently established proof-expression alpha
equivalence, matching raw paths, scopes, producer links and proof interfaces
supply singleton candidate domains. The joint matcher then checks the
complete alignment family. A mismatch returns unresolved rather than
inferring an alternative correspondence. Equal statement types alone
never activate this policy.

The new runner reports `wholePathTransport` separately. The committed
`observed.json` is the historical #188 experiment, not a measurement of
this extension. A new run is needed to obtain the whole-proof count.
The extracted-step and pairing proofs remain unresolved, and no source
highlight or editor rewrite is authorized by the diagnostic.
