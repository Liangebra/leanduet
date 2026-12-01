# Real-provider translation trials

These trials are distinct from CI's mocked-provider integration checks. They
are opt-in local experiments, not a benchmark score or a proof of semantic
fidelity. Configure a trusted OpenAI-compatible provider through
`LEANDUET_AI_URL`, `LEANDUET_AI_MODEL` and optionally `LEANDUET_AI_KEY`.
Do not commit credentials, private documents or trial reports. Install Node,
Python and the intended Lean/Lake toolchain. Build the selected project's
dependencies before starting a trial.

## A. Lean to traditional mathematical prose

Select a real declaration in an unmodified checkout and run:

```sh
python scripts/translation_trial.py read --project /path/to/project \
  --path relative/path.lean --declaration Namespace.theorem \
  --send-to-provider --output rh-reading.json
```

The report records the exact selected source digest, bounded evidence packet,
coverage, model identity as configured, durations and cited draft. The
configured provider receives selected source and Lean-produced evidence.

## B. Ordinary Chinese and LaTeX to Lean

Start with the independent Alexander-route document, not a quotation from
Zhang Dexue. Subsequently substitute a legitimately obtained textbook proof
to test the intended user case. Do not give the provider the existing Lean
sample as an answer key. The authoring request includes bounded toolchain and
Lake dependency-version hints, not project paths, dependency URLs or project
source. These hints do not prove that any particular Mathlib lemma exists.

```sh
python scripts/translation_trial.py author research/tychonoff/TychonoffAlexander.md \
  --project /path/to/mathlib4 --send-to-provider --output tychonoff-draft.json
```

Inspect the returned JSON and the raw candidate code, including imports and
declarations. Do not run untrusted generated Lean: Lean elaborators and
tactics are not sandboxed. After reviewing the exact candidate:

```sh
python scripts/translation_trial.py verify tychonoff-draft.json \
  --project /path/to/mathlib4 --allow-lean-execution --output tychonoff-check.json
```

Generation and verification write different reports. The verifier checks the
source and candidate digests and declaration names; it does not repair the
candidate or silently substitute a known proof. A provider's failure to
produce a candidate is a valid experimental outcome. Reports retain the bounded
raw provider response in base64, including malformed JSON, and record the
configured environment, available Git revision, tracked-change flag and manifest
hash. Verification refuses a changed recorded environment. A failed provider
request is saved as a failed trial (without arbitrary exception text). A dirty or
non-Git project is not a fully reproducible environment; use a clean checkout.

## Acceptance before claiming the two user scenarios are supported

- Record exact upstream/project and Lean toolchain revisions, model, input
  and candidate digests, coverage and elapsed times. Do not equate a fake
  provider response with a real translation.
- Lean-to-prose: a mathematical reader checks the theorem statement,
  hypotheses, important intermediate results, inference order, proof
  references and visible gaps. Every material claim should have adequate
  evidence, not just an existing citation ID. Readable Chinese is necessary.
- Prose-to-Lean: the original candidate must compile and have no unfinished
  proof obligations or unexpected axioms. Inspect its actual theorem type
  against the intended theorem; check that the proof follows the supplied
  argument rather than importing the final result as a shortcut. Review all
  unresolved source spans and verify that mappings are meaningful.
- Repeat on a small theorem first, then a medium proof and the target proof.
  Preserve failures, distinguish exact original output from repaired output,
  and record whether edits to either pane invalidate old mappings correctly.

The runner records an unreviewed status even when Lean accepts the candidate.
It cannot certify that two mathematical expositions are faithful to one
another. The manual-review fields are intentionally left unset.

## Independent kernel fidelity evidence

After a successful Lean check and axiom audit, the trial verifier separately
asks Lean for the actual elaborated theorem statement and universe parameters,
and collects direct constant occurrences in the statement and proof value
separately. A trivial proof of a weakened theorem is therefore distinguishable
from a proof of the intended type. Reviewers can use `scripts.fidelity.route_observations`
with independently chosen exact names to identify a direct shortcut or a
missing expected lemma in the audited proof terms. The reference collector does
not unfold constants; a helper definition or imported result can hide a
transitive dependency. Missing direct evidence is not proof of absence from
all dependencies. A capped traversal explicitly marks truncation. Neither a
reference match nor a printed type establishes semantic equivalence or
faithfulness to the mathematical prose. Every trial remains unreviewed.

For a separately authored reference theorem already in the trusted Lean
environment, `scripts.fidelity.compare_statement` checks the candidate and
reference types for definitional equality at the same rigid universe levels.
A different arity or non-equal type requires review; equivalent mathematical
statements can have different encodings or universe parameter order. Never
feed the reference proof to the generator as an answer key, and never let
it choose the reference. The comparison is supplementary evidence, not a
semantic equivalence decision procedure.

The pinned Mathlib workflow now includes a controlled fidelity test using the
independently authored Alexander proof. A second proof uses the same theorem
statement but invokes Mathlib's product compactness instance directly; a
third proves only True. The independent checker must distinguish the shortcut
and weakened target from the Alexander route. These controls establish only
that the detector can identify these particular discrepancies, not that the
AI has translated the Chinese proof correctly.

The verification CLI accepts optional reviewer-owned expectations. After
inspecting the original candidate and identifying its actual theorem name,
for the Alexander-route trial one can use (replace the candidate name with
the one in the trial report):

```sh
python scripts/translation_trial.py verify tychonoff-draft.json \
  --project /path/to/mathlib4 --allow-lean-execution \
  --candidate generated_theorem --reference Pi.compactSpace \
  --require-reference compactSpace_generateFrom \
  --require-reference CompactSpace.nonempty_sInter \
  --forbid-reference Pi.compactSpace --forbid-reference isCompact_univ_pi \
  --forbid-reference isCompact_pi_infinite --output tychonoff-check.json
```

These expectations are independent of generation and are never sent to the
provider. The reference must already be available via the candidate's trusted
imports; a missing reference produces a failed comparison, not a silent
change to the candidate. An independently chosen statement reference outside
the generated theorem list is required. Direct-reference checks are specific
to a route and may require reviewing alternative equivalent formulations.

### Local step alignment

Add `--inspect-step-alignment` to the verification command to re-elaborate up
to four audited declarations in their original candidate source context. The
report compares each exact model-quoted Lean span with the most specific
mapped InfoTree tactic observations. It distinguishes a contained observation,
a partial overlap, no mapped tactic, and no observed declaration. A broad
wrapper such as `by` is not counted as independent evidence for every line
inside it. Local goals, hypotheses and actual referenced constants accompany
the observations. A term proof or untraceable command can legitimately have no
mapped tactic; this is not a claim that its proof is invalid. At most 128
minimal observations per traced declaration are retained; omitted and unmapped
observations are disclosed. These are local evidence links for a reviewer, not
semantic validation of the prose, nor proof that every inference was observed.
