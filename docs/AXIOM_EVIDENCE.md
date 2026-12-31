# Native axiom evidence and reuse boundary

Goldbach-style verification must distinguish a Lean-accepted declaration from one admitted by the research project's foundational policy. The default policy permits precisely `propext`, `Classical.choice`, and `Quot.sound`. Additional axioms are disclosed, not automatically declared false. `sorryAx` always indicates incomplete evidence. A partial or ambiguous audit never satisfies the policy.

Both project extraction and the explicit document check reuse Lean's transitive axiom output and the same policy projection. For the latter, only the requested reports after the unique audit boundary count; duplicate or missing declarations fail closed. The response also records the exact source SHA-256 and requested/audited names. Existing compilation statuses remain separate. The editor labels additional axioms and displays the evidence in diagnostics.

The environment fingerprint is deliberately null: a source digest does not identify imports, compiled dependencies or the Lean toolchain, so this is not yet a portable proof certificate or cross-environment reuse cache. The backend executes trusted local Lean code only; this is not a sandbox or a tamper-resistant attestation. The policy does not establish fidelity to an informal mathematical statement.

## Observed environment configuration

An additional evidence projection observes the actual `lean --version` (through `lake env` for a project), bounded byte digests of the toolchain file, Lake configuration and dependency manifest, and digests of selected environment variables. It compares observations before and after an explicit audit or imported declaration inspection. Changed observations invalidate the corresponding audit or extraction. Missing runtime information or unreadable configuration does not yield a configuration fingerprint.

A stable `configurationFingerprint` detects differences in these observed inputs only. It does not establish the exact compiled transitive dependency closure, native executable identity, all options or arbitrary local changes. `environmentFingerprint` remains null, `dependencyClosureVerified` and `portableCertificate` remain false. Do not use the configuration digest as a proof cache or portable verification certificate. Version output and hashes are local evidence, not a tamper-resistant attestation. The implementation deliberately avoids exposing search path values or arbitrary version diagnostics.

Runtime resolution precedes file observation so toolchain initialization is not confused with a mutation during an audit. Changed-input diagnostics report only configuration field names, never raw path values.
