# Native axiom evidence and reuse boundary

Goldbach-style verification must distinguish a Lean-accepted declaration from one admitted by the research project's foundational policy. The default policy permits precisely `propext`, `Classical.choice`, and `Quot.sound`. Additional axioms are disclosed, not automatically declared false. `sorryAx` always indicates incomplete evidence. A partial or ambiguous audit never satisfies the policy.

Both project extraction and the explicit document check reuse Lean's transitive axiom output and the same policy projection. For the latter, only the requested reports after the unique audit boundary count; duplicate or missing declarations fail closed. The response also records the exact source SHA-256 and requested/audited names. Existing compilation statuses remain separate. The editor labels additional axioms and displays the evidence in diagnostics.

The environment fingerprint is deliberately null: a source digest does not identify imports, compiled dependencies or the Lean toolchain, so this is not yet a portable proof certificate or cross-environment reuse cache. The backend executes trusted local Lean code only; this is not a sandbox or a tamper-resistant attestation. The policy does not establish fidelity to an informal mathematical statement.
