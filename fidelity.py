"""Independent kernel evidence for comparing a candidate with a mathematical argument.

A direct constant occurrence is not a semantic proof-route certificate. An
absence claim is valid only for a complete bounded traversal of the inspected
expression, not for the transitive bodies of imported or local definitions.
"""
import json
import re
from pathlib import Path

import semantic

ROOT = Path(__file__).resolve().parent
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*\Z")


def audit_source(source, declarations, project=None):
    """Inspect actual theorem types and direct proof constants after explicit consent."""
    if (not isinstance(declarations, list) or not 1 <= len(declarations) <= 32
            or any(not isinstance(name, str) or not NAME.fullmatch(name) for name in declarations)
            or len(set(declarations)) != len(declarations)):
        raise ValueError("Expected 1–32 unique supported theorem names.")
    if re.search(r"\b(?:sorry|admit|sorryAx)\b", source):
        raise ValueError("Incomplete source is not eligible for fidelity evidence.")
    adapter = (ROOT / "lean" / "FidelityAudit.lean").read_text(encoding="utf-8")
    commands = "\n".join("#duet_fidelity_audit " + name for name in declarations)
    probe = "import Lean\n" + source.rstrip() + "\n\n" + adapter + "\n" + commands + "\n"
    marker = "LEANDUET_FIDELITY_JSON:"
    output = semantic._run_lean(probe, project, marker=marker, timeout_seconds=180)
    rows = {}
    for line in output.splitlines():
        if marker not in line:
            continue
        raw = line.split(marker, 1)[1]
        if len(raw.encode("utf-8")) > 512 * 1024:
            raise ValueError("Fidelity evidence exceeds the inspection budget.")
        row = json.loads(raw)
        name = row.get("declaration")
        if row.get("schema") != 1 or name not in declarations or name in rows:
            raise ValueError("Lean emitted an unexpected or duplicated fidelity evidence record.")
        for key in ("statementEvidence", "proofEvidence"):
            evidence = row.get(key, {})
            if (not isinstance(evidence.get("references"), list)
                    or not isinstance(evidence.get("truncated"), bool)):
                raise ValueError("Lean emitted malformed reference evidence.")
        if not isinstance(row.get("statement"), str) or not row["statement"]:
            raise ValueError("Lean did not report an elaborated theorem statement.")
        rows[name] = row
    if set(rows) != set(declarations):
        raise ValueError("Lean did not emit exactly one fidelity record per theorem.")
    return {"schema": 1, "status": "observed", "declarations": [rows[name] for name in declarations],
            "scope": "direct elaborated-expression constants; no unfolding or semantic equivalence claim"}


def route_observations(audit, required=(), forbidden=()):
    """Test reviewer-selected direct-reference expectations without claiming fidelity."""
    rows = audit["declarations"]
    names = {ref["name"] for row in rows for ref in row["proofEvidence"]["references"]}
    partial = any(row["proofEvidence"]["truncated"] for row in rows)
    required, forbidden = list(required), list(forbidden)
    if any(not isinstance(name, str) or not NAME.fullmatch(name) for name in required + forbidden):
        raise ValueError("Route expectations must be exact Lean declaration names.")
    def observation(name, expected):
        present = name in names
        if present:
            state = "observed" if expected else "unexpected_reference_observed"
        elif partial:
            state = "unknown_due_to_truncation"
        else:
            state = "expected_reference_not_observed" if expected else "not_observed_in_direct_terms"
        return {"name": name, "expected": expected, "state": state}
    return {"observations": [observation(name, True) for name in required] +
                            [observation(name, False) for name in forbidden],
            "partial": partial, "fidelityStatus": "unreviewed",
            "scope": "union of audited named theorem proof terms, not transitive dependencies"}
