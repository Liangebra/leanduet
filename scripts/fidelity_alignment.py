"""Check proposed prose-to-Lean spans against actual local InfoTree observations.

This is source alignment evidence, not a proof of semantic correspondence.
A missing tactic observation is inconclusive (term proofs, macros, unsupported
source structure, and truncation are possible). Trusted Lean execution only.
"""
import json
from pathlib import Path
import re
import subprocess

import semantic

MAX_DECLARATIONS = 4
MAX_OBSERVATIONS = 128
MAX_TRACE_BYTES = 2 * 1024 * 1024


def trace_candidate_declaration(source, name, project=None):
    """Wrap one candidate theorem in its original command context; preserve bytes."""
    records = [offset for offset, declaration in semantic._project_declaration_records(source)
               if declaration == name]
    if len(records) != 1:
        raise ValueError("Expected a uniquely identified source declaration.")
    if re.search(r"\b(?:sorry|admit|sorryAx)\b", source):
        raise ValueError("Incomplete candidate is not eligible for trace inspection.")
    start = records[0]
    header = semantic._project_header_end(source)
    doc = semantic._preceding_doc_comment_range(source, start)
    wrap_at = doc[0] if doc else start
    if wrap_at < header:
        raise ValueError("Declaration overlaps the import header.")
    newer = semantic._project_supports_meta_definitions(project) if project else False
    adapter = "\nimport Lean\n" + semantic._trace_adapter(meta_helpers=newer) + "\n"
    wrapper = "#duet_trace "
    transformed = source[:header] + adapter + source[header:wrap_at] + wrapper + source[wrap_at:]
    marker = "LEANDUET_TRACE_JSON:"
    output = semantic._run_lean(transformed, project, marker=marker, timeout_seconds=180)
    rows = [line.split(marker, 1)[1] for line in output.splitlines() if marker in line]
    if len(rows) != 1 or len(rows[0].encode("utf-8")) > MAX_TRACE_BYTES:
        raise ValueError("Trace missing, ambiguous, or exceeds budget.")
    result = json.loads(rows[0])
    if result.get("schema") != 1 or not isinstance(result.get("tactics"), list):
        raise ValueError("Unsupported trace schema.")
    result = semantic._remap_project_trace_ranges(
        result, source, len(source[:header].encode("utf-8")), len(adapter.encode("utf-8")),
        len(source[:wrap_at].encode("utf-8")), len(wrapper.encode("utf-8")))
    declaration_range = result.get("declarationRange")
    declaration_byte = len(source[:start].encode("utf-8"))
    if (not declaration_range or not declaration_range["startByte"] <= declaration_byte < declaration_range["endByte"]):
        raise ValueError("Lean did not return the selected declaration range.")
    result["tactics"] = semantic._coalesce_trace_observations(result["tactics"])
    return result


def _span(value, data):
    if not isinstance(value, dict):
        return None
    start, end = value.get("startByte"), value.get("endByte")
    if type(start) is not int or type(end) is not int or not 0 <= start < end <= len(data):
        return None
    try:
        text = data[start:end].decode("utf-8")
    except UnicodeDecodeError:
        return None
    stripped = text.strip()
    if not stripped:
        return None
    left = len(text[:len(text) - len(text.lstrip())].encode("utf-8"))
    return (start + left, start + left + len(stripped.encode("utf-8")))


def _contains(a, b):
    return a[0] <= b[0] and b[1] <= a[1]


def _overlap(a, b):
    return a[0] < b[1] and b[0] < a[1]


def align_steps(source, steps, traces):
    """Relate exact UTF-8 step spans to the most specific observed tactic ranges."""
    data = source.encode("utf-8")
    catalog, declarations = [], []
    for name, trace in traces.items():
        if trace.get("status") == "unavailable":
            declarations.append({"name": name, "status": "unavailable"})
            continue
        dr = _span(trace.get("declarationRange"), data)
        if dr is None:
            declarations.append({"name": name, "status": "unavailable"})
            continue
        observations = []
        for item in trace.get("tactics", []):
            span = _span(item.get("sourceRange"), data)
            if span is None or not _contains(dr, span):
                continue
            observations.append((span, item))
        # Strictly enclosing wrappers are not independent evidence of a local
        # step. Keep distinct observations of the same exact source range.
        minimal = [(span, item) for span, item in observations if not any(
            other != span and _contains(span, other) for other, _ in observations)]
        limited = minimal[:MAX_OBSERVATIONS]
        partial = len(minimal) > len(limited) or len(observations) != len(trace.get("tactics", []))
        declarations.append({"name": name, "status": "observed", "range": list(dr),
                             "partial": partial, "minimalObservations": len(minimal)})
        for index, (span, item) in enumerate(limited):
            catalog.append({
                "id": f"{name}:{index}", "declaration": name, "range": list(span),
                "syntax": data[span[0]:span[1]].decode("utf-8"),
                "contextAvailable": bool(item.get("contextAvailable")),
                "goalsBefore": item.get("goalsBefore", []), "goalsAfter": item.get("goalsAfter", []),
                "referencedDeclarations": item.get("referencedDeclarations", []),
                "referencedLocals": item.get("referencedLocals", []),
                "assignedProofTermCount": item.get("assignedProofTermCount", 0),
                "assignedProofTermsClosed": bool(item.get("assignedProofTermsClosed")),
            })
    mapped = []
    for step in steps:
        span = _span(step.get("leanRange"), data)
        raw_range = step.get("leanRange", {})
        # The model's exact quote must still identify the same original bytes.
        if span is None or data[raw_range["startByte"]:raw_range["endByte"]].decode("utf-8") != step.get("leanExcerpt"):
            raise ValueError("Step excerpt does not match the exact candidate revision.")
        contained = [item["id"] for item in catalog if _contains(span, item["range"])]
        overlap = [item["id"] for item in catalog if _overlap(span, item["range"]) and item["id"] not in contained]
        inside = [d["name"] for d in declarations if d.get("range") and _overlap(span, d["range"])]
        status = ("contains_tactic_observation" if contained else
                  "partial_overlap_only" if overlap else
                  "no_mapped_tactic_observation" if inside else "no_observed_declaration")
        mapped.append({"stepId": step["id"], "sourceNodeIds": step["sourceNodeIds"],
                       "leanRange": list(span), "status": status, "declarations": inside,
                       "containedObservationIds": contained, "overlapObservationIds": overlap})
    return {"schema": 1, "status": "observed", "fidelityStatus": "unreviewed",
            "declarations": declarations, "observations": catalog, "steps": mapped,
            "scope": "minimal mapped tactic observations, not term-proof completeness or semantic equivalence"}


def inspect_alignment(source, steps, declarations, project=None):
    traces = {}
    for index, name in enumerate(declarations):
        if index >= MAX_DECLARATIONS:
            traces[name] = {"status": "unavailable", "reason": "declaration_budget"}
            continue
        try:
            traces[name] = trace_candidate_declaration(source, name, project)
        except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
            traces[name] = {"status": "unavailable", "reason": type(exc).__name__}
    return align_steps(source, steps, traces)
