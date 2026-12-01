"""Elaborate selected declarations from the unmodified pinned RH project."""
import hashlib
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import extract_project_declaration, trace_project_declaration

project = Path(sys.argv[1]).resolve()
cases = [
    ("src/Main.lean", "riemannHypothesis", "Main"),
    ("src/New/Reduction/OneSidedBound.lean", "New.grh", "New.Reduction.OneSidedBound"),
]


def walk(node):
    yield node
    for child in node.get("children", []):
        yield from walk(child)


for path, declaration, module in cases:
    source = (project / path).read_bytes()
    result = extract_project_declaration(project, path, declaration, hashlib.sha256(source).hexdigest())
    assert result["declaration"] == declaration, result.get("declaration")
    assert result["source"]["module"] == module, result["source"]
    assert isinstance(result.get("tree", {}).get("kind"), str), result.keys()
    assert isinstance(result.get("axioms"), list), result.keys()
    expected_status = (
        "contains_sorryAx" if "sorryAx" in result["axioms"]
        else "lean_checked_with_axioms" if result["axioms"]
        else "lean_checked_no_axioms"
    )
    assert result["proofStatus"] == expected_status, result["axioms"]
    nodes = list(walk(result["tree"]))
    if declaration == "riemannHypothesis":
        names = {node.get("reference") for node in nodes}
        terms = "\n".join(node.get("term", "") for node in nodes)
        assert "New.grh" in names or "New.grh" in terms, (names, terms[:2000])
    print(
        f"{declaration}: module={module}; tree_nodes={len(nodes)}; "
        f"proof_status={result['proofStatus']}; axioms={result['axioms']}; "
        f"source_mapping={result['proofSourceMapping']}",
        flush=True,
    )
    if declaration == "New.grh":
        traced = trace_project_declaration(
            project, path, declaration, hashlib.sha256(source).hexdigest()
        )
        assert traced["traceStatus"] == "source_reelaborated", traced
        assert traced["source"]["sha256"] == hashlib.sha256(source).hexdigest(), traced["source"]
        assert traced["tacticObservationCount"] > 0, traced
        ranges = [item.get("sourceRange") for item in traced["tactics"]]
        ranges = [item for item in ranges if item is not None]
        assert ranges, traced["tactics"]
        for source_range in ranges:
            assert 0 <= source_range["startByte"] < source_range["endByte"] <= len(source)
            assert source[source_range["startByte"] : source_range["endByte"]].decode("utf-8", errors="strict").strip()
        print(
            f"{declaration}: source_tactic_observations={traced['tacticObservationCount']}; "
            f"mapped_ranges={len(ranges)}; proof_status={traced['proofStatus']}; axioms={traced['axioms']}",
            flush=True,
        )
