"""Check the generated document proofs as lemmas in a single Mathlib argument."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from server import check_source_with_axioms

DOCS = ROOT / "research" / "tychonoff"
documents = [DOCS / name for name in (
    "FiniteIntersection.md", "CompactCoordinateChoice.md", "CoverContradiction.md",
)]
driver = """
import {readFileSync} from 'node:fs';
import {compileMathDocument} from './web/document-compiler.mjs';
const proofs=process.argv.slice(1).map(path=>compileMathDocument(readFileSync(path,'utf8')));
console.log(JSON.stringify(proofs));
"""
drafts = json.loads(subprocess.check_output(
    ["node", "--input-type=module", "-e", driver, *documents],
    cwd=ROOT, text=True, encoding="utf-8",
))
imports = ["import Mathlib.Topology.Compactness.Compact"]
theorems = []
expected_axioms = {
    "alexander_finite_intersection": {"propext", "Classical.choice", "Quot.sound"},
    "alexander_cover_contradiction": set(),
    "alexander_compact_coordinate_choice": {"propext", "Classical.choice", "Quot.sound"},
    "alexander_cylinders_contradiction": {"propext", "Classical.choice", "Quot.sound"},
}
for draft in drafts:
    assert draft["readyToLoad"] and draft["completeSourceCoverage"], draft["screening"]
    module, separator, theorem = draft["candidateSource"].partition("\n\n")
    assert separator and module.startswith("import "), draft["candidateSource"]
    assert theorem.startswith(f'theorem {draft["declarations"][0]["name"]} '), theorem
    imports.extend(module.splitlines())
    theorems.append(theorem)
bridge = (ROOT / "tests" / "fixtures" / "alexander_composition.lean").read_text(encoding="utf-8")
source = "\n".join(dict.fromkeys(imports)) + "\n\n" + "\n".join(theorems) + "\n" + bridge
if "--lean419" in sys.argv[2:]:
    compat = (ROOT / "integrations/paragraphs/Compact419.lean").read_text(encoding="utf-8")
    declaration = compat.split("\n", 1)[1]
    source = source.replace(theorems[0], declaration + "\n" + theorems[0], 1)
    expected_axioms["CompactSpace.nonempty_sInter"] = {"propext", "Classical.choice", "Quot.sound"}
result = check_source_with_axioms(source, list(expected_axioms), Path(sys.argv[1]).resolve())
assert result["status"] == "passed_with_axioms", result
assert {name: set(axioms) for name, axioms in result["axiomsByDeclaration"].items()} == expected_axioms, result
print("Generated finite-intersection, compactness/choice, and cover lemmas compose.")
