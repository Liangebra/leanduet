"""Test native signatures and the existing browser-side kernel-IR validator."""
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import declaration_signatures

project = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
names = ["Eq.trans", "And.intro", "Exists.intro", "LeanDuetNoSuchDeclaration"]
imports = []
if project:
    names.extend(["IsCompact.image", "Subgroup.mul_mem", "map_add"])
    imports = ["Mathlib.Topology.Compactness.Compact",
               "Mathlib.Algebra.Group.Subgroup.Basic",
               "Mathlib.Algebra.Module.LinearMap.Defs"]
result = declaration_signatures(names, imports, project)
entries = {e["name"]: e for e in result["entries"]}
assert entries["LeanDuetNoSuchDeclaration"]["status"] == "missing"
for name in names:
    if name == "LeanDuetNoSuchDeclaration":
        continue
    item = entries[name]
    assert item["status"] == "checked-signature", item
    assert item["resultIsProp"], item
    assert item["signature"]["judgment"]["roundTrip"]["freshContextChecked"], item
    assert [b["index"] for b in item["binders"]] == list(range(len(item["binders"]))), item
assert [b["role"] for b in entries["Eq.trans"]["binders"]].count("proof") == 2
assert [b["role"] for b in entries["And.intro"]["binders"]].count("proof") == 2
assert any(b["role"] == "object" for b in entries["Exists.intro"]["binders"])
if project:
    compact = entries["IsCompact.image"]
    assert any(b["role"] == "instance" for b in compact["binders"]), compact
    assert sum(b["role"] == "proof" for b in compact["binders"]) >= 2, compact
    assert compact["signature"]["universes"], compact
script = """
import fs from 'node:fs';
import {validateJudgment} from './web/semantic-ir.mjs';
const result=JSON.parse(fs.readFileSync(0,'utf8'));
for(const entry of result.entries){
 if(entry.status==='checked-signature')validateJudgment(entry.signature);
}
"""
subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(result, ensure_ascii=False), text=True, encoding="utf-8", cwd=ROOT, check=True)
for bad in [["Eq.trans", "Eq.trans"], ["Eq.trans\\n#check True"], []]:
    try:
        declaration_signatures(bad, imports, project)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid signature request accepted")
print("Native declaration signatures, dependent binder roles and browser kernel IR validated.")
