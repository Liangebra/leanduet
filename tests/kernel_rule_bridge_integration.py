"""Actual native Lean judgments -> multilingual citations -> checked Lean terms."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from semantic import extract, inspect_ir, interpret

def walk(n):
    yield n
    for child in n["children"]:
        yield from walk(child)

script = """
import fs from 'node:fs';
import {registerPack} from './web/languages.mjs';
import {renderKernelRuleCitation} from './web/kernel-rule-bridge.mjs';
registerPack(JSON.parse(fs.readFileSync('./examples/language-ur.json','utf8')));
const ir=JSON.parse(fs.readFileSync(0,'utf8'));
const out=['en','zh','ur'].map(lang=>renderKernelRuleCitation(ir,lang));
if(out.some(x=>!x))throw Error('Native inference projection unavailable');
console.log(JSON.stringify(out));
"""
# Same surface expression over a universe-polymorphic carrier: do not
# restrict the native bridge to Nat or erase universe arguments.
source = "theorem native_trans (A : Type u) (a b c : A) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n"
path = next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference") == "Eq.trans")
ir = inspect_ir(source, path)
assert ir["universes"], ir
rows = json.loads(subprocess.run(["node", "--input-type=module", "-e", script],
    input=json.dumps(ir, ensure_ascii=False), encoding="utf-8", cwd=root, check=True, capture_output=True).stdout)
assert [row["recovered"]["term"] for row in rows] == ["Eq.trans hab hbc"] * 3, rows
for row in rows:
    assert row["occurrence"]["originalTerm"] == ir["judgment"]["term"], row
    assert row["occurrence"]["premiseSlots"] == row["recovered"]["premiseSlots"], row
terms = [{"term": row["recovered"]["term"], "required": ["hab", "hbc"]} for row in rows]
checked = interpret(source, path, terms)
assert all(r["status"] == "locally-checked" for r in checked["interpretations"]), checked
print("Universe-polymorphic native proof recovered in three languages and locally checked in original Lean context.")
