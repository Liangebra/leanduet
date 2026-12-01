"""Compile actual round-tripped multilingual rule citations using Lean."""
import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
script = """
import fs from 'node:fs';
import {registerPack} from './web/languages.mjs';
import {renderSharedRuleCitation,parseSharedRuleCitation} from './web/shared-rule-citation.mjs';
registerPack(JSON.parse(fs.readFileSync('./examples/language-ur.json','utf8')));
const facts=new Map([['hab','a = b'],['hbc','b = c']]);
const x={rule:'Eq.trans',premises:['hab','hbc'],goal:'a = c',facts};
const terms=['zh','en','ur'].map(language=>parseSharedRuleCitation(renderSharedRuleCitation({...x,language}).text,x).term);
const both={facts:new Map([['h','P ∧ P']]),premises:['h'],goal:'P',language:'ur'};
for(const rule of ['And.left','And.right'])terms.push(parseSharedRuleCitation(renderSharedRuleCitation({...both,rule}).text,both).term);
console.log(JSON.stringify(terms));
"""
terms = json.loads(subprocess.run(["node", "--input-type=module"], input=script, text=True, encoding="utf-8", cwd=root, check=True, capture_output=True).stdout)
assert terms == ["Eq.trans hab hbc"] * 3 + ["And.left h", "And.right h"], terms
source = "".join(f"theorem multilingual_{i} (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c := {term}\n" for i, term in enumerate(terms[:3]))
source += "".join(f"theorem route_{i} (P : Prop) (h : P ∧ P) : P := {term}\n" for i, term in enumerate(terms[3:]))
with TemporaryDirectory() as tmp:
    path = Path(tmp) / "Shared.lean"
    path.write_text(source, encoding="utf-8")
    subprocess.run(["lean", str(path)], cwd=root, check=True)
print("Shared rule citations round-trip across three languages; generated Lean accepts distinct conjunction routes.")
