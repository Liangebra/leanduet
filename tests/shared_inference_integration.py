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


# Start from actual Lean-extracted proof evidence instead of a synthetic
# occurrence. Check that the reading uses the same citation relation.
import sys
sys.path.insert(0, str(root))
from semantic import extract

tree = extract("theorem observed (a b c : Nat) (hab : a = b) (hbc : b = c) : a = c := Eq.trans hab hbc\n")["tree"]
reading_script = """
import fs from 'node:fs';
import {registerPack} from './web/languages.mjs';
import {narrate} from './web/typed-narrative.mjs';
import {parseSharedRuleCitation} from './web/shared-rule-citation.mjs';
registerPack(JSON.parse(fs.readFileSync('./examples/language-ur.json','utf8')));
const tree=JSON.parse(fs.readFileSync(0,'utf8'));
const facts=new Map([['hab','a = b'],['hbc','b = c']]);
const output=['zh','en','ur'].map(lang=>{
 const row=narrate(tree,lang).find(r=>r.reference==='Eq.trans');
 if(!row?.reversibleCitation)throw Error('No reversible citation from actual extracted proof: '+JSON.stringify(row));
 return parseSharedRuleCitation(row.reversibleCitation.text,{goal:row.expr,facts}).term;
});
console.log(JSON.stringify(output));
"""
reading = json.loads(subprocess.run(["node", "--input-type=module", "-e", reading_script], input=json.dumps(tree, ensure_ascii=False), text=True, encoding="utf-8", cwd=root, check=True, capture_output=True).stdout)
assert reading == ["Eq.trans hab hbc"] * 3, reading
print("Actual Lean extraction yields reversible citations in Chinese, English and Urdu.")
