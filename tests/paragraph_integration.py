"""Local substitutions across repeated uses and an existential witness."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import semantic

JS = """
import {proofParagraph,stageParagraph,verifyParagraph,reconcileCitations} from './web/proof-paragraph.mjs';
import fs from 'node:fs';
import assert from 'node:assert/strict';
const {ir,after,witness}=JSON.parse(fs.readFileSync(0,'utf8'));
const view=proofParagraph(ir);
const lines=view.rows.map(r=>r.text);
const old=stageParagraph(view,lines);
assert.deepEqual(old.affected,[]);
const edited=lines.slice();
edited[0]=edited[0].replace(witness?'hx':'h',witness?'hy':'k');
const objects=witness?new Map([['proof/arg2','y']]):new Map();
const next=stageParagraph(view,edited,objects);
assert.equal(next.affected.length,witness?1:2);
assert.throws(()=>verifyParagraph(view,next,ir));
assert.throws(()=>stageParagraph(view,['And.left using lost',...lines.slice(1)]));
assert.throws(()=>stageParagraph(view,lines,new Map([['unknown','x']])));
if(!witness)assert.throws(()=>stageParagraph(view,[...lines.slice(0,-1),lines.at(-1).replace('step1','step2')]));
if(after){
 assert.equal(verifyParagraph(view,next,after).routePreserved,false);
 assert.throws(()=>verifyParagraph(view,old,after));
 if(!witness){
  const changed=proofParagraph(after);
  assert.equal(changed.rows[1].text,lines[1]);
  const spelling=['And.right using h','由 h 可得其第一项。',lines[2]];
  const mapped=reconcileCitations({view,lines:spelling},changed);
  assert.deepEqual(mapped.retained,[2]);
  assert.equal(mapped.detached[0].text,spelling[0]);
  assert.equal(mapped.lines[1],spelling[1]);
  assert.deepEqual(stageParagraph(changed,mapped.lines).affected,[]);
 }
}
console.log(JSON.stringify({lines,edited,term:next.term,affected:next.affected}));
"""


def stage(ir, witness, after=None):
    return json.loads(subprocess.check_output(
        ['node', '--input-type=module', '-e', JS], cwd=ROOT,
        input=json.dumps(dict(ir=ir, witness=witness, after=after)), text=True))


for witness, header, term, depth in [
    (False, 'theorem swap (P Q : Prop) (h k : P ∧ Q) : Q ∧ P',
     'And.intro (And.right h) (And.left h)', 4),
    (True, 'theorem pick (P : Nat → Prop) (x y : Nat) (hx : P x) (hy : P y) : ∃ z, P z',
     'Exists.intro x hx', 5),
]:
    path = 'root' + '/body' * depth
    before = semantic.inspect_recursive_proof(header + ' := ' + term, path)
    candidate = stage(before, witness)
    after = semantic.inspect_recursive_proof(header + ' := ' + candidate['term'], path)
    print(stage(before, witness, after))
