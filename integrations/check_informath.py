"""Opt-in real CLI test. Configure the separate exporter toolchain first."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import informath, inspect_recursive_proof

source = "theorem duet_and (P Q : Prop) (h : P ∧ Q) : Q ∧ P := And.intro (And.right h) (And.left h)\n"
ir = inspect_recursive_proof(source, "root/body/body/body")
report = informath(source)
assert report["declarations"][0]["lean"] == "duet_and"
subprocess.run(["node", "--input-type=module", "-e", r"""
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {compareInformathArgument} from './web/kernel-rule-bridge.mjs';
const {ir,report}=JSON.parse(fs.readFileSync(0,'utf8'));
const result=compareInformathArgument(ir,report);
assert.equal(result.verifiedAlignment,false);
assert.deepEqual(result.lines.map(x=>x.rule),['And.right','And.left','And.intro']);
assert.deepEqual(result.lines.at(-1).premises,[2,3]);
for(const line of result.lines)console.log(line.narrative);
for(const narrative of [report.narrative.replace('andEr','andEl'),report.narrative.replace('2, 3','3, 2')]){
 assert.equal(compareInformathArgument(ir,{...report,narrative}).status,'unresolved');
}
"""], cwd=ROOT, input=json.dumps(dict(ir=ir, report=report)), text=True, check=True)
