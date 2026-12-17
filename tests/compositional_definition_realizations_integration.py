"""Definition reading uses native expression constructors, not printed text."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import semantic
import server

SOURCE="""def compositeBase (x : Nat) : Prop := x = x
def compositeAll (P : (n : Nat) → Prop) : Prop :=
  ∀ n : Nat, P n ∧ compositeBase n
def compositeIdentity (A : Type) (x : A) : A := x
"""
names=["compositeBase","compositeAll","compositeIdentity"]
reading=semantic.read_definitions(SOURCE,names)
inventory=semantic.declaration_signatures(["Eq","And","compositeBase"],
    source=SOURCE,trusted_definition_source=True)

JS="""
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {projectNativeDefinitionsFromEnvironment,checkNativeDefinitionRoundTrip} from './web/document-compiler.mjs';
const x=JSON.parse(fs.readFileSync(0,'utf8'));
const asked=[];
const fetch=async names=>{
 assert.ok(names.every(n=>!asked.includes(n)),'signature queried twice');
 asked.push(...names);
 return {...x.inventory,entries:names.map(n=>x.inventory.entries.find(e=>e.name===n))};
};
// Printed strings are deliberately unusable: all three kinds of fields
// must be projected from the checked context/term/type structures.
for(const entry of x.reading.entries){
 entry.judgment.termDisplay='unsupported pretty text';
 entry.judgment.typeDisplay='unsupported pretty text';
 for(const b of entry.bindings)b.type='unsupported pretty text';
}
const p=await projectNativeDefinitionsFromEnvironment(x.reading,fetch);
assert.equal(p.realizationMode,'compositional-native');
assert.deepEqual(new Set(asked),new Set(['Eq','And','compositeBase']));
assert.match(p.source,/∀/);
assert.match(p.source,/compositeBase/);
assert.doesNotMatch(p.source,/unsupported pretty text/);
if(x.checked){
 const checked=checkNativeDefinitionRoundTrip(x.reading,p,x.checked);
 assert.equal(checked.status,'exact-closed-structure');
 console.log(JSON.stringify(checked));
}else console.log(JSON.stringify(p));
"""
def project(checked=None):
    return json.loads(subprocess.check_output(
        ["node","--input-type=module","-e",JS],
        input=json.dumps(dict(reading=reading,inventory=inventory,checked=checked),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

projection=project()
plans=projection["document"]["plans"]
assert [p["name"] for p in plans]==names
checked=semantic.draft_document(plans)
result=project(checked)
assert result["status"]=="exact-closed-structure",result
assert server.check_source_with_axioms(result["result"]["candidateSource"],names)["status"]=="passed",result

# The default proof-reading signature route has not become a general
# source execution route. The explicit trusted definition action is separate.
try:
    semantic.declaration_signatures(["Eq"],source=SOURCE)
except ValueError:
    pass
else:
    raise AssertionError("Proof-specific signature validation was bypassed")
print("Compositional definition parameters, values and return types recovered with exact native reconstruction.")
