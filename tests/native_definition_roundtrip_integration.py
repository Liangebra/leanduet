"""Recover actual kernel definitions and independently rebuild exact structure."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import semantic
import server

SOURCE="""def roundtripZero : Nat := 0
def roundtripAtZero (x : Nat) : Prop := x = roundtripZero
def roundtripIdentity (A : Type) (x : A) : A := x
"""
names=["roundtripZero","roundtripAtZero","roundtripIdentity"]
JS="""
import fs from 'node:fs';
import assert from 'node:assert/strict';
import {projectNativeDefinitions,checkNativeDefinitionRoundTrip,nativeDocumentPlan} from './web/document-compiler.mjs';
const x=JSON.parse(fs.readFileSync(0,'utf8'));
const p=projectNativeDefinitions(x.reading);
if(x.checked){
 const checked=checkNativeDefinitionRoundTrip(x.reading,p,x.checked);
 const bad=structuredClone(x.checked);
 bad.sections[0].result.closedValue=['nat','999'];
 assert.throws(()=>checkNativeDefinitionRoundTrip(x.reading,p,bad),/structure changed/);
 console.log(JSON.stringify(checked));
}else console.log(JSON.stringify(p));
"""
def project(reading,checked=None):
    return json.loads(subprocess.check_output(
        ["node","--input-type=module","-e",JS],
        input=json.dumps(dict(reading=reading,checked=checked),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

reading=semantic.read_definitions(SOURCE,names)
projection=project(reading)
plans=projection["document"]["plans"]
assert [p["name"] for p in plans]==names
assert plans[2]["bindings"][1]["type"]=="A"
checked=semantic.draft_document(plans)
result=project(reading,checked)
assert result["status"]=="exact-closed-structure",result
assert server.check_source_with_axioms(result["result"]["candidateSource"],names)["status"]=="passed",result

# A single definition is independently editable; a change must be accepted
# as a new definition, not falsely labeled an exact round trip.
single=semantic.read_definitions(SOURCE,[names[0]])
p=project(single)
plans=p["document"]["plans"]
assert len(plans)==1
assert project(single,semantic.draft_document(plans))["status"]=="exact-closed-structure"
changed=copy.deepcopy(plans)
changed[0]["value"]="1"
assert semantic.draft_document(changed)["sections"][0]["result"]["closedValue"]!=single["entries"][0]["closedValue"]

# The selected definitions must be closed under the needed source-local
# references. A missing dependency cannot be filled with a guessed axiom.
missing=project(semantic.read_definitions(SOURCE,[names[1]]))
try:
    semantic.draft_document(missing["document"]["plans"])
except ValueError:
    pass
else:
    raise AssertionError("Missing definition dependency accepted")

for source,name in [("theorem notADef : True := True.intro","notADef"),
                    ("def implicitDef {A : Type} (x : A) := x","implicitDef")]:
    try:
        semantic.read_definitions(source,[name])
    except ValueError:
        pass
    else:
        raise AssertionError("Unsupported declaration admitted")
print("Native definition reading, exact independent reconstruction, missing dependency and unsupported scope tests.")
