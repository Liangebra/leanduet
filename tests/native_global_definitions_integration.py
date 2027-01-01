"""Global definitions share the same ordered native document environment."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import lean_lsp
import semantic
import server

SOURCE=r"""依赖 Lean。
**定义** nativeZero
定义类型：$Nat$。
定义值：$0$。

**定义** nativeAtZero
给定 x：$Nat$。
定义类型：$Prop$。
定义值：$x = nativeZero$。

**定理** nativeZeroTwice
假设 h：$0 = 0$。
证明目标：$nativeAtZero 0 \land nativeAtZero 0$。

**证明**
由 $nativeAtZero(0)$ 且 $nativeAtZero(0)$，得 $nativeAtZero(0) \land nativeAtZero(0)$。
"""
JS="""
import fs from 'node:fs';
import {nativeDocumentPlan,nativeDocumentResult} from './web/document-compiler.mjs';
const x=JSON.parse(fs.readFileSync(0,'utf8'));
const document=nativeDocumentPlan(x.source);
console.log(JSON.stringify(x.checked?nativeDocumentResult(x.source,document,x.checked):document));
"""
def browser(source,checked=None):
    return json.loads(subprocess.check_output(
        ["node","--input-type=module","-e",JS],
        input=json.dumps(dict(source=source,checked=checked),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

document=browser(SOURCE)
assert document and len(document["plans"])==3,document
plans=document["plans"]
assert [p.get("kind","theorem") for p in plans]==["definition","definition","theorem"]
assert plans[1]["bindings"][0]["name"]=="x"
# Presentation formulas use explicit application; the native plan must
# preserve the same predicate in both premises and the dependent goal.
assert plans[2]["request"]["steps"][0]["conclusion"]==plans[2]["goal"],plans[2]
assert len(plans[2]["request"]["steps"][0]["premises"])==2
checked=semantic.draft_document(plans)
assert checked["complete"],checked
rows=checked["sections"]
assert rows[0]["result"]["format"]=="leanduet.draft-definition"
assert rows[1]["result"]["publication"]["dependencies"]==["nativeZero"],rows[1]
assert "nativeAtZero" in rows[2]["result"]["publication"]["dependencies"],rows[2]
result=browser(SOURCE,checked)
assert result["readyToLoad"] and result["candidateSource"].startswith("import Lean\n"),result
assert "noncomputable def nativeAtZero" in result["candidateSource"],result
assert server.check_source_with_axioms(result["candidateSource"],[p["name"] for p in plans])["status"]=="passed",result
for step in result["steps"]:
    span=step["leanRange"]
    assert result["candidateSource"].encode()[span["startByte"]:span["endByte"]].decode()==step["leanExcerpt"]

# Edit a definition referenced only through another definition. The authored
# proof and theorem statement are untouched. Native defeq must change the
# candidate domain, not a manually encoded definition rewrite rule.
edited_source=SOURCE.replace("定义值：$0$。","定义值：$1$。",1)
edited=browser(edited_source)["plans"]
assert edited[1:]==plans[1:]
blocked=semantic.draft_document(edited)
assert not blocked["complete"],blocked
assert [r["status"] for r in blocked["sections"]]==["kernel-admitted","kernel-admitted","blocked"],blocked
assert blocked["sections"][2]["result"]["obligations"],blocked
assert not browser(edited_source,blocked)["readyToLoad"]

# Genuine dependent data types use the same context closure. No new binder
# or mathematical assumption is fabricated.
dependent=[
    dict(kind="definition",name="nativeIdentity",imports=[],bindings=[
        dict(name="A",kind="given",type="Type"),dict(name="x",kind="given",type="A")],
        type="A",value="x"),
    dict(kind="definition",name="nativeIdentityNat",imports=[],bindings=[],
        type="Nat",value="nativeIdentity Nat 7")]
dep=semantic.draft_document(dependent)
assert dep["complete"] and dep["sections"][1]["result"]["publication"]["dependencies"]==["nativeIdentity"],dep

# Invalid and recursive definitions fail closed, never become recovery axioms.
for value in ("True", "nativeZero", "?missing"):
    invalid=copy.deepcopy(plans)
    invalid[0]["value"]=value
    try:
        semantic.draft_document(invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid definition admitted: "+value)
try:
    semantic.draft_discourse(plans[2])
except ValueError:
    pass
else:
    raise AssertionError("A global document definition leaked outside its request")

# Real warm command snapshots agree with a separate cold invocation after
# a value edit and undo. No old definition may survive the modified prefix.
metadata=[]
def runner(text,names):
    result,info=lean_lsp.native_draft(text,None,"global-definition-test",section_names=names)
    metadata.append(info)
    return result
try:
    for plan,expected in ((plans,checked),(edited,blocked),(plans,checked)):
        assert semantic.draft_document(plan,runner=runner)==expected
    assert [m["documentVersion"] for m in metadata]==[1,2,3],metadata
    assert [m["unchangedSectionPrefix"] for m in metadata]==[0,0,0],metadata
finally:
    lean_lsp.close_native_draft()
print("Native global definition changes propagate through transitive references and match cold elaboration.")
