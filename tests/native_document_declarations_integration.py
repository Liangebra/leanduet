"""Native document admission uses real Lean declarations, never fake assumptions."""
import copy
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import semantic
import server

SOURCE = r"""**定理** nativeDocDup
给定 P：$Prop$。
假设 hp：$P$。
证明目标：$P \land P$。

**证明**
应用 And.intro | | hp hp

**定理** nativeDocUse
给定 P：$Prop$。
假设 hp：$P$。
证明目标：$P \land P$。

**证明**
应用 nativeDocDup | P | hp

**定理** nativeDocUseAgain
给定 P：$Prop$。
假设 hp：$P$。
证明目标：$P \land P$。

**证明**
应用 nativeDocUse | P | hp
"""
JS = """
import fs from 'node:fs';
import {nativeDocumentPlan,nativeDocumentResult} from './web/document-compiler.mjs';
const x=JSON.parse(fs.readFileSync(0,'utf8'));
const document=nativeDocumentPlan(x.source);
console.log(JSON.stringify(x.checked?nativeDocumentResult(x.source,document,x.checked):document));
"""
def browser(source, checked=None):
    return json.loads(subprocess.check_output(
        ["node","--input-type=module","-e",JS],
        input=json.dumps(dict(source=source,checked=checked),ensure_ascii=False),
        cwd=ROOT,text=True,encoding="utf-8"))

document=browser(SOURCE)
plans=document["plans"]
assert [p["name"] for p in plans]==["nativeDocDup","nativeDocUse","nativeDocUseAgain"],document
checked=semantic.draft_document(plans)
assert checked["complete"],checked
rows=checked["sections"]
assert [r["status"] for r in rows]==["kernel-admitted"]*3,rows
assert [r["result"]["publication"]["dependencies"] for r in rows]==[[],["nativeDocDup"],["nativeDocUse"]],rows
assert [r["result"]["publication"]["visiblePrefix"] for r in rows]==[[],["nativeDocDup"],["nativeDocDup","nativeDocUse"]],rows
result=browser(SOURCE,checked)
assert result["readyToLoad"],result
assert len(result["declarations"])==3
assert server.check_source_with_axioms(result["candidateSource"],[p["name"] for p in plans])["status"]=="passed",result
for step in result["steps"]:
    span=step["leanRange"]
    assert result["candidateSource"].encode()[span["startByte"]:span["endByte"]].decode()==step["leanExcerpt"]

# An unresolved predecessor cannot be used as an axiom in a later theorem.
blocked_source=SOURCE.replace("应用 And.intro | | hp hp","应用 And.intro | | hp ?",1)
blocked_plan=browser(blocked_source)
blocked=semantic.draft_document(blocked_plan["plans"])
assert not blocked["complete"],blocked
assert [r["status"] for r in blocked["sections"]]==["blocked","not-elaborated","not-elaborated"],blocked
assert blocked["sections"][0]["result"]["publication"] is None
assert blocked["sections"][0]["result"]["obligations"]
assert all(r["result"] is None for r in blocked["sections"][1:])
blocked_result=browser(blocked_source,blocked)
assert not blocked_result["readyToLoad"] and blocked_result["candidateSource"]==""
assert len(blocked_result["unresolved"])==3

# An authored statement edit invalidates the downstream application, even
# though the referenced declaration name and the entire later text stay fixed.
changed=copy.deepcopy(plans)
changed[0]["goal"]="P ∨ P"
changed[0]["request"]=dict(rule="Or.inl",objects=[],proofs=["hp"])
try:
    semantic.draft_document(changed)
except ValueError:
    pass
else:
    raise AssertionError("Stale downstream proof accepted after theorem type edit")

# No forward reference, duplicate name, or leakage across isolated requests.
for invalid in ([plans[1],plans[0]], [plans[0],plans[0]]):
    try:
        semantic.draft_document(invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("Invalid declaration order or duplicate accepted")
try:
    semantic.draft_discourse(plans[1])
except ValueError:
    pass
else:
    raise AssertionError("Document theorem leaked into an independent request")

# A fresh elaboration of the original document recovers the exact result.
assert semantic.draft_document(plans)==checked
print("Ordered native document admission, exact direct references, blocked prefix and fresh replay verified.")

# Compare a sequence of real native document edits against the independent
# cold checker. A shared worker is not itself evidence of snapshot reuse.
import lean_lsp

metadata=[]
def warm_runner(text, names):
    result, info = lean_lsp.native_draft(text, None, "document-snapshot-test", section_names=names)
    metadata.append(info)
    return result

suffix=copy.deepcopy(plans)
suffix[2]["request"]["rule"]="nativeDocDup"
middle_open=copy.deepcopy(suffix)
middle_open[1]["request"]["proofs"]=["?"]
renamed=copy.deepcopy(plans)
renamed[0]["bindings"][1]["name"]="hx"
renamed[0]["request"]["proofs"]=["hx","hx"]
try:
    for plan in (plans,suffix,middle_open,plans,renamed):
        warm=semantic.draft_document(plan,runner=warm_runner)
        cold=semantic.draft_document(plan)
        assert warm==cold,(warm,cold)
    assert all(m["provider"]=="Lean LSP" for m in metadata),metadata
    assert [m["documentVersion"] for m in metadata]==[1,2,3,4,5],metadata
    assert [m["unchangedSectionPrefix"] for m in metadata]==[0,2,1,1,0],metadata
    assert metadata[0]["reusedSectionDiagnostics"]==0,metadata
    assert metadata[1]["reusedSectionDiagnostics"]>=1,metadata
    assert metadata[4]["reusedSectionDiagnostics"]==0,metadata
    assert all(0<=m["reusedSectionDiagnostics"]<=m["unchangedSectionPrefix"] for m in metadata),metadata
    assert not metadata[0]["processReused"] and all(m["processReused"] for m in metadata[1:]),metadata
finally:
    lean_lsp.close_native_draft()
print("Real versioned Lean document worker matches cold checking across suffix edits, open prefix, undo and binder changes.")
