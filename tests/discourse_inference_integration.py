"""Check natural clauses against native context and the imported type index."""
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from semantic import extract, inspect_ir, discourse_applications
project = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None

def walk(node):
    yield node
    for c in node["children"]:
        yield from walk(c)

def frame(text):
    js = """
import fs from 'node:fs';
import {parseDiscourseInference} from './web/math-discourse.mjs';
const r=parseDiscourseInference(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify({premises:r.premises.map(p=>p.lean),conclusion:r.conclusion.lean}));
"""
    return json.loads(subprocess.run(["node","--input-type=module","-e",js],
        input=text,text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)

def check(source, rule, text, expected_domains):
    path = next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("reference")==rule)
    original = inspect_ir(source,path,project=project)["judgment"]
    f=frame(text)
    result=discourse_applications(source,path,f["premises"],f["conclusion"],project)
    assert [len(d) for d in result["premiseDomains"]]==expected_domains,result
    candidates=[c for c in result["candidates"] if c["rule"]==rule]
    assert any(c["judgment"]["term"]==original["term"] for c in candidates),result
    assert all(c["judgment"]["type"]==original["type"] and c["judgment"]["roundTrip"]["freshContextChecked"]
               for c in result["candidates"]),result
    if not project:
        # Same-type references remain distinct, no truth-based route merging.
        assert len({json.dumps(c["judgment"]["term"]) for c in candidates})>=2,result
    return result

if project:
    source = """import Mathlib.Topology.Compactness.Compact
theorem discourseUnion {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsCompact s) (ht : IsCompact t) : IsCompact (s ∪ t) :=
  IsCompact.union hs ht
"""
    check(source,"IsCompact.union",r"由 $s$ 为紧集且 $t$ 为紧集，得 $s \cup t$ 为紧集。",[1,1])
    source = """import Mathlib.Topology.Compactness.Compact
theorem discourseInter {X : Type} [TopologicalSpace X] (s t : Set X)
    (hs : IsCompact s) (ht : IsClosed t) : IsCompact (s ∩ t) :=
  IsCompact.inter_right hs ht
"""
    check(source,"IsCompact.inter_right",r"由 $s$ 为紧集且 $t$ 为闭集，得 $s \cap t$ 为紧集。",[1,1])
else:
    source="theorem discourseCore (P : Prop) (h1 h2 : P) : P ∧ P := And.intro h1 h2\n"
    check(source,"And.intro",r"由 $P$ 且 $P$，得 $P \land P$。",[2,2])
    path=next(n["path"] for n in walk(extract(source)["tree"]) if n.get("reference")=="And.intro")
    result=discourse_applications(source,path,["False","P"],"P ∧ P")
    assert result["premiseDomains"][0]==[] and result["candidates"]==[],result
print("Discourse propositions resolve to local evidence and direct indexed declarations.")


# The intermediate result is NOT a local hypothesis. The second sentence
# must reuse the exact checked compound evidence from the first sentence.
from semantic import discourse_passage
if project:
    source = """import Mathlib.Topology.Compactness.Compact
theorem discourseChain {X : Type} [TopologicalSpace X] (s t u : Set X)
    (hs : IsCompact s) (ht : IsCompact t) (hu : IsClosed u) :
    IsCompact ((s ∪ t) ∩ u) :=
  IsCompact.inter_right (IsCompact.union hs ht) hu
"""
    text = r"由 $s$ 为紧集且 $t$ 为紧集，得 $s \cup t$ 为紧集。由上述结论且 $u$ 为闭集，得 $(s \cup t) \cap u$ 为紧集。"
    outer_rule, inner_rule = "IsCompact.inter_right", "IsCompact.union"
else:
    source = "theorem discourseChain (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : (P ∧ Q) ∧ R := And.intro (And.intro hp hq) hr\n"
    text = r"由 $P$ 且 $Q$，得 $P \land Q$。由上述结论且 $R$，得 $(P \land Q)\land R$。"
    outer_rule = inner_rule = "And.intro"
path = next(n["path"] for n in walk(extract(source,project)["tree"]) if n.get("reference")==outer_rule)
original = inspect_ir(source,path,project=project)["judgment"]
js = """
import fs from 'node:fs';
import {parseDiscoursePassage} from './web/math-discourse.mjs';
const p=parseDiscoursePassage(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(p.steps.map(s=>({conclusion:s.conclusion.lean,
 premises:s.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean})}))));
"""
steps=json.loads(subprocess.run(["node","--input-type=module","-e",js],
    input=text,text=True,encoding="utf-8",cwd=ROOT,stdout=subprocess.PIPE,check=True).stdout)
output=discourse_passage(source,path,steps,project)
assert output["complete"] and len(output["steps"])==2,output
first=output["steps"][0]["candidates"]
last=output["steps"][1]["candidates"]
assert any(c["rule"]==inner_rule for c in first),output
assert any(c["rule"]==outer_rule and c["judgment"]["term"]==original["term"] for c in last),output
assert all(any(a.get("discourseStep")==0 and any(a["term"]==p["judgment"]["term"] for p in first)
               for a in c["arguments"]) for c in last),output
steps[0]["premises"][0]={"kind":"formula","text":"False"}
failed=discourse_passage(source,path,steps,project)
assert not failed["complete"] and len(failed["steps"])==1 and not failed["steps"][0]["candidates"],failed
print("Consecutive discourse composes previously checked proof evidence and stops on unresolved assertions.")
