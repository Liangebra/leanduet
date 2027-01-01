"""Real browser regression checks. Run after installing playwright + Chromium."""
import os
import subprocess
import sys
import time
import urllib.request
from pathlib import Path
from playwright.sync_api import sync_playwright, expect

ROOT=Path(__file__).resolve().parents[1]
port=18765
url=f"http://127.0.0.1:{port}"


def select_typed_edit(page, *, exact_type=None, includes=(), summary=None, term=None):
    page.locator("#typedTree").evaluate("""(root, query) => {
      const rows=[...root.querySelectorAll('.typedNode')].map(node=>({
        node,
        type:node.querySelector(':scope > .typedType code')?.textContent.trim()||'',
        summary:node.querySelector(':scope > summary')?.textContent.trim()||'',
        term:node.querySelector(':scope > details pre')?.textContent.trim()||'',
        depth:(node.parentElement?.closest('.typedNode') ? 1 : 0) +
          (node.parentElement?.closest('.typedNode')?.parentElement?.closest('.typedNode') ? 1 : 0),
        edit:node.querySelector(':scope > .typedEdit')
      }));
      const candidates=rows.filter(row=>(query.exactType===null||row.type===query.exactType)
        &&query.includes.every(part=>row.type.includes(part))
        &&(query.summary===null||row.summary===query.summary)
        &&(query.term===null||row.term===query.term)&&row.edit);
      if(!candidates.length) throw new Error('No editable typed node matched; available: '+
        JSON.stringify(rows.map(({type,summary,term,depth,edit})=>({type,summary,term,depth,editable:!!edit}))));
      candidates.sort((a,b)=>a.depth-b.depth||a.type.length-b.type.length);
      const target=candidates[0].node;
      for(let current=target;current&&current!==root;current=current.parentElement)
        if(current.tagName==='DETAILS') current.open=true;
      target.querySelector(':scope > .typedEdit').click();
    }""", {"exactType":exact_type,"includes":list(includes),"summary":summary,"term":term})

with subprocess.Popen([sys.executable,"server.py","--port",str(port)],cwd=ROOT,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL) as server:
    try:
        for _ in range(100):
            try:
                urllib.request.urlopen(url,timeout=.5).close()
                break
            except OSError:
                time.sleep(.1)
        else:
            raise RuntimeError("Local server did not start")
        with sync_playwright() as p:
            browser=p.chromium.launch()
            page=browser.new_page(viewport={"width":1440,"height":900})
            errors=[]
            page.on("pageerror",lambda error:errors.append(str(error)))
            tour=browser.new_page(viewport={"width":1440,"height":900})
            tour.on("pageerror",lambda error:errors.append(str(error)))
            tour.on("dialog",lambda dialog:dialog.accept())
            tour.goto(url)
            if not tour.locator("#guidedPreview").is_visible():
                tour.locator("#toggleExplorer").click()
            tour.locator("#guidedPreview").click()
            field=tour.locator("#mathDocument")
            source=field.input_value().replace("P","A").replace("Q","B").replace("R","C")
            field.fill(source)
            tour.locator("#compileMathDocument").click()
            tour.locator("#applyMathFormalization").click()
            assert "cases duet_h1 with" in tour.locator("#lean").input_value()
            tour.locator("#check").click()
            expect(tour.locator("#verifyState")).to_have_text("Lean passed",timeout=90000)
            expect(tour.locator("#output")).to_contain_text("Transitive axioms: none")
            expect(field).to_have_value(source)
            tour.close()
            page.goto(url)
            formula_page=browser.new_page(viewport={"width":1440,"height":900})
            formula_page.on("pageerror",lambda error:errors.append(str(error)))
            formula_page.goto(url)
            formula_goal="(Nat.succ x = x) ∧ (P ∨ Q) ∧ (Nat.succ x = x)"
            formula_source=f"theorem browser_formula (P Q : Prop) (x : Nat) (h : {formula_goal}) : {formula_goal} := by\n  exact h\n"
            formula_page.locator("#lean").fill(formula_source)
            formula_page.once("dialog",lambda d:d.accept())
            formula_page.locator("#adopt").click()
            expect(formula_page.locator("#leanDirty")).to_have_text("Synced")
            formula_page.locator('[data-view="typed"]').click()
            formula_page.locator("#extractTerm").click()
            expect(formula_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(formula_page,includes=("∧","∨"),term="h")
            formula_page.locator("#irInspector > summary").click()
            signature_batches=[]
            formula_page.on("request",lambda req:signature_batches.append(req.post_data_json["names"])
                            if req.url.endswith("/api/declaration-signatures") else None)
            formula_page.locator("#recoverFormula").click()
            expect(formula_page.locator("#formulaRecovery")).to_contain_text("exact-structure",timeout=120000)
            expect(formula_page.locator("#formulaRecovery")).to_contain_text("Nat.succ(x)")
            expect(formula_page.locator("#lean")).to_have_value(formula_source)
            assert signature_batches==[["And"],["Eq","Or"],["Nat.succ"]],signature_batches
            formula_page.close()
            structured_goal_bridge=page.evaluate("""async () => {
                const {compileNaturalDraft}=await import('/natural-draft.mjs');
                const {sameScopedFormula}=await import('/math-formula.mjs');
                const andGoal='P ∧ Q';
                const andContext=new Map([['P','Prop'],['Q','Prop'],['hp','P'],['hq','Q']]);
                const andDraft=compileNaturalDraft([
                    'split conjunction','  first goal','    $P$ | hp','  second goal','    $Q$ | hq'
                ].join('\\n'),['P','Q','hp','hq'],andContext,{goal:andGoal});
                const andSource=[
                    'theorem browser_bridge_and (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by',
                    '  exact ⟨hp, hq⟩'
                ].join('\\n');
                const natGoal='∀ n : Nat, n = n';
                const natDraft=compileNaturalDraft([
                    'induction n','  zero case','    $0 = 0$ | rfl',
                    '  successor case','    $n_step + 1 = n_step + 1$ | rfl'
                ].join('\\n'),[],new Map(),{goal:natGoal});
                const natSource=[
                    'theorem browser_bridge_nat : ∀ n : Nat, n = n := by',
                    '  intro n','  rfl'
                ].join('\\n');
                async function sendToLean(source,goal,draft,names){
                    const step=draft.steps.at(-1);
                    const request=(endpoint,body)=>fetch(endpoint,{method:'POST',
                        headers:{'Content-Type':'application/json'},body:JSON.stringify(body)});
                    const structureResponse=await request('/api/structure',{source});
                    const structure=await structureResponse.json();
                    if(!structureResponse.ok)return {draftComplete:draft.complete,structureStatus:structureResponse.status,error:structure.error};
                    const nodes=[],pending=[structure.tree];
                    while(pending.length){const node=pending.pop();if(!node)continue;nodes.push(node);pending.push(...(node.children||[]));}
                    const inScope=node=>names.every(name=>(node.scope||[]).some(entry=>entry.name===name));
                    const typeMatches=node=>typeof node.type==='string'&&sameScopedFormula(node.type,goal,{syntax:'lean'});
                    let candidates=nodes.filter(node=>node.editable&&node.kind!=='hypothesis'&&node.kind!=='witness'&&typeMatches(node)&&inScope(node));
                    if(!candidates.length){
                        const closure=step.goalOperation?.closure?.name;
                        candidates=nodes.filter(node=>node.editable&&node.kind!=='hypothesis'&&node.kind!=='witness'&&node.reference===closure&&inScope(node));
                    }
                    if(!candidates.length)return {draftComplete:draft.complete,structureStatus:200,error:'No scoped Lean occurrence matched the draft goal.',available:nodes.filter(node=>node.editable).map(node=>({kind:node.kind,type:node.type,reference:node.reference,scope:(node.scope||[]).map(entry=>entry.name)}))};
                    candidates.sort((a,b)=>b.path.length-a.path.length);
                    const chainResponse=await request('/api/chain',{source,path:candidates[0].path,steps:[step]});
                    const result=await chainResponse.json();
                    return {draftComplete:draft.complete,frontendVerification:draft.leanVerification,
                        structureStatus:structureResponse.status,chainStatus:chainResponse.status,
                        operationKind:step.kind,planKind:step.goalOperation?.kind,
                        backendStatus:result.status,term:result.term,error:result.error};
                }
                return [
                    await sendToLean(andSource,andGoal,andDraft,['P','Q','hp','hq']),
                    await sendToLean(natSource,natGoal,natDraft,[])
                ];
            }""")
            assert len(structured_goal_bridge)==2,structured_goal_bridge
            bridge_and,bridge_nat=structured_goal_bridge
            for bridge in structured_goal_bridge:
                assert bridge["draftComplete"],bridge
                assert bridge["structureStatus"]==200,bridge
                assert bridge.get("chainStatus")==200,bridge
                assert bridge["backendStatus"]=="inferred",bridge
            assert bridge_and["operationKind"]=="and-intro",bridge_and
            assert "exact hp" in bridge_and["term"] and "exact hq" in bridge_and["term"],bridge_and
            assert bridge_nat["operationKind"]=="nat-induction",bridge_nat
            assert "change (n_step = n_step) at ih" in bridge_nat["term"],bridge_nat
            
            submodule_candidate_projection=page.evaluate("""async () => {
                const {compileNaturalDraft}=await import('/natural-draft.mjs');
                const context=new Map([
                    ['S','Submodule R M'],['h1','x ∈ S'],['h2','x ∈ S'],['hy','y ∈ S']
                ]);
                const result=compileNaturalDraft(
                    'Therefore $x + y ∈ S$, by submodule addition closure, using S, h2 and hy',
                    ['R','M','S','x','y','h1','h2','hy'],context,{goal:'x + y ∈ S'});
                const node=result.graph.nodes.find(item=>item.kind==='conclude');
                return {complete:result.complete,verification:result.leanVerification,
                    application:result.steps.at(-1)?.application,proofStatus:result.rows.at(-1)?.proofStatus,
                    dependencies:node?.dependencies||[]};
            }""")
            assert submodule_candidate_projection["complete"]
            assert submodule_candidate_projection["verification"]=="not-run"
            assert submodule_candidate_projection["application"]=="Submodule.add_mem S h2 hy"
            assert submodule_candidate_projection["proofStatus"]=="candidate"
            assert "context:6" in submodule_candidate_projection["dependencies"]
            assert "context:5" not in submodule_candidate_projection["dependencies"]
            context_projection=page.evaluate("""async () => {
                const {toScopedSemanticsInContext}=await import('/math-formula.mjs');
                return toScopedSemanticsInContext('x + y = y + x',{context:[
                    {id:'object-x',name:'x',type:'Nat'},
                    {id:'object-y',name:'y',type:'Nat'}
                ]});
            }""")
            judgment_projection=page.evaluate("""async () => {
                const {toScopedSemanticsFromJudgment}=await import('/math-formula.mjs');
                const name=s=>[[],'str',s];
                const nat=['const',name('Nat'),[]];
                const judgment={
                    schema:1,format:'leanduet.kernel-judgment',declaration:name('context_bridge'),
                    path:'root/body/body',universes:[],judgment:{
                        kind:'expression',
                        context:[
                            {slot:0,name:name('x'),display:'x',binder:'explicit',internal:false,type:nat,value:null},
                            {slot:1,name:name('y'),display:'y',binder:'explicit',internal:false,type:nat,value:null}
                        ],
                        term:['local',1],type:nat,formula:null,
                        roundTrip:{checked:true,shapePreserved:true,encodingPreserved:true,typeDefEq:true,
                            freshContextChecked:true,mode:'same-environment-fresh-context'}
                    }
                };
                return toScopedSemanticsFromJudgment('x + y = y + x',{leanIR:judgment});
            }""")
            existential_projection=page.evaluate("""async () => {
                const {toScopedSemantics}=await import('/math-formula.mjs');
                return toScopedSemantics('∀ y : Nat, ∃ z : Nat, y + z = z + y');
            }""")
            assert context_projection["context"][0]["id"]=="object-x"
            assert context_projection["formula"]["left"]["left"]=={"kind":"var","index":1}
            assert context_projection["formula"]["left"]["right"]=={"kind":"var","index":0}
            assert judgment_projection["context"]==[
                {"id":"context_bridge:root/body/body:slot:0","name":"x","type":"Nat"},
                {"id":"context_bridge:root/body/body:slot:1","name":"y","type":"Nat"}
            ]
            assert judgment_projection["formula"]==context_projection["formula"]
            assert existential_projection["schema"]=="leanduet.scoped-semantics.formula"
            assert existential_projection["formula"]["kind"]=="all"
            assert existential_projection["formula"]["body"]["kind"]=="exists"
            assert existential_projection["formula"]["body"]["body"]["left"]["left"]=={"kind":"var","index":1}
            expect(page.locator("#theoremName")).to_have_text("compose imp")
            expect(page.locator("#narrativeStatus")).to_contain_text("Authored example")
            expect(page.locator("#statement math")).to_have_count(3)
            page.locator("#reading .step").last.click()
            expect(page.locator("#inspectCode")).to_have_text("exact hqr hq")
            page.locator("#editStep").click()
            page.locator("#stepInput").fill("Conclude using hqr (hpq hp)")
            page.locator("#applyStep").click()
            expect(page.locator("#lean")).to_have_value(__import__("re").compile(r"exact hqr \(hpq hp\)"))
            expect(page.locator("#narrativeStatus")).to_contain_text("Structural view")
            page.reload()
            expect(page.locator("#lean")).to_have_value(__import__("re").compile(r"exact hqr \(hpq hp\)"))
            page.locator("#focusMode").click()
            expect(page.locator(".codepane")).to_be_hidden()
            page.locator("#focusMode").click()
            expect(page.locator(".codepane")).to_be_visible()
            page.locator("#check").click()
            expect(page.locator("#verifyState")).to_have_text("Lean passed",timeout=60000)
            page.locator('[data-view="typed"]').click()
            page.locator("#extractTerm").click()
            expect(page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            expect(page.locator("#typedNarrative")).to_contain_text("Apply hqr")
            page.locator("#traceInspector > summary").click()
            page.locator("#traceProof").click()
            expect(page.locator("#traceStatus")).to_have_text("Captured tactic trace from Lean's elaboration.",timeout=120000)
            expect(page.locator("#tacticTrace")).to_contain_text("exact hqr (hpq hp)")
            expect(page.locator("#tacticTrace")).to_contain_text("Goals before")
            page.locator("#interfaceLanguage").select_option("zh")
            expect(page.locator("#traceInspector > summary")).to_contain_text("tactic 执行轨迹")
            expect(page.locator("#tacticTrace")).to_contain_text("执行前的目标")
            page.locator("#interfaceLanguage").select_option("en")
            page.locator("#collapseProof").click()
            expect(page.locator("#typedNarrative")).to_contain_text("hidden steps")
            expect(page.locator("#typedNarrative")).not_to_contain_text("Apply hpq")
            page.locator("#expandProof").click()
            expect(page.locator("#typedNarrative")).to_contain_text("Apply hpq")
            page.locator("#typedLanguage").select_option("zh")
            expect(page.locator("#typedNarrative")).to_contain_text("应用")
            page.locator('[data-view="reading"]').click()
            page.locator("#lean").fill(page.locator("#lean").input_value()+"  rfl\n")
            page.locator('[data-view="prose"]').click()
            page.locator("#prose").fill(page.locator("#prose").input_value()+"draft")
            page.locator("#fromProse").click()
            expect(page.locator("#notice")).to_contain_text("Both sides changed")
            page.reload()
            expect(page.locator("#leanDirty")).to_have_text("Edited")
            expect(page.locator("#proseDirty")).to_have_text("Edited")
            page.locator("#theme").click()
            expect(page.locator("html")).to_have_attribute("data-theme","dark")
            page.reload()
            expect(page.locator("html")).to_have_attribute("data-theme","dark")
            page.set_viewport_size({"width":390,"height":844})
            assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth + 1"), page.evaluate("Array.from(document.querySelectorAll(\'body *\')).filter(x=>x.getBoundingClientRect().right>innerWidth+1&&x.getBoundingClientRect().width>0).map(x=>[x.tagName,x.id,x.className?.toString(),Math.round(x.getBoundingClientRect().right)]).slice(0,20)")
            page.screenshot(path=str(ROOT/"browser-smoke.png"),full_page=True)
            patch_page=browser.new_page(viewport={"width":1440,"height":900})
            patch_page.on("pageerror",lambda error:errors.append(str(error)))
            patch_page.goto(url)
            source="""theorem patch_example (P Q R : Prop) (hpq : P → Q) (hqr : Q → R) (hq : Q) : P → R := by
  intro hp
  exact hqr (hpq hp)
"""
            patch_page.locator("#lean").fill(source)
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#adopt").click()
            patch_page.locator('[data-view="typed"]').click()
            patch_page.locator("#extractTerm").click()
            expect(patch_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            # Open all nested proof nodes to reach the hpq application.
            patch_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            patch_page.locator(".typedNode").filter(has=patch_page.locator("summary").filter(has_text=__import__("re").compile("^Apply hpq$"))).last.locator(":scope > .typedEdit").click()
            expect(patch_page.locator("#patchScope")).to_contain_text("hq")
            patch_page.get_by_role("button",name="Use hypothesis hq").click()
            expect(patch_page.locator("#patchTerm")).to_have_value("hq")
            patch_page.locator("#checkPatch").click()
            expect(patch_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            expect(patch_page.locator("#patchPreview")).to_contain_text("hqr hq")
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#applyPatch").click()
            expect(patch_page.locator("#lean")).to_have_value(__import__("re").compile(r"hqr hq"))
            patch_page.locator("#check").click()
            expect(patch_page.locator("#verifyState")).to_have_text("Lean passed",timeout=60000)
            pair_source="""theorem witness_pair : ∃ n : Nat, n = n := by
  exact ⟨0, rfl⟩
"""
            patch_page.locator("#lean").fill(pair_source)
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#adopt").click()
            patch_page.locator('[data-view="typed"]').click()
            patch_page.locator("#extractTerm").click()
            expect(patch_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            patch_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            patch_page.locator(".typedNode").filter(has=patch_page.locator("summary").filter(has_text=__import__("re").compile("^Apply Exists.intro$"))).last.locator(":scope > .typedEdit").click()
            expect(patch_page.locator("#witnessPair")).to_be_visible()
            patch_page.locator("#witnessValue").fill("1")
            patch_page.locator("#witnessEvidence").fill("rfl")
            expect(patch_page.locator("#patchTerm")).to_have_value("Exists.intro (1) (rfl)")
            patch_page.locator("#checkPatch").click()
            expect(patch_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#applyPatch").click()
            patch_page.locator("#check").click()
            expect(patch_page.locator("#verifyState")).to_have_text("Lean passed",timeout=60000)
            rule_source="""theorem reversed (a b : Nat) (h : a = b) : b = a := by
  exact Eq.symm h
"""
            patch_page.locator("#lean").fill(rule_source)
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#adopt").click()
            patch_page.locator('[data-view="typed"]').click()
            patch_page.locator("#extractTerm").click()
            expect(patch_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            patch_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            patch_page.locator(".typedNode").filter(has=patch_page.locator("summary").filter(has_text=__import__("re").compile("^Apply Eq.symm$"))).last.locator(":scope > .typedEdit").click()
            patch_page.locator("#ruleIntent").fill("由等式对称性，使用 h")
            patch_page.locator("#findRules").click()
            expect(patch_page.locator("#ruleResults")).to_contain_text("Eq.symm",timeout=60000)
            patch_page.locator("#ruleResults").get_by_role("button",name="Use this proof").first.click()
            patch_page.locator("#checkPatch").click()
            expect(patch_page.locator("#patchStatus")).to_contain_text("No structural change",timeout=120000)
            chain_source="""theorem chain_demo (P Q R : Prop) (f : P → Q) (g : Q → R) (p : P) : R := by
  exact g (f p)
"""
            patch_page.locator("#lean").fill(chain_source)
            patch_page.once("dialog",lambda d:d.accept())
            patch_page.locator("#adopt").click()
            patch_page.locator('[data-view="typed"]').click()
            patch_page.locator("#extractTerm").click()
            expect(patch_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            patch_page.locator("#typedLanguage").select_option("ja")
            expect(patch_page.locator("#typedNarrative")).to_contain_text("適用する g")
            patch_page.locator("#typedNarrative .derivedStep").filter(has_text="適用する g").get_by_role("button",name="この推論を編集").click()
            patch_page.locator("#chainEditor summary").click()
            patch_page.locator("#chainFormat").select_option("natural")
            patch_page.locator("#chainText").fill("建立 hq : $Q$，由 f，使用 p\n因此 $R$，由 g，使用 hq")
            expect(patch_page.locator("#draftTranslation")).to_contain_text("have hq : Q := f p")
            expect(patch_page.locator("#draftTranslation")).to_contain_text("exact g hq")
            patch_page.locator("#compileChain").click()
            expect(patch_page.locator("#patchTerm")).to_have_value("by\n  have hq : Q := f p\n  show R\n  exact g hq")
            original_draft="建立 hq : $Q$\n$R$"
            patch_page.locator("#chainText").fill(original_draft)
            rows=patch_page.locator("#draftTranslation .ruleResult")
            rows.nth(0).get_by_role("button",name="Use this candidate").first.click()
            rows.nth(1).get_by_role("button",name="Use this candidate").first.click()
            expect(patch_page.locator("#chainText")).to_have_value(original_draft)
            assert rows.nth(0).get_attribute("data-resolution-status")=="candidate-unverified"
            expect(rows.nth(0)).to_contain_text("Candidate generated · Lean not checked")
            patch_page.locator("#compileChain").click()
            expect(patch_page.locator("#patchTerm")).to_have_value("by\n  have hq : Q := f p\n  show R\n  exact g hq")
            patch_page.locator("#chainText").fill(original_draft+"\n")
            expect(patch_page.locator("#patchTerm")).to_have_value("")
            expect(patch_page.locator("#draftTranslation")).to_contain_text("Clear choice")
            patch_page.locator("#chainText").fill("建立 hq : $Q$\n$P$")
            expect(patch_page.locator("#draftTranslation .ruleResult").nth(1)).not_to_contain_text("Clear choice")
            patch_page.locator("#chainFormat").select_option("controlled")
            patch_page.locator("#chainText").fill("建立 hq | f using p\n结论 | g using hq")
            patch_page.locator("#inferChain").click()
            expect(patch_page.locator("#chainBindings")).to_contain_text("Q",timeout=60000)
            expect(patch_page.locator("#patchTerm")).to_have_value("by\n  have hq := f p\n  exact g hq")
            patch_page.locator("#checkPatch").click()
            expect(patch_page.locator("#patchStatus")).to_contain_text(__import__("re").compile("Checked by Lean|No structural change"),timeout=120000)
            case_page=browser.new_page(viewport={"width":1440,"height":900})
            case_page.on("pageerror",lambda error:errors.append(str(error)))
            case_page.goto(url)
            case_source="""theorem interleaved_demo (h : True ∨ True) (j : True ∨ True) (p : True)
    (f g k l m : True → True) : True := by
  exact Or.elim h (fun hp => g hp) (fun hq => k hq)
"""
            case_page.locator("#lean").fill(case_source)
            case_page.once("dialog",lambda d:d.accept())
            case_page.locator("#adopt").click()
            case_page.locator('[data-view="typed"]').click()
            case_page.locator("#extractTerm").click()
            expect(case_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            case_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            case_node=case_page.locator("#typedTree summary").filter(has_text=__import__("re").compile("^Apply Or\\.elim$")).last.locator("xpath=..")
            case_node.locator(":scope > button.typedEdit").click()
            case_page.locator("#chainEditor summary").click()
            case_page.locator("#chainFormat").select_option("natural")
            case_text="establish hr : $True$ | f p\n分情况讨论 h，建立 hT : $True$\n  左支 hp\n    $True$ | g hp\n  右支 hq\n    $True$ | k hq\nestablish ht : $True$ | hT\ncases j, establish jT : $True$\n  left case hu\n    $True$ | l hu\n  right case hv\n    $True$ | m hv\n$True$ | jT"
            partial_case_text="分情况讨论 h，建立 hT : $True$\n  左支 hp\n    unsupported ⊛\n  右支 hq\n    $True$ | k hq\nestablish ht : $True$ | hT\ncases j, establish jT : $True$\n  left case hu\n    $True$ | l hu\n  right case hv\n    $True$ | m hv\n$True$ | jT"
            case_page.locator("#chainText").fill(partial_case_text)
            expect(case_page.locator("#draftTranslation")).to_contain_text("inl hp : True ⊢ True · open")
            expect(case_page.locator("#draftTranslation")).to_contain_text("cases j")
            expect(case_page.locator("#draftTranslation")).to_contain_text("Line 6 · translated · depends-on-open")
            assert case_page.locator("#patchTerm").input_value()=="", "an open branch must not stage a Lean candidate"
            case_page.locator("#chainText").fill(case_text)
            expect(case_page.locator("#draftTranslation")).to_contain_text("cases h into inl hp: True / inr hq: True")
            case_page.locator("#inferChain").click()
            expect(case_page.locator("#chainBindings")).to_contain_text("hT",timeout=120000)
            expect(case_page.locator("#chainBindings")).not_to_contain_text("hp")
            expect(case_page.locator("#chainBindings")).not_to_contain_text("hq")
            assert "cases h with" in case_page.locator("#patchTerm").input_value()
            assert "cases j with" in case_page.locator("#patchTerm").input_value()
            case_page.locator("#checkPatch").click()
            expect(case_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            case_page.once("dialog",lambda d:d.accept())
            case_page.locator("#applyPatch").click()
            case_page.locator("#check").click()
            expect(case_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            # The browser's controlled editor deliberately accepts one theorem
            # plus imports. Keep this UI fixture within that supported source
            # shape; the set-intersection-specific Lean prelude is compiled in
            # tests/interpret_integration.py instead.
            set_source="""theorem predicate_intersection_left {α : Type} (A B : α → Prop) :
    ∀ x : α, A x ∧ B x → A x := by
  intro x
  intro hx
  exact And.left hx
"""
            case_page.locator("#lean").fill(set_source)
            case_page.once("dialog",lambda d:d.accept())
            case_page.locator("#adopt").click()
            case_page.locator('[data-view="typed"]').click()
            case_page.locator("#extractTerm").click()
            expect(case_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            case_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            set_projection=case_page.locator(".typedNode").filter(has=case_page.locator("summary").filter(has_text=__import__("re").compile("^Apply And\\.left$"))).last
            set_projection.locator(":scope > .typedEdit").click()
            case_page.locator("#chainEditor summary").click()
            case_page.locator("#chainFormat").select_option("natural")
            case_page.locator("#chainText").fill("因此 $A(x)$，由 And.left，使用 hx")
            case_page.locator("#inferChain").click()
            expect(case_page.locator("#draftTranslation")).to_contain_text("exact And.left hx")
            case_page.locator("#compileChain").click()
            expect(case_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"exact And\.left hx"))
            case_page.locator("#checkPatch").click()
            expect(case_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            case_page.close()
            operation_page=browser.new_page(viewport={"width":1440,"height":900})
            operation_page.on("pageerror",lambda error:errors.append(str(error)))
            operation_page.goto(url)
            operation_source="""theorem operation_choice_demo (P : Nat → Prop) (hall : ∀ x : Nat, P x)
    (he : ∃ y : Nat, P y) (h : True ∨ True) :
    (∀ witness : ∃ y : Nat, P y, ∀ x : Nat, P x) := by
  intro witness
  exact hall
"""
            operation_page.locator("#lean").fill(operation_source)
            operation_page.once("dialog",lambda d:d.accept())
            operation_page.locator("#adopt").click()
            operation_page.locator('[data-view="typed"]').click()
            operation_page.locator("#extractTerm").click()
            expect(operation_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(operation_page,includes=("∀","P x"),summary="Use hypothesis",term="hall")
            expect(operation_page.locator("#patchTarget")).to_contain_text("∀")
            expect(operation_page.locator("#patchScope")).to_contain_text("he")
            operation_page.locator("#chainEditor summary").click()
            operation_page.locator("#chainFormat").select_option("natural")
            operation_text="""take an element x : $Nat$ satisfying $P(x)$
unsupported ⊛"""
            operation_page.locator("#chainText").fill(operation_text)
            operation_row=operation_page.locator("#draftTranslation .ruleResult").first
            expect(operation_row).to_contain_text("universal-variable introduction")
            expect(operation_row).to_contain_text("existential witness extraction")
            operation_row.get_by_role("button",name="Use this candidate").first.click()
            expect(operation_page.locator("#chainStatus")).to_contain_text("Candidate choice changed")
            expect(operation_row).to_contain_text("Clear choice")
            operation_text=operation_text.replace("element x", "element z").replace("P(x)", "P(z)")
            operation_page.locator("#chainText").fill(operation_text)
            operation_row=operation_page.locator("#draftTranslation .ruleResult").first
            expect(operation_row).to_contain_text("universal-variable introduction")
            expect(operation_row).to_contain_text("Clear choice")
            operation_text=operation_text.replace("unsupported ⊛", """cases h, establish hp : $P(z)$
  left case hleft
    $P(z)$ | hall z
  right case hright
    $P(z)$ | hall z
$P(z)$ | hp""")
            operation_page.locator("#chainText").fill(operation_text)
            operation_row=operation_page.locator("#draftTranslation .ruleResult").first
            expect(operation_row).to_contain_text("universal-variable introduction")
            expect(operation_row).to_contain_text("Clear choice")
            operation_page.locator("#compileChain").click()
            expect(operation_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"intro z[\s\S]*cases h with[\s\S]*exact hall z[\s\S]*exact hp"))
            operation_page.locator("#checkPatch").click()
            expect(operation_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            operation_page.once("dialog",lambda d:d.accept())
            operation_page.locator("#applyPatch").click()
            operation_page.locator("#check").click()
            expect(operation_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            operation_page.close()
            lemma_page=browser.new_page(viewport={"width":1440,"height":900})
            lemma_page.on("pageerror",lambda error:errors.append(str(error)))
            lemma_page.goto(url)
            lemma_page.locator("#lean").fill("""theorem local_lemma_demo (Q R : Prop) (hq : Q) (gr : Q → R) : R := by
  have localQ : Q := hq
  exact gr localQ
""")
            lemma_page.once("dialog",lambda d:d.accept())
            lemma_page.locator("#adopt").click()
            lemma_page.locator('[data-view="typed"]').click()
            lemma_page.locator("#extractTerm").click()
            expect(lemma_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(lemma_page,exact_type="R",summary="Establish local binding localQ")
            expect(lemma_page.locator("#patchTarget")).to_contain_text("R")
            lemma_page.locator("#chainEditor summary").click()
            lemma_page.locator("#chainFormat").select_option("natural")
            lemma_text="""local lemma localQ : $Q$
  proof
    $Q$ | hq
$R$ | gr localQ"""
            lemma_page.locator("#chainText").fill(lemma_text)
            lemma_row=lemma_page.locator("#draftTranslation .ruleResult").first
            expect(lemma_row).to_contain_text("local lemma")
            lemma_page.locator("#inferChain").click()
            expect(lemma_page.locator("#chainStatus")).to_contain_text("Intermediate propositions inferred by Lean",timeout=120000)
            expect(lemma_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"have localQ : Q := by[\s\S]*exact hq[\s\S]*exact gr localQ"))
            lemma_page.locator("#checkPatch").click()
            expect(lemma_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            lemma_page.once("dialog",lambda d:d.accept())
            lemma_page.locator("#applyPatch").click()
            lemma_page.locator("#check").click()
            expect(lemma_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            lemma_page.close()
            restricted_page=browser.new_page(viewport={"width":1440,"height":900})
            restricted_page.on("pageerror",lambda error:errors.append(str(error)))
            restricted_page.goto(url)
            restricted_page.locator("#lean").fill("""theorem restricted_forall_demo (A : List Nat) (P : Nat → Prop)
    (hall : ∀ x : Nat, x ∈ A → P x) : ∀ x ∈ A, P x := by
  exact fun x hx => hall x hx
""")
            restricted_page.once("dialog",lambda d:d.accept())
            restricted_page.locator("#adopt").click()
            restricted_page.locator('[data-view="typed"]').click()
            restricted_page.locator("#extractTerm").click()
            expect(restricted_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(restricted_page,includes=("∀","P x"),summary="Introduce x",term="fun x hx => hall x hx")
            expect(restricted_page.locator("#patchTarget")).to_contain_text("∀")
            if not restricted_page.locator("#chainEditor").evaluate("(editor) => editor.open"):
                restricted_page.locator("#chainEditor summary").click()
            restricted_page.locator("#chainFormat").select_option("natural")
            restricted_page.locator("#chainText").fill("take an arbitrary element z : $Nat$ in A satisfying $P(z)$\nassume hz : $z ∈ A$\n$P(z)$ | hall z hz")
            bounded_row=restricted_page.locator("#draftTranslation .ruleResult").first
            assert restricted_page.locator("#draftTranslation .ruleResult").count()>0, "Target: "+restricted_page.locator("#patchTarget").inner_text()+"; input: "+restricted_page.locator("#chainText").input_value()+"; draft preview: "+restricted_page.locator("#draftTranslation").inner_text()
            expect(bounded_row).to_contain_text("arbitrary element introduction under a set restriction")
            expect(bounded_row).to_contain_text("After introduction, establish (z ∈ A)")
            restricted_page.locator("#compileChain").click()
            expect(restricted_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"intro z[\s\S]*intro hz[\s\S]*exact hall z hz"))
            restricted_page.locator("#checkPatch").click()
            expect(restricted_page.locator("#applyPatch")).to_be_enabled(timeout=120000)

            restricted_page.locator("#lean").fill("""theorem restricted_exists_demo (A : List Nat) (P : Nat → Prop)
    (h : ∃ x ∈ A, P x) (hq : True) : True := by
  rcases h with ⟨x, hxp⟩
  exact hq
""")
            restricted_page.once("dialog",lambda d:d.accept())
            restricted_page.locator("#adopt").click()
            restricted_page.locator('[data-view="typed"]').click()
            restricted_page.locator("#extractTerm").click()
            expect(restricted_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(restricted_page,exact_type="True")
            expect(restricted_page.locator("#patchTarget")).to_contain_text("True")
            if not restricted_page.locator("#chainEditor").evaluate("(editor) => editor.open"):
                restricted_page.locator("#chainEditor summary").click()
            restricted_page.locator("#chainFormat").select_option("natural")
            restricted_page.locator("#chainText").fill("take an element z : $Nat$ in A satisfying $P(z)$ from h\n$True$ | hq")
            bounded_witness=restricted_page.locator("#draftTranslation .ruleResult").first
            expect(bounded_witness).to_contain_text("restricted existential witness extraction")
            expect(bounded_witness).to_contain_text("h_z : ((z ∈ A) ∧ (P z))")
            restricted_page.locator("#compileChain").click()
            expect(restricted_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"rcases duet_exists_z with ⟨z, h_z⟩[\s\S]*exact hq"))
            restricted_page.locator("#checkPatch").click()
            expect(restricted_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            restricted_page.close()
            exploration_source=patch_page.locator("#lean").input_value()
            patch_page.locator("#noteGoal").click()
            assert "Goal snapshot" in patch_page.locator("#prompt").input_value()
            patch_page.locator("#prompt").fill("A trial: $R$")
            patch_page.locator("#prompt").evaluate("(e)=>{e.focus();e.setSelectionRange(9,12);e.dispatchEvent(new Event('select'));}")
            patch_page.locator("#stageFormula").click()
            expect(patch_page.locator("#formulaGoal")).to_have_value("$R$")
            expect(patch_page.locator("#lean")).to_have_value(exploration_source)
            patch_page.locator("#irInspector summary").click()
            patch_page.locator("#inspectIR").click()
            expect(patch_page.locator("#irStatus")).to_contain_text("formula matches goal",timeout=60000)
            expect(patch_page.locator("#irOutput")).to_contain_text("leanduet.kernel-judgment")
            expect(patch_page.locator("#irStatus")).to_contain_text("Lean round trip checked")
            patch_page.locator("#formulaGoal").fill("$P$")
            patch_page.locator("#inspectIR").click()
            expect(patch_page.locator("#irStatus")).to_contain_text("formula does not match goal",timeout=60000)
            patch_page.locator("#irInspector summary").click()
            patch_page.locator("#abstractPanel summary").click()
            patch_page.locator("#abstractProof").click()
            expect(patch_page.locator("#abstractStatus")).to_contain_text("Standalone theorem compiled",timeout=120000)
            expect(patch_page.locator("#abstractOutput")).to_contain_text("theorem LeanDuetExtractedLemma")
            expect(patch_page.locator("#lean")).to_have_value(chain_source)
            patch_page.locator("#abstractPanel summary").click()
            patch_page.locator("#chainFormat").select_option("formula")
            patch_page.locator("#chainText").fill("$Q$\n$R$")
            patch_page.locator("#inferChain").click()
            expect(patch_page.locator("#chainBindings")).to_contain_text("duet_h1",timeout=60000)
            expect(patch_page.locator("#patchTerm")).to_have_value("by\n  have duet_h1 : Q := by exact?\n  show R\n  exact?")
            patch_page.locator("#chainFormat").select_option("controlled")
            patch_page.locator("#chainText").fill("结论 | g using missing")
            expect(patch_page.locator("#applyPatch")).to_be_disabled()
            patch_page.locator("#compileChain").click()
            expect(patch_page.locator("#chainStatus")).to_contain_text("unknown, ambiguous or forward reference")
            patch_page.close()
            composition_page=browser.new_page(viewport={"width":1440,"height":900})
            composition_page.on("pageerror",lambda error:errors.append(str(error)))
            composition_page.goto(url)
            composition_source="""theorem composition_formula_in_browser (f g : Nat → Nat) :
    (f ∘ g) = (f ∘ g) := by
  rfl
"""
            composition_page.locator("#lean").fill(composition_source)
            composition_page.once("dialog",lambda d:d.accept())
            composition_page.locator("#adopt").click()
            composition_page.locator('[data-view="typed"]').click()
            composition_page.locator("#extractTerm").click()
            expect(composition_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(composition_page,includes=("f ∘ g",))
            if not composition_page.locator("#chainEditor").evaluate("(editor) => editor.open"):
                composition_page.locator("#chainEditor summary").click()
            composition_page.locator("#chainFormat").select_option("formula")
            composition_page.locator("#chainText").fill("$f ∘ g = f ∘ g$")
            composition_page.locator("#compileChain").click()
            expect(composition_page.locator("#chainStatus")).to_contain_text("1 steps compiled to a candidate")
            composition_candidate=composition_page.locator("#patchTerm").input_value()
            assert "show" in composition_candidate and composition_candidate.count("∘")==2,composition_candidate
            composition_page.close()
            live_page=browser.new_page(viewport={"width":1440,"height":900})
            live_page.on("pageerror",lambda error:errors.append(str(error)))
            live_page.goto(url)
            live_source="""theorem live_duet (P : Prop) (h1 h2 : P) : P := by
  exact h1
"""
            live_page.locator("#lean").fill(live_source)
            live_page.once("dialog",lambda d:d.accept())
            live_page.locator("#adopt").click()
            live_page.locator('[data-view="typed"]').click()
            live_page.locator("#typedLanguage").select_option("en")
            live_page.locator("#liveNarrative").check()
            expect(live_page.locator("#typedNarrative")).to_contain_text("Use h1",timeout=60000)
            live_page.locator("#typedNarrative .derivedStep").filter(has_text="Use h1").get_by_role("button",name="Edit this inference").click()
            live_page.locator("#wordingInput").fill("From our original observation,")
            expect(live_page.locator("#typedNarrative")).to_contain_text("From our original observation,")
            live_page.locator("#interpretPanel > summary").click()
            live_page.locator("#interpretText").fill("Therefore, $P$ | h2\n$False$ | h1\nunsupported ⊛")
            expect(live_page.locator("#interpretResults")).to_contain_text("Unresolved")
            live_page.locator("#interpretRun").click()
            expect(live_page.locator("#interpretStatus")).to_contain_text("1 locally checked candidate",timeout=60000)
            expect(live_page.locator("#interpretResults")).to_contain_text("rejected")
            live_page.locator("#interpretResults").get_by_role("button",name="Use candidate").click()
            expect(live_page.locator("#patchTerm")).to_have_value("h2")
            expect(live_page.locator("#lean")).to_have_value(live_source)
            live_page.locator("#auto").check()
            live_page.locator("#lean").fill(live_source.replace("exact h1","exact h2"))
            expect(live_page.locator("#typedNarrative")).to_contain_text("Use h2",timeout=60000)
            expect(live_page.locator("#typedNarrative")).to_contain_text("1 detached author annotation")
            expect(live_page.locator("#typedNarrative .authorWording")).to_have_count(0)
            live_page.close()
            about=browser.new_page(viewport={"width":390,"height":844})
            about.on("pageerror",lambda error:errors.append(str(error)))
            about.goto(url+"/about.html#zh")
            expect(about.locator("html")).to_have_attribute("lang","zh-CN")
            expect(about.locator("article#zh")).to_be_visible()
            expect(about.locator("article#en")).to_be_hidden()
            about.get_by_role("link",name="日本語").click()
            expect(about.locator("html")).to_have_attribute("lang","ja")
            expect(about.locator("article#ja")).to_be_visible()
            expect(about.locator("article#zh")).to_be_hidden()
            assert about.evaluate("document.documentElement.scrollWidth <= window.innerWidth + 1"),"about mobile overflow"
            about.close()
            subgoal_page=browser.new_page(viewport={"width":1440,"height":900})
            subgoal_page.on("pageerror",lambda error:errors.append(str(error)))
            subgoal_page.goto(url)
            pair_source="""theorem conjunction_demo (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  exact And.intro hp hq
"""
            subgoal_page.locator("#lean").fill(pair_source)
            subgoal_page.once("dialog",lambda d:d.accept())
            subgoal_page.locator("#adopt").click()
            subgoal_page.locator('[data-view="typed"]').click()
            subgoal_page.locator("#extractTerm").click()
            expect(subgoal_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            subgoal_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            pair_node=subgoal_page.locator(".typedNode").filter(has=subgoal_page.locator("summary").filter(has_text=__import__("re").compile("^Apply And\\.intro$"))).last
            pair_node.locator(":scope > button.typedEdit").click()
            subgoal_page.locator("#chainEditor summary").click()
            subgoal_page.locator("#chainFormat").select_option("natural")
            subgoal_page.locator("#chainText").fill("split conjunction\n  first goal\n    $P$ | hp\n  second goal\n    $Q$ | hq")
            expect(subgoal_page.locator("#draftTranslation")).to_contain_text("split conjunction into first: P and second: Q")
            expect(subgoal_page.locator("#draftTranslation")).to_contain_text("first · P · complete")
            expect(subgoal_page.locator("#draftTranslation")).to_contain_text("second · Q · complete")
            subgoal_page.locator("#compileChain").click()
            expect(subgoal_page.locator("#patchTerm")).to_have_value("by\n  constructor\n  ·\n    show P\n    exact hp\n  ·\n    show Q\n    exact hq")
            subgoal_page.locator("#checkPatch").click()
            expect(subgoal_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            subgoal_page.once("dialog",lambda d:d.accept())
            subgoal_page.locator("#applyPatch").click()
            subgoal_page.locator("#check").click()
            expect(subgoal_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            subgoal_page.close()
            goalop_page=browser.new_page(viewport={"width":1440,"height":900})
            goalop_page.on("pageerror",lambda error:errors.append(str(error)))
            goalop_page.goto(url)
            iff_source="""theorem equivalence_demo (P Q : Prop) (forward : P → Q) (backward : Q → P) : P ↔ Q := by
  exact Iff.intro forward backward
"""
            goalop_page.locator("#lean").fill(iff_source)
            goalop_page.once("dialog",lambda d:d.accept())
            goalop_page.locator("#adopt").click()
            goalop_page.locator('[data-view="typed"]').click()
            goalop_page.locator("#extractTerm").click()
            expect(goalop_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            goalop_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            iff_node=goalop_page.locator(".typedNode").filter(has=goalop_page.locator("summary").filter(has_text=__import__("re").compile("^Apply Iff\\.intro$"))).last
            iff_node.locator(":scope > button.typedEdit").click()
            goalop_page.locator("#chainEditor summary").click()
            goalop_page.locator("#chainFormat").select_option("natural")
            goalop_page.locator("#chainText").fill("prove equivalence\n  forward direction\n    assume hp : $P$\n    $Q$ | forward hp\n  reverse direction\n    assume hq : $Q$\n    $P$ | backward hq")
            expect(goalop_page.locator("#draftTranslation")).to_contain_text("prove both directions")
            goalop_page.locator("#compileChain").click()
            expect(goalop_page.locator("#patchTerm")).to_have_value(__import__("re").compile("constructor"))
            goalop_page.locator("#checkPatch").click()
            expect(goalop_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            goalop_page.once("dialog",lambda d:d.accept())
            goalop_page.locator("#applyPatch").click()
            goalop_page.locator("#check").click()
            expect(goalop_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            goalop_page.locator("#lean").fill("theorem explicit_witness_demo (P : Nat → Prop) (a : Nat) (ha : P a) : ∃ x : Nat, P x := by\n  exact ⟨a, ha⟩\n")
            goalop_page.once("dialog",lambda d:d.accept())
            goalop_page.locator("#adopt").click()
            goalop_page.locator('[data-view="typed"]').click()
            goalop_page.locator("#extractTerm").click()
            expect(goalop_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            goalop_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            exists_node=goalop_page.locator(".typedNode").filter(has=goalop_page.locator("summary").filter(has_text=__import__("re").compile("^Apply Exists\\.intro$"))).last
            exists_node.locator(":scope > button.typedEdit").click()
            if not goalop_page.locator("#chainEditor").evaluate("(editor) => editor.open"):
                goalop_page.locator("#chainEditor summary").click()
            goalop_page.locator("#chainText").fill("construct witness a\n  witness property\n    $P(a)$ | ha")
            expect(goalop_page.locator("#draftTranslation")).to_contain_text("construct witness a")
            goalop_page.locator("#compileChain").click()
            expect(goalop_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"refine ⟨a, \?_⟩"))
            goalop_page.locator("#checkPatch").click()
            expect(goalop_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            goalop_page.once("dialog",lambda d:d.accept())
            goalop_page.locator("#applyPatch").click()
            goalop_page.locator("#check").click()
            expect(goalop_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            goalop_page.close()
            false_page=browser.new_page(viewport={"width":1440,"height":900})
            false_page.on("pageerror",lambda error:errors.append(str(error)))
            false_page.goto(url)
            false_source="""theorem ex_falso_demo (P : Prop) (hFalse : False) : P := by
  exact False.elim hFalse
"""
            false_page.locator("#lean").fill(false_source)
            false_page.once("dialog",lambda d:d.accept())
            false_page.locator("#adopt").click()
            false_page.locator('[data-view="typed"]').click()
            false_page.locator("#extractTerm").click()
            expect(false_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            false_page.locator("#typedTree").evaluate("(root) => root.querySelectorAll('details.typedNode').forEach(x=>x.open=true)")
            false_node=false_page.locator(".typedNode").filter(has=false_page.locator("summary").filter(has_text=__import__("re").compile(r"^Apply False\.elim$"))).last
            false_node.locator(":scope > button.typedEdit").click()
            expect(false_page.locator("#patchTarget")).to_contain_text("P")
            expect(false_page.locator("#patchScope")).to_contain_text("P")
            expect(false_page.locator("#patchScope")).to_contain_text("hFalse")
            false_page.locator("#chainEditor summary").click()
            false_page.locator("#chainFormat").select_option("natural")
            false_page.locator("#chainText").fill("From hFalse, we obtain $P$")
            expect(false_page.locator("#draftTranslation")).to_contain_text("False.elim hFalse · false elimination")
            false_page.locator("#compileChain").click()
            expect(false_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"False\.elim hFalse"))
            false_page.locator("#checkPatch").click()
            expect(false_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            false_page.once("dialog",lambda d:d.accept())
            false_page.locator("#applyPatch").click()
            false_page.locator("#check").click()
            expect(false_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            false_page.close()

            classical_page=browser.new_page(viewport={"width":1440,"height":900})
            classical_page.on("pageerror",lambda error:errors.append(str(error)))
            classical_page.goto(url)
            classical_source="""theorem classical_double_negation (P : Prop) (h : ¬ ¬ P) : P := by
  exact Classical.byContradiction (fun hnot => h hnot)
"""
            classical_page.locator("#lean").fill(classical_source)
            classical_page.once("dialog",lambda d:d.accept())
            classical_page.locator("#adopt").click()
            classical_page.locator('[data-view="typed"]').click()
            classical_page.locator("#extractTerm").click()
            expect(classical_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(classical_page,exact_type="P",summary="Apply Classical.byContradiction")
            if not classical_page.locator("#chainEditor").evaluate("(editor) => editor.open"):
                classical_page.locator("#chainEditor summary").click()
            classical_page.locator("#chainFormat").select_option("natural")
            classical_page.locator("#chainText").fill("classical reductio hnot\n  contradiction\n    $False$ | h hnot")
            expect(classical_page.locator("#draftTranslation")).to_contain_text("classical reductio for P with hnot")
            classical_page.locator("#compileChain").click()
            expect(classical_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"Classical\.byContradiction[\s\S]*intro hnot"))
            classical_page.locator("#checkPatch").click()
            expect(classical_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            classical_page.once("dialog",lambda d:d.accept())
            classical_page.locator("#applyPatch").click()
            classical_page.locator("#check").click()
            expect(classical_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            classical_page.close()

            negation_page=browser.new_page(viewport={"width":1440,"height":900})
            negation_page.on("pageerror",lambda error:errors.append(str(error)))
            negation_page.goto(url)
            negation_source="""theorem intuitionistic_negation_browser (P Q : Prop) (hp : P) (hnot : ¬ P) : Q := by
  have hFalse : False := hnot hp
  exact False.elim hFalse
"""
            negation_page.locator("#lean").fill(negation_source)
            negation_page.once("dialog",lambda d:d.accept())
            negation_page.locator("#adopt").click()
            negation_page.locator('[data-view="typed"]').click()
            negation_page.locator("#extractTerm").click()
            expect(negation_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(negation_page,exact_type="Q",term="False.elim hFalse")
            expect(negation_page.locator("#patchTarget")).to_contain_text("Q")
            negation_page.locator("#chainEditor summary").click()
            negation_page.locator("#chainFormat").select_option("natural")
            negation_page.locator("#chainText").fill("From hnot and hp, we obtain $Q$")
            expect(negation_page.locator("#draftTranslation")).to_contain_text("False.elim (hnot hp)")
            negation_page.locator("#compileChain").click()
            expect(negation_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"False\.elim \(hnot hp\)"))
            with negation_page.expect_response(
                    lambda response: response.url.endswith("/api/patch") and response.request.method == "POST",
                    timeout=120000) as patch_response_info:
                negation_page.locator("#checkPatch").click()
            patch_response = patch_response_info.value
            try:
                expect(negation_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            except AssertionError as exc:
                raise AssertionError(
                    f"Negation proof patch was not enabled; HTTP {patch_response.status} "
                    f"body={patch_response.text()!r}; "
                    f"patchStatus={negation_page.locator('#patchStatus').inner_text()!r}; "
                    f"patchTerm={negation_page.locator('#patchTerm').input_value()!r}; "
                    f"pageErrors={errors!r}"
                ) from exc
            negation_page.once("dialog",lambda d:d.accept())
            negation_page.locator("#applyPatch").click()
            negation_page.locator("#check").click()
            expect(negation_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            negation_page.close()

            induction_page=browser.new_page(viewport={"width":1440,"height":900})
            induction_page.on("pageerror",lambda error:errors.append(str(error)))
            induction_page.goto(url)
            induction_source="""theorem nat_induction_browser : ∀ n : Nat, n = n := by
  intro n
  rfl
"""
            induction_page.locator("#lean").fill(induction_source)
            induction_page.once("dialog",lambda d:d.accept())
            induction_page.locator("#adopt").click()
            induction_page.locator('[data-view="typed"]').click()
            induction_page.locator("#extractTerm").click()
            expect(induction_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            # Induction is a goal operation on the explicit quantified target.
            # Selecting the nested proof of `P n` instead would ask the
            # operation planner to induct on an unquantified leaf goal.
            # Match the complete theorem target. The selector's displayed
            # depth is intentionally bounded, so substrings are not enough to
            # distinguish this goal from quantified ancestor conclusions.
            select_typed_edit(induction_page,exact_type="∀ (n : Nat), n = n")
            expect(induction_page.locator("#patchTarget")).to_contain_text("∀ (n : Nat), n = n")
            induction_page.locator("#chainEditor summary").click()
            induction_page.locator("#chainFormat").select_option("natural")
            induction_page.locator("#chainText").fill("induction n\n  zero case\n    $0 = 0$ | rfl\n  successor case\n    $n_step + 1 = n_step + 1$ | rfl")
            expect(induction_page.locator("#draftTranslation")).to_contain_text("base · (0 = 0) · complete")
            expect(induction_page.locator("#draftTranslation")).to_contain_text("successor · ((n_step + 1) = (n_step + 1)) · complete")
            induction_page.locator("#compileChain").click()
            expect(induction_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"induction n with[\s\S]*exact rfl[\s\S]*exact rfl"))
            induction_page.locator("#checkPatch").click()
            try:
                expect(induction_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            except AssertionError:
                print("Nat induction patch target:",induction_page.locator("#patchTarget").inner_text())
                print("Nat induction patch term:",repr(induction_page.locator("#patchTerm").input_value()))
                print("Nat induction patch status:",induction_page.locator("#patchStatus").inner_text())
                print("Nat induction scope:",induction_page.locator("#patchScope").inner_text())
                raise
            induction_page.once("dialog",lambda d:d.accept())
            induction_page.locator("#applyPatch").click()
            induction_page.locator("#check").click()
            expect(induction_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            induction_page.close()

            alpha_page=browser.new_page(viewport={"width":1440,"height":900})
            alpha_page.on("pageerror",lambda error:errors.append(str(error)))
            alpha_page.goto(url)
            alpha_source="""theorem alpha_candidate (P : Nat → Prop)
    (hall hall2 : ∀ x : Nat, P x) : ∀ n : Nat, P n := by
  exact fun n => hall n
"""
            alpha_page.locator("#lean").fill(alpha_source)
            alpha_page.once("dialog",lambda d:d.accept())
            alpha_page.locator("#adopt").click()
            alpha_page.locator('[data-view="typed"]').click()
            alpha_page.locator("#extractTerm").click()
            expect(alpha_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(alpha_page,exact_type="∀ (n : Nat), P n")
            alpha_page.locator("#chainEditor summary").click()
            alpha_page.locator("#chainFormat").select_option("natural")
            alpha_page.locator("#chainText").fill("take n : $Nat$\nTherefore $P(n)$")
            rows=alpha_page.locator("#draftTranslation .ruleResult")
            expect(rows.nth(1)).to_contain_text("hall n")
            expect(rows.nth(1)).to_contain_text("hall2 n")
            rows.nth(1).evaluate("""root => {
                const candidate=[...root.children].find(node=>
                    node.tagName==="CODE"&&node.textContent.includes("hall n ·"));
                if(!candidate) throw new Error("The hall n candidate is missing.");
                let button=candidate.nextElementSibling;
                while(button&&button.tagName!=="BUTTON"&&button.tagName!=="CODE")
                    button=button.nextElementSibling;
                if(!button||button.tagName!=="BUTTON")
                    throw new Error("The hall n candidate has no selection button.");
                button.click();
            }""")
            expect(rows.nth(1)).to_contain_text("Clear choice")
            alpha_page.locator("#chainText").fill("take k : $Nat$\nTherefore $P(k)$")
            expect(rows.nth(1)).to_contain_text("hall k")
            expect(rows.nth(1)).not_to_contain_text("hall n")
            expect(rows.nth(1)).to_contain_text("Clear choice")
            alpha_page.locator("#compileChain").click()
            expect(alpha_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"intro k[\s\S]*hall k"))
            alpha_page.locator("#checkPatch").click()
            expect(alpha_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            alpha_page.once("dialog",lambda d:d.accept())
            alpha_page.locator("#applyPatch").click()
            alpha_page.locator("#check").click()
            expect(alpha_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            alpha_page.close()

            shadow_page=browser.new_page(viewport={"width":1440,"height":900})
            shadow_page.on("pageerror",lambda error:errors.append(str(error)))
            shadow_page.goto(url)
            shadow_source="""theorem binder_shadow (x : Nat) (P Q R : Nat → Prop)
    (h : ∀ n : Nat, P n ∨ Q n)
    (f : ∀ n : Nat, P n → R n)
    (g : ∀ n : Nat, Q n → R n) : ∀ x : Nat, R x := by
  intro x
  have hPQ : P x ∨ Q x := h x
  cases hPQ with
  | inl hp => exact f x hp
  | inr hq => exact g x hq
"""
            shadow_page.locator("#lean").fill(shadow_source)
            shadow_page.once("dialog",lambda d:d.accept())
            shadow_page.locator("#adopt").click()
            shadow_page.locator('[data-view="typed"]').click()
            shadow_page.locator("#extractTerm").click()
            expect(shadow_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(shadow_page,exact_type="∀ (x : Nat), R x")
            shadow_page.locator("#chainEditor summary").click()
            shadow_page.locator("#chainFormat").select_option("natural")
            shadow_page.locator("#chainText").fill("""take x : $Nat$
establish hPQ : $P(x) ∨ Q(x)$ | h x
cases hPQ, establish hR : $R(x)$
  left case hp
    $R(x)$ | f x hp
  right case hq
    $R(x)$ | g x hq
$R(x)$ | hR""")
            shadow_page.locator("#compileChain").click()
            expect(shadow_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"intro x[\s\S]*cases hPQ with[\s\S]*exact f x hp[\s\S]*exact g x hq"))
            shadow_page.locator("#checkPatch").click()
            expect(shadow_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            shadow_page.once("dialog",lambda d:d.accept())
            shadow_page.locator("#applyPatch").click()
            shadow_page.locator("#check").click()
            expect(shadow_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            backend_shadow_source="""theorem chain_binder_shadow (Q : Prop) (hq : Q) (P : Nat → Prop) (hp : ∀ n : Nat, P n) : ∀ h : Nat, P h := by
  intro h
  exact hp h
"""
            shadow_page.locator("#lean").fill(backend_shadow_source)
            shadow_page.once("dialog",lambda d:d.accept())
            shadow_page.locator("#adopt").click()
            shadow_page.locator('[data-view="typed"]').click()
            shadow_page.locator("#extractTerm").click()
            expect(shadow_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(shadow_page,exact_type="∀ (h : Nat), P h")
            shadow_page.locator("#chainEditor summary").click()
            shadow_page.locator("#chainFormat").select_option("natural")
            shadow_page.locator("#chainText").fill("""establish h : $Q$ | hq
take h : $Nat$
$P(h)$ | hp h""")
            shadow_page.locator("#inferChain").click()
            expect(shadow_page.locator("#chainStatus")).to_contain_text("inferred by Lean",timeout=120000)
            expect(shadow_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"have h : Q[\s\S]*intro h[\s\S]*exact hp h"))
            shadow_page.locator("#checkPatch").click()
            expect(shadow_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            shadow_page.once("dialog",lambda d:d.accept())
            shadow_page.locator("#applyPatch").click()
            shadow_page.locator("#check").click()
            expect(shadow_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            shadow_page.close()

            element_shadow_page=browser.new_page(viewport={"width":1440,"height":900})
            element_shadow_page.on("pageerror",lambda error:errors.append(str(error)))
            element_shadow_page.goto(url)
            element_shadow_source="""theorem element_binder_shadow (x : Nat) (P : Nat → Prop)
    (hall : ∀ n : Nat, P n) : ∀ x : Nat, P x := by
  intro x
  exact hall x
"""
            element_shadow_page.locator("#lean").fill(element_shadow_source)
            element_shadow_page.once("dialog",lambda d:d.accept())
            element_shadow_page.locator("#adopt").click()
            element_shadow_page.locator('[data-view="typed"]').click()
            element_shadow_page.locator("#extractTerm").click()
            expect(element_shadow_page.locator("#typedStatus")).to_contain_text("Extracted from Lean elaboration",timeout=60000)
            select_typed_edit(element_shadow_page,exact_type="∀ (x : Nat), P x")
            element_shadow_page.locator("#chainEditor summary").click()
            element_shadow_page.locator("#chainFormat").select_option("natural")
            element_shadow_page.locator("#chainText").fill("""take x : $Nat$ satisfying $P(x)$
$P(x)$ | hall x""")
            element_shadow_page.locator("#compileChain").click()
            expect(element_shadow_page.locator("#patchTerm")).to_have_value(__import__("re").compile(r"intro x[\s\S]*exact hall x"))
            element_shadow_page.locator("#checkPatch").click()
            expect(element_shadow_page.locator("#applyPatch")).to_be_enabled(timeout=120000)
            element_shadow_page.once("dialog",lambda d:d.accept())
            element_shadow_page.locator("#applyPatch").click()
            element_shadow_page.locator("#check").click()
            expect(element_shadow_page.locator("#verifyState")).to_have_text("Lean passed",timeout=120000)
            element_shadow_page.close()

            # A result computed for an older editor revision must not replace the
            # current revision's unchecked status.
            stale_page=browser.new_page(viewport={"width":1440,"height":900})
            stale_page.on("pageerror",lambda error:errors.append(str(error)))
            stale_page.add_init_script("""(() => {
              const nativeFetch=window.fetch.bind(window);
              window.__pendingChecks=[];
              window.fetch=(input,init)=>{
                const requestUrl=typeof input==='string'?input:input.url;
                if(requestUrl.endsWith('/api/check')) {
                  const pending={signal:init?.signal};
                  return new Promise(resolve=>{
                    pending.resolve=resolve;
                    window.__pendingChecks.push(pending);
                  });
                }
                return nativeFetch(input,init);
              };
              window.__finishCheck=(index,status,output)=>{
                window.__pendingChecks[index].resolve(new Response(
                  JSON.stringify({status,output}),
                  {status:200,headers:{'content-type':'application/json'}}
                ));
              };
            })();""")
            stale_page.goto(url)
            stale_page.locator("#check").click()
            stale_page.wait_for_function("window.__pendingChecks?.length === 1")
            stale_source=stale_page.locator("#lean").input_value()
            revised_source=stale_source.replace("exact hqr hq","exact hqr (hpq hp)")
            assert revised_source!=stale_source
            stale_page.locator("#lean").fill(revised_source)
            expect(stale_page.locator("#leanDirty")).to_have_text("Edited")
            expect(stale_page.locator("#verifyState")).to_have_text("Not checked")
            assert stale_page.evaluate("window.__pendingChecks[0].signal?.aborted") is True
            expect(stale_page.locator("#check")).to_be_enabled()
            stale_page.locator("#fromLean").click()
            expect(stale_page.locator("#leanDirty")).to_have_text("Synced")
            expect(stale_page.locator("#proseDirty")).to_have_text("Synced")
            stale_page.locator("#check").click()
            stale_page.wait_for_function("window.__pendingChecks?.length === 2")
            expect(stale_page.locator("#verifyState")).to_have_text("Checking…")
            stale_page.evaluate("window.__finishCheck(0,'passed','STALE REVISION RESULT')")
            expect(stale_page.locator("#verifyState")).to_have_text("Checking…")
            expect(stale_page.locator("#output")).to_have_text("Running Lean…")
            expect(stale_page.locator("#check")).to_be_disabled()
            stale_page.evaluate("window.__finishCheck(1,'passed','CURRENT REVISION RESULT')")
            expect(stale_page.locator("#verifyState")).to_have_text("Lean passed")
            expect(stale_page.locator("#output")).to_have_text("CURRENT REVISION RESULT")
            expect(stale_page.locator("#output")).not_to_contain_text("STALE REVISION RESULT")
            expect(stale_page.locator("#check")).to_be_enabled()
            stale_page.close()

            # Both editors changed since the same baseline. Synchronization
            # must expose a conflict and keep both drafts available, including
            # after the workspace is reloaded.
            conflict_page=browser.new_page(viewport={"width":1440,"height":900})
            conflict_page.on("pageerror",lambda error:errors.append(str(error)))
            conflict_page.goto(url)
            conflict_page.locator("#auto").uncheck()
            conflict_base_lean=conflict_page.locator("#lean").input_value()
            conflict_page.locator('[data-view="prose"]').click()
            conflict_base_prose=conflict_page.locator("#prose").input_value()
            lean_draft=conflict_base_lean+"\n-- preserved Lean-side draft\n"
            prose_draft=conflict_base_prose+"\n\nPreserved natural-language-side draft"
            conflict_page.locator("#lean").fill(lean_draft)
            conflict_page.locator("#prose").fill(prose_draft)
            expect(conflict_page.locator("#leanDirty")).to_have_text("Edited")
            expect(conflict_page.locator("#proseDirty")).to_have_text("Edited")
            conflict_page.locator("#fromLean").click()
            expect(conflict_page.locator("#notice")).to_contain_text("Both sides changed")
            assert conflict_page.locator("#lean").input_value()==lean_draft
            assert conflict_page.locator("#prose").input_value()==prose_draft
            conflict_page.locator("#fromProse").click()
            expect(conflict_page.locator("#notice")).to_contain_text("Both sides changed")
            assert conflict_page.locator("#lean").input_value()==lean_draft
            assert conflict_page.locator("#prose").input_value()==prose_draft
            expect(conflict_page.locator("#leanDirty")).to_have_text("Edited")
            expect(conflict_page.locator("#proseDirty")).to_have_text("Edited")
            conflict_page.reload()
            conflict_page.locator('[data-view="prose"]').click()
            expect(conflict_page.locator("#lean")).to_have_value(lean_draft)
            expect(conflict_page.locator("#prose")).to_have_value(prose_draft)
            expect(conflict_page.locator("#leanDirty")).to_have_text("Edited")
            expect(conflict_page.locator("#proseDirty")).to_have_text("Edited")
            expect(conflict_page.locator("#notice")).to_contain_text("Restored unsynchronized Lean drafts")
            expect(conflict_page.locator("#notice")).to_contain_text("Mathematical document text is separately preserved")
            conflict_page.close()

            assert not errors, errors
            browser.close()
        print("Browser smoke test passed")
    finally:
        server.terminate()
