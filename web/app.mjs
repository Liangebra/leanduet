import {connectFileWorkspace,deterministicExport} from './file-workspace.mjs';
import {parseLean,renderLean,renderProse,planSync,sameStatement,stepSentence,sentenceFragment,EXAMPLES} from './core.mjs';
import {replaceStep,snapshot,restore,lineRange} from './workspace.mjs';
import {emptyExploration,addObject,updateObject,referencedObjects,explorationMarkdown} from './exploration.mjs';
import {authoredNarrative} from './narratives.mjs';
import {narrate,outlinePaths} from './typed-narrative.mjs';
import {witnessTerm} from './dependent-edit.mjs';
import {conceptLabels,parseRuleIntent} from './rule-intent.mjs';
import {validateJudgment} from './semantic-ir.mjs';
import {recoverExpressionFormulaFromEnvironment,checkExpressionRealization} from './expression-realizations.mjs';
import {parseRuleIntentCandidates,planConceptCandidates,resolveCheckedConcept} from './typed-concept.mjs';
import {reconstructProofIR} from './recursive-proof-ir.mjs';
import {proofDeclarationName,recoverProofCitation,checkProofCitation} from './proof-route-realizations.mjs';
import {compileFormula} from './math-formula.mjs';
import {compileChain,compileFormulaSequence} from './proof-chain.mjs';
import {createDraftSession} from './natural-draft.mjs';
import {reconcileDraftIdentity,migrateDraftChoices} from './draft-identity.mjs';
import {factsFromScope} from './context-grammar.mjs';
import {languagePacks,registerPack,customPacks,phrase} from './languages.mjs';
import {positionAt,completionEdit} from './completion.mjs';
import {interpretations,rankInterpretations,mergeInterpretations} from './interpretations.mjs';
import {wordingFor,putWording,reattachWording} from './wording.mjs';
import {indexProof} from './proof-index.mjs';
import {mountEditor} from './editor.mjs';
import {mountInterface} from './interface-language.mjs';
import {STARTER_DOCUMENT,renderMathDocument} from './math-document.mjs';
import {analyzeMathDocument,parseDiscoursePassage,parseObjectConstructionRequest,parseWitnessDiscourse,parseIntroDiscourse} from './math-discourse.mjs';
import {compileMathDocument,nativeDraftPlan,nativeDraftResult} from './document-compiler.mjs';
import {alignProofTrace} from './proof-trace-alignment.mjs';
import {indexLeanProject,findDeclarationRange} from './lean-project.mjs';
const $=id=>document.getElementById(id),lean=$('lean'),prose=$('prose'),notes=$('prompt');
const local=(location.hostname==='127.0.0.1'||location.hostname==='localhost')&&!new URLSearchParams(location.search).has('demo');
const staticProofs=new Map();let staticToolchain='';
let lastTacticTrace=null;
const ui=mountInterface(()=>{if(!local)showStaticNarrative();if(lastTacticTrace)renderTacticTrace(lastTacticTrace);});
const refreshEditor=mountEditor();
const KEY='leanduet.workspace.v1',THEME='leanduet.theme';
let typedRoot=null, proofIndex=null, patchNode=null, patchCandidate=null;
let lastTypedSource=null,lastTypedProfile=null,lastTypedTree=null,saveTimer;
let liveTimer,interpretTimer,interpretVersion=0,interpretBusy=false,typedBusy=false;
let checkGeneration=0,checkController=null;
let exploration=emptyExploration(),wording=[];
let foldedPaths=new Set();
const draftChoices=new Map();let draftChoiceVersion=0,draftIdentity=null;
const draftSession=createDraftSession(),offlineSession=createDraftSession();
function clearDraftChoices(){draftChoices.clear();draftIdentity=null;draftChoiceVersion++;}
let ir,base,rev=0,notesRev=0,candidate=null,narrative=null,timer,selected=null,name='proof',exampleIndex=null,view='reading';
let mathFormulaSelection=null,updatingMathFormula=false,mathFormalizationGeneration=0,mathFormalizationSourceSnapshot='',mathFormalizationResult=null,mathFormalizationLoadedResult=null;
let projectIndex=null,projectDeclarationsByName=new Map(),projectOrigin=null,projectActive=false,projectSelection=null,projectGeneration=0,projectExtracted=null,projectSourceTrace=null;
const clean=()=>lean.value===base.lean&&prose.value===base.prose;
const state=(id,label,kind='')=>{$(id).textContent=label;$(id).dataset.state=kind;};
function notice(s,error=false){$('notice').textContent=s;$('notice').classList.toggle('error',error);}
let fileWorkspace=null;
function persist(){clearTimeout(saveTimer);if(fileWorkspace?.activePath())return;try{localStorage.setItem(KEY,JSON.stringify(snapshot(base,{lean:lean.value,prose:prose.value},notes.value,name,exploration,wording,$('mathDocument').value,!!mathFormalizationLoadedResult)));state('saveState','Saved locally','pass');}catch{state('saveState','Not saved','dirty');}}
function persistSoon(){clearTimeout(saveTimer);saveTimer=setTimeout(persist,160);}
window.addEventListener('pagehide',()=>{if(base)persist();});
function invalidate({retainReading=false}={}){rev++;if(checkController){checkGeneration++;checkController.abort();checkController=null;$('check').disabled=false;}clearTimeout(liveTimer);clearTimeout(interpretTimer);interpretVersion++;lastTacticTrace=null;$('tacticTrace').replaceChildren();$('traceStatus').textContent=ui.t('Run an explicit capture to inspect this revision.');typedRoot=null;proofIndex=null;foldedPaths.clear();patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;$('applyPatch').disabled=true;$('patchPreview').textContent='';if(retainReading){$('typedNarrative').classList.add('staleReading');$('typedTree').classList.add('staleReading');}else{$('typedNarrative').replaceChildren();$('typedTree').replaceChildren();$('typedNarrative').classList.remove('staleReading');$('typedTree').classList.remove('staleReading');}$('informathOutput').textContent='';$('typedStatus').textContent='Proof changed or not inspected. Run extraction for this revision.';candidate=null;narrative=null;$('accept').disabled=true;$('useNarrative').disabled=true;$('proposal').textContent='No proposal yet.';$('output').textContent='Run the local checker to see diagnostics for this revision.';state('verifyState','Not checked');if(!local){state('verifyState','Local server required');$('output').textContent='Browser-only demo. Run python server.py locally for verification.';}}
function dirty(){state('leanDirty',lean.value===base.lean?'Synced':'Edited',lean.value===base.lean?'':'dirty');state('proseDirty',prose.value===base.prose?'Synced':'Edited',prose.value===base.prose?'':'dirty');gutter();if(!local)showStaticNarrative();}
function gutter(){refreshEditor();$('gutter').textContent=lean.value.split('\n').map((_,i)=>i+1).join('\n');$('gutter').scrollTop=lean.scrollTop;$('cursor').textContent='Ln '+(lean.value.slice(0,lean.selectionStart).split('\n').length);}
function element(tag,txt,cls){const e=document.createElement(tag);if(txt!==undefined)e.textContent=txt;if(cls)e.className=cls;return e;}
function renderMathDiscourse(analysis){
  const list=$('mathDiscourseCandidates'),summary=$('mathDiscourseSummary');list.replaceChildren();
  const {nodes}=analysis,limit=160;
  summary.textContent=`识别 ${nodes.length} 个论述片段、${analysis.summary.cueCount} 个表层线索、${analysis.summary.formulaCount} 个公式候选；${analysis.summary.unresolvedObligations} 项数学义务未解决。Lean 代码生成：0 · 验证：未运行。 / ${nodes.length} discourse spans, ${analysis.summary.cueCount} surface cues, ${analysis.summary.formulaCount} formula candidates; ${analysis.summary.unresolvedObligations} unresolved mathematical obligations. Lean generated: 0; verification: not run.`;
  for(const node of nodes.slice(0,limit)){
    const item=element('li',undefined,'mathDiscourseCandidate');
    const jump=element('button',node.label,'mathDiscourseJump');jump.type='button';
    jump.title=node.sourceRange.start+':'+node.sourceRange.end;
    jump.onclick=()=>{const source=$('mathDocument');source.focus();source.setSelectionRange(node.sourceRange.start,node.sourceRange.end);};
    item.append(jump,element('span',node.text,'mathDiscourseText'));
    if(node.acts.length){
      const cues=element('small',node.acts.map(act=>act.kind==='theorem_reference'||act.kind==='definition_reference'?`${act.marker} → ${act.query||'未解析'}`:act.marker).join(' · '),'mathDiscourseCues');item.append(cues);
    }
    for(const formula of node.formulas){
      const status=formula.status==='expression_candidate'?'公式语法候选，尚未定型':formula.status==='presentation_only'?'仅支持公式显示':'当前公式解析器不支持';
      item.append(element('small',`LaTeX：${formula.latex} · ${status}`,'mathDiscourseFormula'));
      if(formula.leanCandidate)item.append(element('small',`Lean 表达式候选（未定型，不写入右侧代码）：${formula.leanCandidate} / untyped expression candidate; not inserted into Lean source`,'mathDiscourseLeanCandidate'));
    }
    if(node.obligations.length)item.append(element('small','待解决：'+node.obligations.join('；'),'mathDiscourseObligation'));
    list.append(item);
  }
  if(nodes.length>limit)list.append(element('li',`为保持编辑流畅，仅显示前 ${limit} 个片段；完整源文仍保留。 / Showing the first ${limit} spans; the full document remains intact.`,'hint'));
  if(!nodes.length)list.append(element('li','输入普通中文数学叙述或 Markdown 证明后，这里会显示可定位的结构候选。 / Candidate structure will appear here as you type.','hint'));
}
function refreshMathDocument(){try{renderMathDocument($('mathPreview'),$('mathDocument').value,selectMathFormula,path=>{
    if(!fileWorkspace?.openRelative(path))notice('Open a file from a connected workspace to follow local paths.',true);
  });const formulas=$('mathPreview').querySelectorAll('[data-formula]').length,analysis=analyzeMathDocument($('mathDocument').value);renderMathDiscourse(analysis);$('mathDocumentStatus').textContent=formulas+' formula'+(formulas===1?'':'s')+' · Not checked';if(mathFormalizationResult&&!$('formalizeMathDocument').disabled)renderMathFormalization(mathFormalizationResult);}
  catch(error){$('mathPreview').replaceChildren();$('mathDiscourseCandidates').replaceChildren();$('mathDiscourseSummary').textContent='结构候选不可用：'+error.message;$('mathDocumentStatus').textContent='Document preview could not be refreshed: '+error.message;}}
function selectMathFormula(range){mathFormulaSelection=range;$('mathFormulaEditor').hidden=false;$('mathFormulaSource').value=range.source;$('mathDocument').focus();$('mathDocument').setSelectionRange(range.start,range.end);$('mathFormulaSource').focus();}
function editMathFormula(value){if(!mathFormulaSelection||$('mathDocument').readOnly)return;const range=mathFormulaSelection,source=$('mathDocument').value,replacement=range.open+value+range.close;$('mathDocument').value=source.slice(0,range.start)+replacement+source.slice(range.end);mathFormulaSelection={...range,end:range.start+replacement.length,contentStart:range.start+range.open.length,contentEnd:range.start+range.open.length+value.length,source:value};updatingMathFormula=true;$('mathDocument').dispatchEvent(new Event('input'));updatingMathFormula=false;}
function setMathDocumentMode(mode){$('mathDocumentWorkspace').dataset.mode=mode;for(const [id,value] of [['documentSourceMode','source'],['documentSplitMode','split'],['documentPreviewMode','preview']])$(id).setAttribute('aria-pressed',String(mode===value));}
function setMathDocumentStatus(){refreshMathDocument();state('saveState','Edited','dirty');persistSoon();}
function initMathDocument(){if(!$('mathDocument').value)$('mathDocument').value=STARTER_DOCUMENT;refreshMathDocument();setMathDocumentMode('source');}
function compactMathDiscourse(analysis){return {format:analysis.format,version:analysis.version,nodes:analysis.nodes.map(node=>({kind:node.kind,text:node.text,sourceRange:node.sourceRange,acts:node.acts.map(act=>({kind:act.kind,marker:act.marker,query:act.query,interpretations:act.interpretations})),formulas:node.formulas.map(formula=>({latex:formula.latex,leanCandidate:formula.leanCandidate,status:formula.status}))}))};}
function selectMathSourceSpan(span){if(!span)return;setView('document');setMathDocumentMode('source');const field=$('mathDocument');field.focus();field.setSelectionRange(span.start,span.end);}
function applyMathFormalizationCandidate(){if(/\.lean$/i.test(fileWorkspace?.activePath()||'')){notice('Open the Markdown counterpart for editing before loading its generated Lean.',true);return;}lean.readOnly=false;const result=mathFormalizationResult;if(!result?.readyToLoad)return;if($('mathDocument').value!==mathFormalizationSourceSnapshot){$('mathFormalizationStatus').textContent='文档已修改；此 Lean 候选对应较早版本，请重新生成。 / The document changed; regenerate before loading.';return;}mathFormalizationLoadedResult=result;result.appliedToEditor=true;const mountedPath=fileWorkspace?.activePath();if(mountedPath)$('codeFilename').textContent=mountedPath.replace(/\.[^.]+$/u,'.lean')+' (candidate)';lean.value=result.candidateSource;lean.dispatchEvent(new Event('input',{bubbles:true}));$('applyMathFormalization').hidden=true;state('verifyState',result.origin==='deterministic'?'Not checked · deterministic candidate':'Not checked · AI candidate');$('output').textContent='Unverified source loaded. Review it, then click Check in Lean; generation did not execute this code.';notice('Unverified Lean candidate loaded. Review the source before running Lean.');renderMathFormalization(result);}
function renderMathFormalization(result){
  mathFormalizationResult=result;$('mathFormalizationResults').hidden=false;$('mathFormalizationResults').open=true;
  const verification=result.verification||{},screening=result.screening||{};
  const sourceCurrent=$('mathDocument').value===mathFormalizationSourceSnapshot,loaded=result===mathFormalizationLoadedResult,codeCurrent=loaded&&lean.value===result.candidateSource;
  const statusLabels={not_checked:'Lean 尚未运行。生成过程没有执行候选代码。',no_candidate:'当前无法可靠转换为 Lean 候选。',rejected:`候选被静态筛除：${screening.reason||'包含占位符或自声明公理。'}`,passed:'Lean 接受该候选。传递公理见 Lean 面板诊断；中文忠实度仍未验证。',passed_with_axioms:'Lean 接受该候选，但依赖传递公理；详见 Lean 面板诊断。',passed_with_sorryAx:'Lean 接受该代码，但传递依赖含 sorryAx，证明仍未完成。',failed:'Lean 未能编译候选；诊断保留在 Lean 面板。',audit_failed:'Lean 编译结果可用，但传递公理审计未完成。'};
  const lead=result.nativeDraft&&verification.status==='not_checked'&&result.readyToLoad?'已在原生上下文检查证明项，导出文本尚未独立编译。':screening.status==='no_candidate'?statusLabels.no_candidate:screening.status==='rejected'?statusLabels.rejected:(statusLabels[verification.status]||verification.status||'未验证');
  let status=(result.nativeDraft?'原生语义求解 · 未调用 AI。 ':result.origin==='deterministic'?'确定性转译 · 未调用 AI。 ':'AI 辅助候选 · ')+`${lead} `;
  status+=result.completeSourceCoverage?'原文片段均有对应结构候选。':result.allSourceSpansAccounted?'所有数学原文片段均已对应到候选或明确未解决项，但转换尚不完整。':'有未解决或未覆盖的原文片段，转换结果不完整。';
  if(screening.status==='no_candidate')status+=' 数学内容已逐段列为未解决项；左侧原文和右侧 Lean 均保持原样。';
  else if(loaded&&!codeCurrent)status+=' 右侧 Lean 已人工修改；原候选的代码位置映射失效。可直接检查当前 Lean 版本并重新审计公理，不能据此确认原文忠实度。';
  else if(loaded){if(verification.status==='not_checked')status+=' 候选已载入右侧，但尚未通过 Lean 检查；中文与 Lean 的语义忠实度仍需数学审阅。';else status+=' 候选已载入右侧；请结合 Lean 编译状态和传递公理清单阅读。中文语义忠实度仍未验证。';}
  else if(result.readyToLoad)status+=' 右侧原有 Lean 内容未改动；复核后可显式载入候选，再点“Check in Lean”。';
  else status+=' 右侧原有 Lean 内容未改动；候选和静态筛查结果留在下方。';
  if(!sourceCurrent)status='左侧原文已修改；旧候选及来源映射已过期。请重新生成。 / Source changed; regenerate to restore the links. '+status;
  $('mathFormalizationStatus').textContent=status;$('mathFormalizationDiagnostics').textContent=screening.status==='no_candidate'?(screening.reason||'No Lean code was generated; the source remains unchanged.'):(verification.status!=='not_checked'?(verification.output||screening.reason||'(no Lean diagnostics)'):(screening.reason||'Lean was not run during generation. Use Check in Lean after reviewing and loading the candidate.'));$('mathFormalizationCandidate').textContent=screening.status==='no_candidate'?'（没有生成可加载的 Lean 代码；原文未修改。）':(result.candidateSource||'');
  const sourceNodes=new Map((result.sourceNodes||[]).map(node=>[node.id,node]));
  const steps=$('mathFormalizationSteps');steps.replaceChildren();
  for(const [index,step] of (result.steps||[]).entries()){
    const item=element('li',undefined,'mathFormalizationStep');item.append(element('strong',`${index+1}. ${step.role} · ${result.nativeDraft?'native typed judgment':result.origin==='deterministic'?'deterministic graph':'model interpretation'}; source fidelity not checked`));item.append(element('span',step.mathematicalExplanation));
    const links=element('div',undefined,'mathFormalizationLinks');
    for(const id of step.sourceNodeIds||[]){const node=sourceNodes.get(id);if(!node)continue;const excerpt=node.text.length>44?node.text.slice(0,44)+'…':node.text;const jump=element('button',`原文：${excerpt}`);jump.type='button';jump.disabled=!sourceCurrent;jump.onclick=()=>{if(result===mathFormalizationResult&&$('mathDocument').value===mathFormalizationSourceSnapshot)selectMathSourceSpan(node.sourceRange);};links.append(jump);}
    const range=step.leanRange;if(range&&sourceCurrent&&codeCurrent){const codeJump=element('button','Lean 候选代码 · 跳转');codeJump.type='button';codeJump.onclick=()=>{if(result===mathFormalizationLoadedResult&&lean.value===result.candidateSource&&$('mathDocument').value===mathFormalizationSourceSnapshot)selectProjectTraceRange(range);};links.append(codeJump);}
    item.append(links);steps.append(item);
  }
  if(!(result.steps||[]).length&&screening.status==='no_candidate')steps.append(element('li','没有可加载的 Lean 证明步骤。原文保留在左侧，未解决内容见下方。','mathFormalizationWarning'));
  const unresolved=$('mathFormalizationUnresolved');unresolved.replaceChildren();
  for(const item of result.unresolved||[]){const node=sourceNodes.get(item.sourceNodeId);const row=element('div',undefined,'mathFormalizationStep mathFormalizationWarning');row.append(element('span',item.reason));if(node){const jump=element('button',`查看未解决原文：${node.text.slice(0,52)}`);jump.type='button';jump.disabled=!sourceCurrent;jump.onclick=()=>{if(result===mathFormalizationResult&&$('mathDocument').value===mathFormalizationSourceSnapshot)selectMathSourceSpan(node.sourceRange);};row.append(jump);}unresolved.append(row);}
  for(const row of result.alternatives||[]){
    const item=element('li',undefined,'mathFormalizationStep');
    const lineLabel=result.absoluteProofLines?'文档':'证明';
    item.append(element('span',lineLabel+'第 '+row.line+' 行 · '+row.wording));
    const links=element('div',undefined,'mathFormalizationLinks');
    for(const alternative of row.candidates){
      const choice=element('button',alternative.term+(alternative.type?' : '+alternative.type:''),'mathProofChoice');
      choice.type='button';choice.disabled=!sourceCurrent;
      choice.setAttribute('aria-pressed',String(alternative.id===row.selected));
      choice.onclick=()=>{
        if(result!==mathFormalizationResult||$('mathDocument').value!==mathFormalizationSourceSnapshot)return;
        const selections=new Map([...result.choices].filter(([line])=>line<row.line));
        selections.set(row.line,alternative.id);
        renderMathFormalization(compileMathDocument(mathFormalizationSourceSnapshot,selections));
      };
      links.append(choice);
    }
    item.append(links);steps.append(item);
  }
  if(result.nativeOccurrences){
    const view=result.nativeOccurrences,item=element('li',undefined,'mathFormalizationStep');
    const detail=element('details');detail.className='nativeDraftOccurrences';
    detail.append(element('summary',view.status==='projected'?'共享证明结构 · '+view.nodes+' 个证明出现 / Shared proof occurrences':'原生证明已检查，递归结构暂不可用 / Projection unavailable'));
    if(view.status==='projected'){
      detail.append(element('small','依赖上下文槽位：'+(view.dependencies.map(d=>d.display+' #'+d.slot).join(', ')||'—')));
      const list=element('ol');
      for(const occurrence of view.steps){
        const row=element('li');
        row.append(element('strong',occurrence.path+' · '+occurrence.kind));
        row.append(element('div',occurrence.term+' : '+occurrence.type));
        list.append(row);
      }
      detail.append(list);
      detail.append(element('small','这些是原生证明项的出现位置，并非逐句中文原文映射。'));
    }
    item.append(detail);steps.append(item);
  }
  for(const alternative of result.nativeAlternatives||[]){
    const choice=element('button',alternative.term+' : '+alternative.type,'mathProofChoice');
    choice.type='button';choice.disabled=!sourceCurrent||loaded;
    choice.setAttribute('aria-pressed',String(alternative.index===result.nativeSelected));
    choice.onclick=()=>{if(result!==mathFormalizationResult||$('mathDocument').value!==mathFormalizationSourceSnapshot)return;
      renderMathFormalization(nativeDraftResult(mathFormalizationSourceSnapshot,result.nativePlan,result.nativeEvidence,alternative.index));};
    const item=element('li',undefined,'mathFormalizationStep');item.append(choice);steps.append(item);
  }
  $('applyMathFormalization').hidden=!(sourceCurrent&&result.readyToLoad&&!loaded);
}
async function compileDocumentLocally(){
  const source=$('mathDocument').value;
  const generation=++mathFormalizationGeneration;$('formalizeMathDocument').disabled=!local;
  const plan=local?nativeDraftPlan(source):null;
  if(!plan){
    try{const result=compileMathDocument(source);mathFormalizationSourceSnapshot=source;renderMathFormalization(result);}
    catch(error){notice(error.message,true);}
    return;
  }
  mathFormalizationResult=null;
  $('applyMathFormalization').hidden=true;$('mathFormalizationResults').hidden=false;$('mathFormalizationResults').open=true;
  for(const id of ['mathFormalizationSteps','mathFormalizationUnresolved'])$(id).replaceChildren();
  for(const id of ['mathFormalizationDiagnostics','mathFormalizationCandidate'])$(id).textContent='';
  $('mathFormalizationStatus').textContent='在原生类型化上下文中检查论述；未调用 AI。';
  try{
    const checked=await api('draft-discourse',{plan});
    if(generation!==mathFormalizationGeneration||source!==$('mathDocument').value)return;
    mathFormalizationSourceSnapshot=source;renderMathFormalization(nativeDraftResult(source,plan,checked));
  }catch(error){
    if(generation!==mathFormalizationGeneration||source!==$('mathDocument').value)return;
    mathFormalizationSourceSnapshot=source;
    const result=nativeDraftResult(source,plan,{schema:1,format:'leanduet.draft-discourse',candidates:[],branch:{steps:[]}});
    result.screening.reason=error.message;result.unresolved[0].reason=error.message;renderMathFormalization(result);
  }
}
async function formalizeMathDocument(){
  if(!local){notice('启动本地 python server.py；Tychonoff 等 Mathlib 定理还需要以 Mathlib 项目作为 Lean 环境。',true);return;}
  const source=$('mathDocument').value;if(!source.trim()){notice('先在左侧输入普通数学证明原文。',true);$('mathDocument').focus();return;}
  if(new TextEncoder().encode(source).length>32*1024){notice('单次转换最多支持 32 KiB 原文；请分成较小文档。',true);return;}
  if(!confirm('将把当前整篇数学文档、自动识别的论述片段以及 Lean 工具链和依赖版本提示（不含项目路径或源码）发送给本地配置的 AI 服务。结果会标出原文范围，但生成过程不会运行 Lean；请先复核代码，再单独选择是否执行 Lean 检查。Lean 不会验证中文解释忠实度。继续吗？'))return;
  let analysis;try{analysis=analyzeMathDocument(source);}catch(error){notice(error.message,true);return;}
  const generation=++mathFormalizationGeneration,button=$('formalizeMathDocument');button.disabled=true;$('applyMathFormalization').hidden=true;$('mathFormalizationResults').hidden=false;$('mathFormalizationResults').open=true;$('mathFormalizationStatus').textContent='正在分析当前原文并请求带来源映射的 Lean 候选；成功部分与未解决项会分别显示……';
  try{
    const result=await api('math-formalize',{source,discourse:compactMathDiscourse(analysis)});
    if(generation!==mathFormalizationGeneration||source!==$('mathDocument').value)return;
    if(result.schema!==1||!Array.isArray(result.steps)||!Array.isArray(result.sourceNodes)||typeof result.allSourceSpansAccounted!=='boolean'||!result.verification||!result.screening)throw Error('Formalization backend returned an incomplete review record.');
    mathFormalizationSourceSnapshot=source;renderMathFormalization(result);
  }catch(error){if(generation===mathFormalizationGeneration){if(mathFormalizationResult&&mathFormalizationSourceSnapshot===$('mathDocument').value)renderMathFormalization(mathFormalizationResult);else $('applyMathFormalization').hidden=true;$('mathFormalizationStatus').textContent=`转换暂不可用；左侧原文和右侧 Lean 均已保留。 / Formalization failed; both editors were preserved. ${error.message}`;}}
  finally{if(generation===mathFormalizationGeneration)button.disabled=false;}
}
const resolutionLabels={
 'candidate-unverified':'Candidate generated · Lean not checked',
 'depends-on-open':'Depends on an open obligation',
 'open-obligation':'Open proof obligation',
 'needs-context':'Needs more context',
 'needs-type-annotation':'Needs an explicit element type',
 'incompatible-type':'Element type conflicts with the known carrier',
 'ambiguous-context':'A local object name is ambiguous',
 'needs-choice':'A candidate is available · choose how to proceed',
 'ambiguous':'Multiple supported interpretations remain',
 'budget-exhausted':'Candidate search budget exhausted',
 'incompatible-choice':'Current choice no longer fits',
 'incompatible-constraints':'Draft constraints conflict',
 'no-supported-match':'No match in the supported rule set',
 'unsupported':'Wording or rule is not supported',
 'incompatible-target':'Does not match the current goal'
};
function appendResolutionStatus(parent,row){
 const status=row.resolutionStatus||'open-obligation';
 parent.dataset.resolutionStatus=status;
 parent.append(element('small',ui.t(resolutionLabels[status]||status),'resolutionStatus'));
}
function formula(parent,source){
  // Conservative offline token rendering. Unknown syntax is kept as source.
  if(!source||!/^[\p{L}\p{N}\s_=:→∧∨¬↔∀∃()'+*≤≥<>∘∈∉⊆∪∩-]+$/u.test(source)){parent.append(element('code',source));return;}
  const ns='http://www.w3.org/1998/Math/MathML',m=document.createElementNS(ns,'math');
  m.setAttribute('aria-label',source);
  let previousEnd=0,previousWasName=false;
  for(const match of source.matchAll(/\p{L}[\p{L}\p{N}_]*|\p{N}+|[^\s]/gu)){
    const token=match[0],start=match.index;
    const isName=/^\p{L}/u.test(token);
    if(previousWasName&&/[\p{L}\p{N}]/u.test(token)&&/\s/u.test(source.slice(previousEnd,start))){
      const gap=document.createElementNS(ns,'mspace');gap.setAttribute('width','0.25em');m.append(gap);
    }
    const tag=isName?'mi':/^\p{N}/u.test(token)?'mn':'mo',child=document.createElementNS(ns,tag);
    child.textContent=token;m.append(child);previousEnd=start+token.length;previousWasName=isName;
  }parent.append(m);
}
function appendNarrative(parent,parts){for(const part of parts){if(typeof part==='string')parent.append(document.createTextNode(part));else formula(parent,part.math);}}
function describe(n){
  const labels={intro:'Introduce',exact:'Conclude using',have:'Establish',apply:'Apply',rw:'Rewrite using',simp:'Simplify',show:'Show',refine:'Refine using',change:'Change the goal to',cases:'Split into cases on',induction:'Proceed by induction on',opaque:'Formal step'};
  return labels[n.kind]||n.label;
}
function setView(next){if(projectActive&&next!=='project'&&!(next==='typed'&&projectExtracted)){notice('Extract this imported declaration first, or close the project reader to return to the proof workspace.',true);return;}view=next;document.body.classList.toggle('document-first',next==='document');if(next==='notes')refreshStage();for(const key of ['reading','document','project','prose','typed','notes']){$(key==='document'?'mathDocumentView':key+'View').hidden=key!==view;}document.querySelectorAll('[data-view]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.view===view)));}
function selection(id,locate=false){
  if(!clean()){notice('Synchronize edits before navigating or editing a step.',true);return;}
  const n=ir.nodes.find(x=>x.id===id&&x.kind!=='blank');if(!n)return;
  selected=n.id;$('stepEditor').hidden=true;
  $('inspectName').textContent='Line '+n.leanLine+' · '+describe(n);$('inspectCode').textContent=n.lean;
  $('inspectParent').textContent=n.parent?'Nested under '+n.parent:'Top-level proof step';$('editStep').disabled=false;
  document.querySelectorAll('[data-node]').forEach(b=>{b.classList.toggle('selected',b.dataset.node===id);b.classList.toggle('active',b.dataset.node===id);});
  if(locate&&document.body.classList.contains('focus-reading'))return;
  if(locate){const [start,end]=lineRange(lean.value,n.leanLine);lean.focus();lean.setSelectionRange(start,end);lean.scrollTop=Math.max(0,(n.leanLine-3)*24);gutter();}
}
function resetStepInput(){
  const n=ir.nodes.find(x=>x.id===selected);if(!n)return;
  const guided=$('stepMode').value==='guided';
  $('stepInput').value=guided?stepSentence(n):n.lean;
  $('stepHelp').textContent=guided?'Try: Introduce hp · Establish hq : Q := hpq hp · Conclude using hqr hq. Use Lean step for opaque fragments.':'Edit one Lean source line. The theorem and surrounding lines are preserved.';
}
function startEdit(){if(!selected||!clean()){notice('Select a synchronized proof step first.',true);return;}const n=ir.nodes.find(x=>x.id===selected);setView('reading');$('stepLabel').textContent='Edit line '+n.leanLine+' · '+describe(n);$('stepMode').value='guided';resetStepInput();$('stepEditor').hidden=false;$('stepInput').focus();}
function reading(){
  const title=/^(?:theorem|lemma)\s+(\S+)/.exec(ir.header)?.[1]||'Proof';
  $('theoremName').textContent=title.replaceAll('_',' ');$('docname').textContent=name;$('codeFilename').textContent=title+'.lean';$('theoremMeta').textContent=ir.nodes.filter(n=>n.kind!=='blank').length+' proof steps · '+(ir.prelude.filter(x=>x.startsWith('import ')).length)+' imports';
  const h=$('statement');h.replaceChildren();const statement=ir.header.replace(/^(?:theorem|lemma)\s+\S+\s*/,'').replace(/\s*:= by$/,'');const authored=authoredNarrative(renderLean(ir),$('typedLanguage').value);if(authored)appendNarrative(h,authored.statement);else formula(h,statement);$('narrativeStatus').textContent=authored?'Authored example · alignment not formally certified':'Structural view · not a mathematical narrative';
  const box=$('reading'),outline=$('outline');box.replaceChildren();outline.replaceChildren();$('stepCount').textContent=ir.nodes.filter(n=>n.kind!=='blank').length;
  for(const n of ir.nodes){if(n.kind==='blank')continue;const b=element('button',undefined,'step');b.dataset.node=n.id;b.style.marginLeft=Math.min(n.indent-2,8)*5+'px';b.style.width='calc(100% - '+Math.min(n.indent-2,8)*5+'px)';b.append(element('span',String(n.leanLine),'line'));const content=element('span',undefined,'steptext');if(authored?.steps[n.leanLine])appendNarrative(content,authored.steps[n.leanLine]);else{content.append(document.createTextNode(describe(n)+(n.argument===null?'':' ')));if(n.argument!==null)formula(content,n.argument);}b.append(content);b.onclick=()=>selection(n.id,true);b.ondblclick=()=>{selection(n.id);startEdit();};box.append(b);
    const item=element('button',n.leanLine+'  '+n.lean,'outlineItem');item.dataset.node=n.id;item.style.paddingLeft=(10+Math.min(n.indent-2,8)*4)+'px';item.onclick=()=>{setView('reading');selection(n.id,true);};outline.append(item);}
  selected=null;$('stepEditor').hidden=true;$('editStep').disabled=true;$('inspectName').textContent='No step selected';$('inspectCode').textContent='';$('inspectParent').textContent='—';
  refreshAuthoredReading();
}
function install(next,{save=true}={}){fileWorkspace?.detach();document.body.classList.remove('file-editor');lean.readOnly=!!projectActive;$('mathDocument').readOnly=false;clearTimeout(timer);mathFormalizationLoadedResult=null;mathFormalizationResult=null;mathFormalizationSourceSnapshot='';mathFormalizationGeneration++;$('formalizeMathDocument').disabled=!local;$('mathFormalizationResults').hidden=true;ir=next;const l=renderLean(ir),p=renderProse(ir);if(lean.value!==l)lean.value=l;if(prose.value!==p)prose.value=p;base={lean:l,prose:p};invalidate({retainReading:$('liveNarrative').checked});dirty();reading();notice('Representations synchronized. Lean verification and narrative review are separate.');if(save)persist();scheduleTypedReading();}
function sync(side){clearTimeout(timer);if(mathFormalizationLoadedResult){notice('This is an independently editable formalization candidate. Check Lean directly, or start a new proof workspace before controlled-language synchronization.',true);return;}try{install(planSync(base,lean.value,prose.value,side).ir);}catch(e){notice(e.message,true);persist();}}
for(const [el,side] of [[lean,'lean'],[prose,'prose']])el.addEventListener('input',()=>{if(el===lean&&mathFormalizationLoadedResult){const loaded=mathFormalizationLoadedResult;loaded.verification={status:'not_checked',output:'Current Lean revision has not been checked.',axioms:[],axiomsByDeclaration:{}};if(loaded===mathFormalizationResult)renderMathFormalization(loaded);}clearTimeout(timer);invalidate({retainReading:true});$('stepEditor').hidden=true;$('editStep').disabled=true;dirty();notice('Unsynchronized edits · both drafts are retained.');persistSoon();if($('auto').checked&&!mathFormalizationLoadedResult)timer=setTimeout(()=>sync(side),450);});
$('mathDocument').addEventListener('input',()=>{if(!updatingMathFormula){mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;$('mathFormulaSource').value='';}const pending=local&&$('formalizeMathDocument').disabled;mathFormalizationGeneration++;$('formalizeMathDocument').disabled=!local;if(pending)$('mathFormalizationStatus').textContent='原文在转换过程中发生了修改；较早请求的结果将丢弃，当前原文仍已保留。 / Source changed during formalization; the stale response will be discarded.';setMathDocumentStatus();});
$('mathFormulaSource').addEventListener('input',()=>editMathFormula($('mathFormulaSource').value));
$('mathDocument').addEventListener('keydown',event=>{
  const field=$('mathDocument'),start=field.selectionStart,end=field.selectionEnd;
  if(field.readOnly)return;
  if((event.ctrlKey||event.metaKey)&&event.shiftKey&&event.key.toLowerCase()==='m'){event.preventDefault();const insertion='$$\n\n$$';field.setRangeText(insertion,start,end,'end');field.setSelectionRange(start+3,start+3);field.dispatchEvent(new Event('input'));return;}
  if(event.key==='Tab'){event.preventDefault();field.setRangeText('  ',start,end,'end');field.dispatchEvent(new Event('input'));return;}
  if(event.key==='Enter'&&start===end){const line=field.value.slice(0,start).split('\n').at(-1),indent=/^\s*/.exec(line)?.[0]||'';if(indent){event.preventDefault();field.setRangeText('\n'+indent,start,end,'end');field.dispatchEvent(new Event('input'));}}
});
$('documentSourceMode').onclick=()=>setMathDocumentMode('source');$('documentSplitMode').onclick=()=>setMathDocumentMode('split');$('documentPreviewMode').onclick=()=>setMathDocumentMode('preview');
$('editorTools').onclick=()=>{const active=document.body.classList.toggle('show-editor-tools');$('editorTools').setAttribute('aria-pressed',String(active));};
$('compileMathDocument').onclick=async()=>{
  if(lean.readOnly){notice('The Lean editor is read-only. Open an editable document first.',true);return;}
  const source=$('mathDocument').value;
  if(!source.trim()){notice('Write some mathematics first.',true);return;}
  if(lean.value!==base.lean&&lean.value.trim()&&!confirm('Replace the current Lean draft with the new candidate?'))return;
  const match=/^\$\$([\s\S]+?)\$\$|^\$([^$\n]+)\$/.exec(source.trim());
  if(match){
    try{
      const compiled=compileFormula((match[1]??match[2]).trim());
      mathFormalizationResult=null;$('mathFormalizationResults').hidden=true;
      mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
      lean.value='-- Expression candidate; supply context for unresolved names.\n#check '+compiled.lean+'\n';
      lean.dispatchEvent(new Event('input',{bubbles:true}));
      $('codeFilename').textContent='expression.lean';
      state('verifyState','Not checked');
      notice('Expression candidate · context and Lean check may be required.');
      return;
    }catch(error){notice('Formula not supported: '+error.message,true);return;}
  }
  await compileDocumentLocally();
  if(source!==$('mathDocument').value)return;
  if(mathFormalizationResult?.readyToLoad&&mathFormalizationSourceSnapshot===source){
    applyMathFormalizationCandidate();
    if(mathFormalizationResult===mathFormalizationLoadedResult){
      $('mathFormalizationResults').open=false;
      notice('Lean candidate loaded · not checked.');
    }
  }else notice('No complete Lean candidate. See conversion details; existing code is unchanged.',true);
};$('formalizeMathDocument').onclick=formalizeMathDocument;$('applyMathFormalization').onclick=applyMathFormalizationCandidate;
$('downloadMathDocument').onclick=()=>download($('mathDocument').value,(name.replace(/\.[^.]+$/,'')||'proof')+'.md','text/markdown;charset=utf-8');
notes.addEventListener('input',()=>{notesRev++;candidate=null;narrative=null;$('accept').disabled=true;$('useNarrative').disabled=true;$('proposal').textContent='Notes changed. Request a new proposal.';$('exploreStatus').textContent='Exploration edited independently of the proof.';refreshStage();persist();});
for(const evt of ['click','keyup','scroll','select'])lean.addEventListener(evt,gutter);
function cursorLink(){
  if(!clean()||document.activeElement!==lean)return;
  const line=lean.value.slice(0,lean.selectionStart).split('\n').length;
  const node=ir.nodes.find(n=>n.leanLine===line&&n.kind!=='blank');
  if(node&&node.id!==selected)selection(node.id,false);
}
for(const evt of ['click','keyup'])lean.addEventListener(evt,cursorLink);
$('focusMode').onclick=()=>{const active=$('focusMode').getAttribute('aria-pressed')!=='true';$('focusMode').setAttribute('aria-pressed',String(active));$('focusMode').textContent=active?'Show Lean':'Focus reading';document.body.classList.toggle('focus-reading',active);setView('reading');};
$('newDoc').onclick=()=>{if(!mayReplace())return;fileWorkspace?.detach();name='Untitled math document';notes.value='';exploration=emptyExploration();wording=[];$('mathDocument').value='';mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;drawExploration();install(parseLean('theorem my_theorem : True := by\n  ?_\n'));refreshMathDocument();setView('document');$('mathDocument').focus();};
$('stepInput').addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();$('applyStep').click();}if(e.key==='Escape')$('cancelStep').click();});
$('fromLean').onclick=()=>view==='document'?convertLeanToMarkdown():sync('lean');$('fromProse').onclick=()=>sync('prose');
document.querySelectorAll('[data-view]').forEach(b=>b.onclick=()=>{if(b.dataset.view==='project'&&!projectActive){$('projectDirectory').click();return;}setView(b.dataset.view);});
$('editStep').onclick=startEdit;$('cancelStep').onclick=()=>{$('stepEditor').hidden=true;};
$('stepMode').onchange=resetStepInput;
$('applyStep').onclick=()=>{if(!clean()){notice('Synchronize changes first.',true);return;}try{const fragment=$('stepMode').value==='guided'?sentenceFragment($('stepInput').value):$('stepInput').value;const id=selected;install(replaceStep(lean.value,id,fragment));selection(id);}catch(e){notice(e.message,true);}};
for(const [id,el,key] of [['revertLean',lean,'lean'],['revertProse',prose,'prose']])$(id).onclick=()=>{if(fileWorkspace?.activePath()&&el===lean&&mathFormalizationLoadedResult?.rawFile){if(!lean.readOnly)$('workspaceReload').click();return;}clearTimeout(timer);if(el.value!==base[key]&&!confirm('Discard unsynchronized changes on this side?'))return;el.value=base[key];if(el===lean&&mathFormalizationLoadedResult){if(!mathFormalizationLoadedResult.rawFile)mathFormalizationLoadedResult=null;if(mathFormalizationResult){mathFormalizationResult.verification={status:'not_checked',output:'The generated code was reverted.',axioms:[],axiomsByDeclaration:{}};renderMathFormalization(mathFormalizationResult);}}invalidate();dirty();persist();notice('Reverted this side.');};
$('adopt').onclick=()=>{try{const next=parseLean(lean.value);if(!confirm('Adopt this Lean source as a new baseline? This replaces the controlled-text draft. Export your workspace first if needed.'))return;install(next);}catch(e){notice(e.message,true);}};
function mayReplace(){const hasMathDraft=$('mathDocument').value.trim()&&$('mathDocument').value!==STARTER_DOCUMENT;const blankDocument=name==='Untitled math document'&&!hasMathDraft;return (!hasMathDraft&&clean()&&!notes.value&&!exploration.items.length&&!wording.length&&(authoredNarrative(base.lean)!==null||blankDocument))||confirm('Replace current workspace? Export it first to preserve the math document and both Lean drafts.');}
EXAMPLES.forEach((e,i)=>{const b=element('button',e.name,'example');b.onclick=()=>{if(!mayReplace())return;name=e.name;notes.value='';exploration=emptyExploration();wording=[];drawExploration();exampleIndex=i;install(parseLean(e.source));document.querySelectorAll('.example').forEach((x,j)=>x.classList.toggle('active',j===i));};$('examples').append(b);});
function loadWorkspace(data){const r=restore(data);fileWorkspace?.detach();name=r.name;notes.value=r.notes;exploration=r.exploration;wording=r.wording;$('mathDocument').value=r.mathDocument??STARTER_DOCUMENT;mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;drawExploration();install(r.ir,{save:false});lean.value=r.drafts.lean;prose.value=r.drafts.prose;if(r.independentLean){mathFormalizationLoadedResult={candidateSource:null,declarations:[],verification:{status:'not_checked'}};state('verifyState','Not checked · restored Lean draft');}refreshMathDocument();dirty();if(r.independentLean)notice('Restored independently editable Lean draft. Check the current code directly; old evidence links are not restored.');else if(!clean())notice('Restored unsynchronized Lean drafts. Mathematical document text is separately preserved.');persist();}
function projectRoleLabel(row){return row.role==='theorem'?'定理或引理 Theorem or lemma':row.role==='assumption'?'公理 / 假设 Axiom / assumption':'定义 Definition';}
function renderProjectMetadata(){
  const target=$('projectMetadata');target.replaceChildren();
  const add=(label,value)=>{const item=element('span',undefined,'projectMetaItem');item.append(element('strong',label),document.createTextNode(value));target.append(item);};
  add('Lean 工具链 Lean toolchain',projectIndex.metadata.toolchain||'not found');add('Lake 配置 Lake config',projectIndex.metadata.lakefile||'not found');
  add('Lean 文件 Lean files',String(projectIndex.summary.leanFiles));add('声明 Declarations',String(projectIndex.summary.declarations));
  add('公理 / 常量 Axioms / constants',String(projectIndex.summary.assumptions));add('显式 sorry/admit Visible sorry/admit',String(projectIndex.summary.visibleIncomplete));
  if(projectIndex.metadata.dependencies.length){const deps=projectIndex.metadata.dependencies.slice(0,6).map(item=>item.name).join(', ');add('Lake 依赖 Lake dependencies',deps+(projectIndex.metadata.dependencies.length>6?' …':''));}
  if(projectIndex.metadata.manifestWarning)target.append(element('small',projectIndex.metadata.manifestWarning,'projectWarning'));
}
function renderProjectNavigation(){
  if(!projectIndex)return;const query=$('projectFilter').value.trim().toLowerCase(),fileTarget=$('projectFiles'),declTarget=$('projectDeclarations');fileTarget.replaceChildren();declTarget.replaceChildren();
  const matchingPaths=new Set(projectIndex.tree.filter(item=>item.type==='file'&&(!query||item.path.toLowerCase().includes(query))).map(item=>item.path));
  for(const filePath of [...matchingPaths]){let prefix='';for(const part of filePath.split('/').slice(0,-1)){prefix=prefix?prefix+'/'+part:part;matchingPaths.add(prefix);}}
  for(const item of projectIndex.tree){const isMatch=matchingPaths.has(item.path);if(!isMatch)continue;const button=element('button',item.name,item.type==='file'?'projectFile':'projectDirectoryRow');button.style.paddingLeft=(8+item.depth*12)+'px';button.title=item.path;if(item.path===projectSelection?.path)button.classList.add('selected');if(item.type==='file')button.onclick=()=>{clearProjectExtraction();projectSelection={path:item.path};$('projectDeclarationDetail').replaceChildren();renderProjectNavigation();loadProjectFile(item.path);};fileTarget.append(button);}
  const rows=projectIndex.declarations.filter(row=>!query||`${row.qualifiedName} ${row.path} ${row.kind}`.toLowerCase().includes(query));
  $('projectDeclarationCount').textContent=`${rows.length} found${rows.length>200?' · first 200 shown':''}`;
  for(const row of rows.slice(0,200)){const button=element('button',undefined,'projectDeclaration');button.append(element('span',row.qualifiedName,'projectDeclarationName'),element('small',`${row.path}:${row.line} · ${projectRoleLabel(row)}${row.incomplete?' · sorry/admit':''}`));if(projectSelection?.declaration===row)button.classList.add('selected');button.onclick=()=>{projectSelection={path:row.path,declaration:row};renderProjectNavigation();showProjectDeclaration(row);loadProjectFile(row.path,row);};declTarget.append(button);}
  if(!rows.length)declTarget.append(element('p',query?'没有匹配的声明。请调整搜索，或打开一个源码文件。 / No matching declarations.':'未索引到具名 Lean 声明。 / No named Lean declarations were indexed.','hint'));
}
function showProjectDeclaration(row){
  clearProjectExtraction();const target=$('projectDeclarationDetail');target.replaceChildren();const title=element('strong',row.qualifiedName,'projectDetailName');target.append(title,element('span',`${row.kind} · ${row.path}:${row.line}`,'projectDetailMeta'));
  let explanation;if(row.role==='assumption')explanation='该声明使用 Lean 关键字 '+row.kind+'。索引将它标记为假设；尚未检查后续声明是否依赖它。 / Declared with '+row.kind+'; its downstream dependencies were not checked.';else if(row.incomplete)explanation='该声明源码中含可见的 sorry/admit 标记，因此当前源码存在未完成证明义务。 / A visible sorry/admit token occurs in this declaration.';else if(row.role==='theorem')explanation='源码声明了定理或引理。LeanDuet 尚未 elaboration 该项目、检查依赖链或重建传统中文证明。 / The project, dependency chain, and Chinese proof narrative have not been checked or reconstructed.';else explanation='这是源码层面的定义；其定义体、依赖与占位符尚未经过 elaboration 或检查。 / The definition body and dependencies have not been elaborated or checked.';
  target.append(element('p',explanation,'projectDetailStatus'));
  if(row.incomplete)target.append(element('span','Unfinished proof marker found in the declaration source.','projectWarning'));
  if(row.role==='theorem'){
    const extract=element('button','提取 Lean 实际证明结构 Extract elaborated proof structure','primary');extract.type='button';
    if(!local)extract.title='Run the local server with --project /path/to/the/same/project';
    extract.onclick=()=>extractProjectDeclaration(row,extract);target.append(extract);
    const readLocally=element('button','结构化中文阅读 · 无 AI / Read structurally in Chinese','primary');readLocally.type='button';
    readLocally.onclick=async()=>{
      if(!local){$('projectProgress').textContent='Start the local LeanDuet server with this project.';return;}
      const generation=projectGeneration;
      readLocally.disabled=true;
      try{
        if(projectExtracted?.row!==row)await extractProjectDeclaration(row,extract);
        if(generation!==projectGeneration||projectExtracted?.row!==row)return;
        $('typedLanguage').value='zh';
        showProjectTypedNarrative();
        setView('typed');
        if(!projectSourceTrace)await traceProjectDeclaration(row,readLocally);
      }finally{readLocally.disabled=false;}
    };
    target.append(readLocally);
    const readChinese=element('button','阅读中文证明 Read Chinese proof');readChinese.type='button';
    readChinese.title='Optional AI narrative; sends selected proof evidence to a configured provider after consent. / 可选 AI 辅助叙述';
    readChinese.onclick=async()=>{
      if(!local){$('projectProgress').textContent='Start the local LeanDuet server with this project and an AI provider.';return;}
      if(!confirm('将只把当前所选定理的源码片段、Lean 证明项、InfoTree 目标观察和公理清单发送给本地配置的 AI 服务。不会发送项目其他文件。AI 中文叙事未经形式化验证，继续吗？'))return;
      const generation=projectGeneration;readChinese.disabled=true;
      try{
        if(projectExtracted?.row!==row)await extractProjectDeclaration(row,extract);
        if(generation!==projectGeneration||projectSelection?.declaration!==row||projectExtracted?.row!==row)return;
        setView('typed');
        $('typedLanguage').value='zh';showProjectTypedNarrative();
        await draftProjectNarrative({consented:true});
      }finally{readChinese.disabled=false;}
    };target.append(readChinese);
    const trace=element('button','追踪原文件证明步骤 Trace source proof steps');trace.type='button';
    if(!local)trace.title='Run the local server with --project /path/to/the/same/project';
    trace.onclick=()=>traceProjectDeclaration(row,trace);target.append(trace);
    const tracePanel=element('div',undefined,'projectTracePanel');tracePanel.id='projectTracePanel';tracePanel.hidden=true;target.append(tracePanel);
    if(!local)target.append(element('small','需本地 Lean/Lake 后端，并用 --project 指向与浏览器所选目录相同的项目。 / Requires the local Lean/Lake backend configured for this same folder.','hint'));
  }
}
function clearProjectExtraction(){projectExtracted=null;projectSourceTrace=null;$('typedNarrative').replaceChildren();$('typedTree').replaceChildren();document.body.classList.remove('project-proof-open');$('projectProofBack').hidden=true;if(view==='typed')setView('project');}
async function extractProjectDeclaration(row,button){
  if(!local){$('projectProgress').textContent='Start python server.py --project /path/to/the/same/project, then reopen this folder.';return;}
  const file=projectIndex?.filesByPath.get(row.path);if(!file){$('projectProgress').textContent='The selected source file is no longer available. Reopen the project folder.';return;}
  if(!crypto?.subtle){$('projectProgress').textContent='Secure SHA-256 is unavailable in this browser; the source match cannot be verified.';return;}
  const generation=projectGeneration;button.disabled=true;$('projectProgress').textContent='Lake is building this module and its dependencies; Lean will then extract the imported proof term…';
  try{
    const digest=await crypto.subtle.digest('SHA-256',await file.arrayBuffer());
    const sha256=Array.from(new Uint8Array(digest),byte=>byte.toString(16).padStart(2,'0')).join('');
    const result=await api('project-extract',{path:row.path,declaration:row.qualifiedName,sha256});
    if(generation!==projectGeneration||projectSelection?.declaration!==row)return;
    if(!result.tree||!Array.isArray(result.axioms))throw Error('The backend returned no proof tree or transitive axiom audit.');
    projectExtracted={row,result,narrative:null};typedRoot=result.tree;proofIndex=indexProof(typedRoot);foldedPaths.clear();patchNode=null;$('typedTree').replaceChildren();$('typedNarrative').replaceChildren();$('theoremName').textContent=row.qualifiedName;$('theoremMeta').textContent=`${row.kind} · ${row.path}:${row.line} · imported declaration`;
    document.body.classList.add('project-proof-open');$('projectProofBack').hidden=false;
    $('projectProofBack').onclick=()=>setView('project');
    showTypedNarrative();renderTyped(result.tree,$('typedTree'));
    if(projectSourceTrace){const tracePanel=$('projectTracePanel');if(tracePanel)renderProjectSourceTrace(row,projectSourceTrace,tracePanel);}
    const state=result.proofStatus==='contains_sorryAx'?'UNFINISHED: transitive sorryAx detected':'Lean elaborated; transitive axioms listed below';
    $('typedStatus').textContent=`${state}. The generated reading comes from the actual imported theorem value; it is not the author's tactic-by-tactic narrative.`;
    $('projectProgress').textContent=`Lean extracted ${row.qualifiedName}; ${result.axioms.length} transitive axiom(s) reported. Source mapping is at declaration level only.`;
    setView('typed');
  }catch(error){if(generation===projectGeneration)$('projectProgress').textContent=error.message;}
  finally{button.disabled=false;}
}
function utf8ByteToUtf16(source,target){let bytes=0,units=0;for(const point of source){if(bytes>=target)return units;const code=point.codePointAt(0),width=code<=0x7f?1:code<=0x7ff?2:point.length===1?3:4;if(bytes+width>target)return units;bytes+=width;units+=point.length;}return units;}
function selectProjectTraceRange(range){if(!range)return;const start=utf8ByteToUtf16(lean.value,range.startByte),end=utf8ByteToUtf16(lean.value,range.endByte);lean.focus();lean.setSelectionRange(start,end);const before=lean.value.slice(0,start),line=before.split('\n').length;lean.scrollTop=Math.max(0,(line-3)*23);gutter();}
function renderProjectSourceTrace(row,result,panel){
  panel.replaceChildren();panel.hidden=false;
  const alignment=projectExtracted?alignProofTrace(projectExtracted.result.tree,result.tactics):null;
  const incomplete=result.proofStatus==='contains_sorryAx';
  panel.append(element('strong',incomplete?'含未完成证明义务 · sorryAx detected':'Lean 已重新 elaboration 所选源码 · source re-elaborated',incomplete?'projectWarning':''));
  panel.append(element('small',`记录 ${result.tacticObservationCount??result.tactics.length} 个 tactic 观察；依赖公理：${(result.axioms||[]).join(', ')||'无'}。这些记录来自 Lean InfoTree，不等同于数学叙述。`,'projectTraceMeta'));
  if(alignment){
    panel.append(element('small',`证明项对应候选：${alignment.summary.unique} 个唯一候选、${alignment.summary.ambiguous} 处有歧义、${alignment.summary.withoutEvidence} 处无共享证据。候选仅用于导航，不是经过认证的数学步骤对齐。`,'projectTraceMeta'));
  }else{
    panel.append(element('small','先提取该定理的实际证明结构，才能比较源码观察与证明项。 / Extract the elaborated proof structure to show shared-reference correspondence candidates.','projectTraceMeta'));
  }
  if(!result.tactics.length){panel.append(element('p','Lean 没有为此声明记录 tactic 节点；该证明可能使用项式写法。可用上方的 elaborated proof structure 阅读实际证明项。','hint'));return;}
  const list=element('div',undefined,'projectTraceList');
  for(const [index,tactic] of result.tactics.entries()){
    const range=tactic.sourceRange,position=range?`${range.start.line}:${range.start.column+1}`:'no source range';
    const item=element('details',undefined,'projectTraceItem');
    const summary=element('summary',undefined,'projectTraceSummary');summary.append(element('span',`${index+1}. ${position}`),element('code',(tactic.syntax||'Lean tactic').trim().slice(0,180)));item.append(summary);
    const body=element('div',undefined,'projectTraceBody');
    for(const [label,goals] of [['Before',tactic.goalsBefore||[]],['After',tactic.goalsAfter||[]]]){
      if(!goals.length)continue;const section=element('div',undefined,'projectTraceGoal');section.append(element('strong',label));
      for(const goal of goals){section.append(element('code',goal.target||''));const context=(goal.localContext||[]).map(entry=>`${entry.name} : ${entry.type}`).join('\n');if(context)section.append(element('pre',context));}
      body.append(section);
    }
    const refs=[...(tactic.referencedDeclarations||[]),...(tactic.referencedLocals||[]).map(local=>local.name)];if(refs.length)body.append(element('small','引用：'+refs.join(', '),'projectTraceMeta'));
    const correspondence=alignment?.alignments[index];
    if(correspondence?.candidates.length){
      const links=element('div',undefined,'projectTraceLinks');
      for(const candidate of correspondence.candidates){
        const button=element('button',`证明项候选 ${candidate.proofPath} · ${candidate.references.join(', ')}`,'projectTraceLink');
        button.type='button';button.dataset.proofPath=candidate.proofPath;button.onclick=()=>focusProjectProofNode(candidate.proofPath);links.append(button);
      }
      body.append(links);
    }else if(alignment){
      body.append(element('small',correspondence?.status==='ambiguous_candidates'?'存在多个无法区分的证明项候选。':'没有足够的共享引用来建立对应候选。','projectTraceMeta'));
    }
    if(tactic.sourceMappingStatus==='synthetic_or_unmapped_range')body.append(element('small','此范围由插入的追踪命令产生，不能定位到原文件。','projectWarning'));
    item.append(body);item.addEventListener('toggle',()=>{if(item.open&&range)selectProjectTraceRange(range);});list.append(item);
  }
  panel.append(list);
}
function focusProjectProofNode(path){
  if(!projectExtracted)return;
  setView('typed');
  const block=Array.from($('typedTree').querySelectorAll('.typedNode')).find(node=>node.dataset.proofPath===path);
  if(!block){notice('This proof-term path is outside the displayed depth limit.',true);return;}
  for(let parent=block;parent&&parent!==$('typedTree');parent=parent.parentElement){if(parent instanceof HTMLDetailsElement)parent.open=true;}
  block.scrollIntoView({block:'center',behavior:'smooth'});block.classList.add('alignmentTarget');
  setTimeout(()=>block.classList.remove('alignmentTarget'),1800);
}
async function traceProjectDeclaration(row,button){
  if(!local){$('projectProgress').textContent='Start python server.py --project /path/to/the/same/project, then reopen this folder.';return;}
  const file=projectIndex?.filesByPath.get(row.path);if(!file){$('projectProgress').textContent='The selected source file is no longer available. Reopen the project folder.';return;}
  if(!crypto?.subtle){$('projectProgress').textContent='Secure SHA-256 is unavailable; source matching cannot be verified.';return;}
  const generation=projectGeneration;button.disabled=true;$('projectProgress').textContent='Lake is building the selected module, then Lean is re-elaborating this source file to capture InfoTree ranges…';
  try{
    const digest=await crypto.subtle.digest('SHA-256',await file.arrayBuffer());
    const sha256=Array.from(new Uint8Array(digest),byte=>byte.toString(16).padStart(2,'0')).join('');
    const result=await api('project-trace',{path:row.path,declaration:row.qualifiedName,sha256});
    if(generation!==projectGeneration||projectSelection?.declaration!==row)return;
    if(!Array.isArray(result.tactics)||!Array.isArray(result.axioms))throw Error('The backend returned an incomplete source trace.');
    projectSourceTrace=result;
    const panel=$('projectTracePanel');if(!panel)throw Error('The selected declaration panel is no longer open.');
    renderProjectSourceTrace(row,result,panel);
    if(projectExtracted?.row===row)showProjectTypedNarrative();
    $('projectProgress').textContent=`Captured ${result.tacticObservationCount??result.tactics.length} InfoTree observations for ${row.qualifiedName}; source ranges map to ${row.path}.`;
  }catch(error){if(generation===projectGeneration)$('projectProgress').textContent=error.message;}
  finally{button.disabled=false;}
}
async function loadProjectFile(path,declaration=null){
  const file=projectIndex?.filesByPath.get(path);if(!file)return;const generation=++projectGeneration;
  $('projectProgress').textContent='正在打开 '+path+'… / Opening '+path+'…';
  try{if(file.size>32*1024*1024)throw Error('Files larger than 32 MiB are indexed only by path and cannot be opened in this reader.');const source=await file.text();if(generation!==projectGeneration)return;
    if(projectSelection?.path!==path||projectSelection?.declaration!==declaration)clearProjectExtraction();projectSelection={path,declaration};lean.value=source;lean.readOnly=true;$('codeFilename').textContent=path;$('codePaneTitle').textContent='项目源码 · 只读 Project source · read only';gutter();
    if(declaration){const range=findDeclarationRange(source,declaration);lean.focus();lean.setSelectionRange(range.start,range.end);lean.scrollTop=Math.max(0,(declaration.startLine-3)*24);gutter();}
    const rows=projectIndex.imports.filter(row=>row.path===path);$('projectImports').replaceChildren();$('projectImportCount').textContent=String(rows.length);
    for(const row of rows){const button=element('button',row.resolved?`${row.module}  →  ${row.resolved}`:`${row.module}  · unresolved in selected folder`,'projectImport');if(row.resolved)button.onclick=()=>{projectSelection={path:row.resolved};$('projectDeclarationDetail').replaceChildren();renderProjectNavigation();loadProjectFile(row.resolved);};$('projectImports').append(button);}
    $('projectProgress').textContent=`已打开 ${path} · 定位第 ${declaration?.line||1} 行 · 尚未编译 / Opened ${path} · line ${declaration?.line||1} selected · not compiled`;
  }catch(error){$('projectProgress').textContent=error.message;}
}
function enterProjectReader(){
  fileWorkspace?.detach();
  if(!projectOrigin)projectOrigin={lean:lean.value,readOnly:lean.readOnly,filename:$('codeFilename').textContent,title:$('codePaneTitle').textContent,view,docname:$('docname').textContent,theoremName:$('theoremName').textContent,theoremMeta:$('theoremMeta').textContent,verify:$('verifyState').textContent,verifyKind:$('verifyState').dataset.state,output:$('output').textContent,checkDisabled:$('check').disabled,typedRoot,proofIndex,lastTypedSource,lastTypedTree,lastTypedProfile,typedStatus:$('typedStatus').textContent,foldedPaths:new Set(foldedPaths)};
  projectActive=true;projectExtracted=null;projectSourceTrace=null;projectProofBack.hidden=true;document.body.classList.remove('project-proof-open');document.body.classList.add('project-open');lean.readOnly=true;$('check').disabled=true;$('verifyState').textContent='项目未检查 Project not checked';$('verifyState').dataset.state='';$('output').textContent='浏览器项目阅读器仅索引源码，没有运行 Lake 或 Lean。 / Source indexed only; Lake and Lean were not run.';$('docname').textContent=projectIndex.rootName;$('theoremName').textContent='Lean project: '+projectIndex.rootName;$('theoremMeta').textContent=$('projectSummary').textContent;setView('project');
}
function leaveProjectReader(){
  if(!projectActive)return;projectGeneration++;projectActive=false;document.body.classList.remove('project-open','project-proof-open');const original=projectOrigin;projectOrigin=null;projectExtracted=null;projectSourceTrace=null;typedRoot=original?.typedRoot??null;proofIndex=original?.proofIndex??null;lastTypedSource=original?.lastTypedSource??null;lastTypedTree=original?.lastTypedTree??null;lastTypedProfile=original?.lastTypedProfile??null;foldedPaths=new Set(original?.foldedPaths||[]);projectProofBack.hidden=true;lean.value=original?.lean??lean.value;lean.readOnly=original?.readOnly??false;$('codeFilename').textContent=original?.filename||'proof.lean';$('codePaneTitle').textContent=original?.title||'Lean 4 source';$('docname').textContent=original?.docname||name;$('theoremName').textContent=original?.theoremName||'Proof';$('theoremMeta').textContent=original?.theoremMeta||'';$('check').disabled=original?.checkDisabled??false;$('verifyState').textContent=original?.verify||'Not checked';$('verifyState').dataset.state=original?.verifyKind||'';$('output').textContent=original?.output||'Run the local checker to see diagnostics for this revision.';projectIndex=null;projectDeclarationsByName=new Map();projectSelection=null;$('projectName').textContent='No project open';$('projectSummary').textContent='Choose a Lean project folder to index its source files, declarations and Lake metadata.';$('projectFilter').value='';$('projectFiles').replaceChildren();$('projectDeclarations').replaceChildren();$('projectImports').replaceChildren();gutter();dirty();setView(original?.view||'reading');if(original?.view==='typed'){ $('typedTree').replaceChildren();if(typedRoot)renderTyped(typedRoot,$('typedTree'));showTypedNarrative();$('typedStatus').textContent=original?.typedStatus||'Proof changed or not inspected.'; }notice('已返回此前的证明工作区。 / Returned to the previous proof workspace.');
}
$('openProject').onclick=()=>$('projectDirectory').click();
$('projectDirectory').onchange=async()=>{const files=Array.from($('projectDirectory').files||[]);if(!files.length)return;const generation=++projectGeneration;$('projectProgress').textContent='正在读取项目元数据并索引 Lean 声明… / Reading project metadata and indexing Lean declarations…';try{const next=await indexLeanProject(files,{onProgress:event=>{$('projectProgress').textContent=`索引 ${event.scanned}/${event.total} 个 Lean 文件 · ${event.path} / Indexing ${event.scanned}/${event.total} Lean files`;}});if(generation!==projectGeneration)return;projectIndex=next;projectDeclarationsByName=new Map(next.declarations.map(row=>[row.qualifiedName,row]));$('projectName').textContent=next.rootName;$('projectSummary').textContent=`已索引 ${next.summary.leanFiles} 个 Lean 文件、${next.summary.declarations} 个声明、${Math.round(next.summary.sourceBytes/1048576)} MiB 源码；未运行项目构建。 / Indexed ${next.summary.leanFiles} Lean files, ${next.summary.declarations} declarations, ${Math.round(next.summary.sourceBytes/1048576)} MiB; no build run.`;$('projectFilter').value='';renderProjectMetadata();renderProjectNavigation();enterProjectReader();const first=next.leanPaths[0];if(first)await loadProjectFile(first);else $('projectProgress').textContent='No .lean files were found.';notice('项目源码已在浏览器本地索引；声明与证明状态未经 Lean 检查。 / Project source indexed locally; declarations and proofs are not Lean-checked.');}catch(error){$('projectProgress').textContent=error.message;notice(error.message,true);}finally{$('projectDirectory').value='';}};
$('projectFilter').addEventListener('input',renderProjectNavigation);$('closeProject').onclick=leaveProjectReader;
$('open').onclick=()=>$('file').click();
$('openMarkdown').onclick=()=>$('markdownFile').click();
$('openLean').onclick=()=>$('leanFile').click();
function markdownReading(source){
  const authored=authoredNarrative(source,$('typedLanguage').value);
  const parts=xs=>xs.map(x=>typeof x==='string'?x:'
for(const id of ['file','markdownFile','leanFile'])$(id).onchange=async()=>{
  const input=$(id);
  try{
    const f=input.files[0];if(!f||!mayReplace())return;
    if(f.size>1024*1024)throw Error('File exceeds 1 MiB.');
    const source=await f.text();
    if(/\.json$/i.test(f.name)){loadWorkspace(JSON.parse(source));setView('document');}
    else if(/\.(md|markdown)$/i.test(f.name)){if(source.length>262144)throw Error('Math document exceeds 256 KiB.');openEditableFile(f.name,source);notice('Markdown opened. Convert to Lean when ready.');}
    else if(/\.lean$/i.test(f.name)){openEditableFile(f.name,source);notice('Lean opened with a Markdown reading. Local Lean is required for full proof extraction.');}
    else throw Error('Choose a .lean, .md or .json file.');
  }catch(error){notice(error.message,true);}finally{input.value='';}
};
function openEditableFile(path,source,{mounted=false,pair=null}={}){
  fileWorkspace?.detach();
  if(projectActive)leaveProjectReader();
  const leanFile=/\.lean$/i.test(path);
  name=path;
  notes.value='';exploration=emptyExploration();wording=[];
  mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;
  $('mathDocument').value=leanFile?(pair?.content??(mounted?'':markdownReading(source))):source;
  drawExploration();
  install(parseLean('theorem file_placeholder : True := by\n  ?_\n'),{save:false});
  document.body.classList.add('file-editor');
  $('mathDocument').readOnly=mounted&&leanFile;
  lean.value=leanFile?source:(pair?.content||'');
  lean.readOnly=mounted&&!leanFile&&!!pair;
  if(leanFile){
    mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
    $('codeFilename').textContent=path;
  }else{
    $('codeFilename').textContent=pair?.path||path.replace(/\.[^.]+$/u,'.lean');
    if(pair)mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
  }
  $('theoremName').textContent=path;
  $('theoremMeta').textContent='';
  $('docname').textContent=path;
  state('saveState',mounted?'Connected file':'Local draft');
  state('verifyState',local?'Not checked':'Local server required');
  $('output').textContent='Run the Lean checker for this revision.';
  refreshMathDocument();
  dirty();
  setView('document');
  setMathDocumentMode('source');
  if(mounted)notice('');
  else persist();
}

function download(content,filename,type){const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([content],{type}));a.download=filename;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);}
$('download').onclick=()=>download(lean.value,'proof.lean','text/plain');
$('saveDoc').onclick=()=>download(JSON.stringify(snapshot(base,{lean:lean.value,prose:prose.value},notes.value,name,exploration,wording,$('mathDocument').value,!!mathFormalizationLoadedResult),null,2),'proof.leanduet.json','application/json');
$('exportNotes').onclick=()=>download(notes.value+(exploration.items.length?'\n\n## Working objects (unverified)\n\n'+explorationMarkdown(exploration):''),'exploration.md','text/markdown;charset=utf-8');
function drawExploration(){
  const target=$('exploreObjects');target.replaceChildren();
  for(const item of exploration.items){
    const detail=document.createElement('details');detail.className='exploreObject';
    const summary=document.createElement('summary');
    const title=()=>{const current=exploration.items.find(x=>x.id===item.id);summary.textContent='#'+item.id+' '+(current.label||'(untitled)')+' · '+current.state+' · unverified';};
    title();detail.append(summary);
    const refs=element('p','','hint');
    const showRefs=()=>{const current=exploration.items.find(x=>x.id===item.id);refs.textContent=referencedObjects(exploration,current).map(r=>'#'+r.id+(r.present?'':' (not recorded)')).join(', ');};
    function edit(key,value){try{exploration=updateObject(exploration,item.id,{[key]:value});title();showRefs();persist();}catch(e){$('objectStatus').textContent=e.message;}}
    function field(label,key,multi,max){
      const wrapper=document.createElement('label');wrapper.className='objectField';wrapper.append(document.createTextNode(label));
      const input=document.createElement(multi?'textarea':'input');input.value=item[key];input.maxLength=max;input.spellcheck=false;input.setAttribute('aria-label','#'+item.id+' '+label);input.oninput=()=>edit(key,input.value);wrapper.append(input);detail.append(wrapper);
    }
    field('Name or notation','label',false,256);
    field('Expression / provisional definition','expression',true,12000);
    field('Why it might work or fail','comment',true,12000);
    field('Related objects (free text, e.g. #1, #3)','links',false,1000);
    showRefs();detail.append(refs);
    const label=element('label','Research status (your assessment)','objectField'),select=document.createElement('select');
    for(const status of ['idea','working','doubtful','discarded']){const option=element('option',status);option.value=status;select.append(option);}
    select.value=item.state;select.setAttribute('aria-label','#'+item.id+' Research status');select.onchange=()=>edit('state',select.value);label.append(select);detail.append(label);
    const row=element('div',undefined,'panelactions exploreActions');
    const copy=element('button','Append to notes');copy.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);appendNotes(explorationMarkdown({schema:1,next:exploration.next,items:[current]}));};
    const alternative=element('button','Try an alternative');alternative.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);newObject({label:current.label,expression:current.expression,links:'#'+item.id,comment:'Alternative to #'+item.id});};
    const stage=element('button','Try as goal');stage.onclick=()=>{
      const current=exploration.items.find(x=>x.id===item.id);
      stageExplorationFormula(current.expression,'objectStatus');
    };
    row.append(copy,alternative,stage);detail.append(row);target.append(detail);
  }
}
function newObject(initial={}){
  try{exploration=addObject(exploration,initial);drawExploration();const last=$('exploreObjects').lastElementChild;if(last){last.open=true;last.querySelector('input').focus();}persist();$('objectStatus').textContent='Working object recorded. No mathematical validity is implied.';}
  catch(e){$('objectStatus').textContent=e.message;}
}
$('addObject').onclick=()=>newObject();
$('captureObject').onclick=()=>newObject({expression:notes.value.slice(notes.selectionStart,notes.selectionEnd)});
drawExploration();
let offlineTerm=null;
function refreshOffline(){
 const out=$('offlineResult');out.replaceChildren();offlineTerm=null;$('saveDraftFragment').disabled=true;
 try{
   const scope=$('offlineScope').value.trim().split(/\s+/).filter(Boolean);
   if(scope.length>128||scope.some(s=>!/^[A-Za-z_][A-Za-z0-9_']{0,63}$/.test(s)))throw Error('Enter up to 128 simple Lean context names.');
   const r=offlineSession.evaluate($('offlineDraft').value,scope);
   for(const row of r.rows){
     const p=element('div',undefined,'ruleResult');p.append(element('small','Line '+row.line+' · '+row.status+(row.proofStatus?' · '+row.proofStatus:'')),element('span',row.raw));appendResolutionStatus(p,row);
     if(row.reason)p.append(element('small',row.reason));out.append(p);
   }
   if(r.term){offlineTerm=r.term;out.append(element('p','Candidate fragment · not checked','hint'),element('pre',r.term));$('saveDraftFragment').disabled=false;}
 }catch(e){out.append(element('p',e.message));}
}
$('offlineDraft').oninput=refreshOffline;$('offlineScope').oninput=refreshOffline;
$('copyNotesToDraft').onclick=()=>{const selected=notes.value.slice(notes.selectionStart,notes.selectionEnd);$('offlineDraft').value=(selected||notes.value).slice(0,12000);refreshOffline();};
$('saveDraftFragment').onclick=()=>{if(offlineTerm)download(offlineTerm+'\n','candidate-fragment.lean','text/plain;charset=utf-8');};
function refreshStage(){
  $('stageFormula').disabled=!(patchNode&&typedRoot&&clean()&&patchNode.kind!=='witness'&&notes.selectionStart!==notes.selectionEnd);
}
for(const evt of ['select','keyup','mouseup','focus'])notes.addEventListener(evt,refreshStage);
function appendNotes(text){
  const separator=notes.value&&!notes.value.endsWith('\n\n')?(notes.value.endsWith('\n')?'\n':'\n\n'):'';
  notes.value+=separator+text;
  notes.dispatchEvent(new Event('input'));
}
$('noteGoal').onclick=()=>{
  if(!patchNode||!typedRoot||!clean())return;
  const n=patchNode;
  const context=(n.scope||[]).map(d=>d.name+' : '+d.type).join('\n');
  appendNotes('### Goal snapshot — unverified notes\n\n'+
    'Source: '+name+' · '+n.path+'\n\n'+(context?'Context:\n'+context+'\n\n':'')+
    'Goal:\n'+n.type+'\n\nIdeas:\n');
  setView('notes');notes.focus();notes.setSelectionRange(notes.value.length,notes.value.length);
};
$('stageFormula').onclick=()=>stageExplorationFormula(notes.value.slice(notes.selectionStart,notes.selectionEnd),'exploreStatus');
function stageExplorationFormula(raw,statusId){
  if(!patchNode||!typedRoot||!clean()||patchNode.kind==='witness'){
    $(statusId).textContent='Select a typed proof goal first. Your working expression is retained.';return;
  }
  const selected=raw.trim();
  try{
    if(!((selected.startsWith('$')&&selected.endsWith('$'))||(selected.startsWith('\\(')&&selected.endsWith('\\)'))||(selected.startsWith('\\[')&&selected.endsWith('\\]'))))throw Error('Select one delimited LaTeX formula, not the entire argument.');
    compileFormula(selected);
    $('formulaGoal').value=selected;$('formulaGoal').dispatchEvent(new Event('input'));
    $('ruleStatus').textContent='Staged from exploration. Find typed proofs to check the goal in Lean.';
    $(statusId).textContent='Formula staged; working objects, notes and Lean source are unchanged.';
    setView('typed');$('formulaGoal').focus();
  }catch(e){$(statusId).textContent='Not staged: '+e.message+' Your exploration is unchanged.';}
}
let completionVersion=0;
function hideCompletion(){completionVersion++;$('completionPanel').hidden=true;}
$('closeCompletion').onclick=hideCompletion;
lean.addEventListener('input',hideCompletion);
lean.addEventListener('keydown',e=>{
  if(e.ctrlKey&&e.code==='Space'&&local){e.preventDefault();$('completeLean').click();}
  if(e.key==='Escape')hideCompletion();
});
$('completeLean').onclick=async()=>{
  if(!local||lean.readOnly)return;
  if(lean.selectionStart!==lean.selectionEnd){notice('Place the cursor at a single completion position.',true);return;}
  const source=lean.value,cursor=lean.selectionStart,version=++completionVersion;
  $('completionPanel').hidden=false;$('completionItems').replaceChildren();$('completionStatus').textContent='Requesting native Lean language-server completion…';
  try{
    const r=await api('completion',{source,...positionAt(source,cursor)});
    if(version!==completionVersion||source!==lean.value)return;
    $('completionStatus').textContent=r.items.length?r.items.length+' suggestions from Lean LSP · select to insert.':'No completion suggestions at this position.';
    for(const item of r.items){
      const b=element('button',item.label,'completionItem');if(item.detail)b.title=item.detail;
      b.onclick=()=>{
        if(lean.readOnly)return;
        if(version!==completionVersion||source!==lean.value||lean.selectionStart!==cursor||lean.selectionEnd!==cursor){hideCompletion();notice('Source or cursor changed. Request completion again.',true);return;}
        try{const e=completionEdit(source,cursor,item);lean.setRangeText(e.text,e.start,e.end,'end');lean.dispatchEvent(new Event('input'));lean.focus();}
        catch(err){$('completionStatus').textContent=err.message;}
      };
      $('completionItems').append(b);
    }
  }catch(e){if(version===completionVersion)$('completionStatus').textContent=e.message;}
};
async function api(path,payload,{signal}={}){const r=await fetch('/api/'+path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload),...(signal?{signal}:{})});if(!r.headers.get('content-type')?.includes('application/json'))throw Error('Local backend not available. Start python server.py.');const d=await r.json();if(!r.ok)throw Error(d.error||'Request failed');return d;}
function leanCheckOutput(result,includeAxiomAudit){
  let output=typeof result.output==='string'?result.output:'';
  if(includeAxiomAudit)output=output.replace(/^[ \t]*LEANDUET_FORMALIZATION_AXIOM_AUDIT[ \t]*$/gmu,'').trim();
  if(includeAxiomAudit){
    const completed=['passed','passed_with_axioms','passed_with_sorryAx'].includes(result.status);
    const axioms=Array.isArray(result.axioms)?result.axioms:[];
    const summary=completed?(axioms.length?axioms.join(', '):'none'):'audit incomplete';
    output+=(output?'\n':'')+'Transitive axioms: '+summary;
  }
  return output||'(no diagnostics)';
}
$('check').onclick=async()=>{const loaded=mathFormalizationLoadedResult,auditCurrent=!!loaded&&!loaded.rawFile;if(!clean()&&!loaded){notice('Synchronize first.',true);return;}if(loaded?.rawFile&&!confirm('Run this trusted file through Lean?'))return;if(auditCurrent&&!confirm('This runs the current independently edited Lean source in the local Lean toolchain and prints the transitive axioms of recognized theorem declarations. Review the code first; Lean elaborators and tactics are not sandboxed. Continue?'))return;const snapshotRev=rev,requestId=++checkGeneration,controller=new AbortController();checkController=controller;$('check').disabled=true;state('verifyState','Checking…');$('output').textContent='Running Lean…';try{const payload={source:lean.value,...(auditCurrent?(lean.value===loaded.candidateSource?{auditDeclarations:(loaded.declarations||[]).map(item=>item.name)}:{auditCurrentSource:true}):{})};const r=await api('check',payload,{signal:controller.signal});if(snapshotRev!==rev||requestId!==checkGeneration)return;const checkedOutput=leanCheckOutput(r,auditCurrent);$('output').textContent=checkedOutput;const passed=['passed','passed_with_axioms'].includes(r.status);state('verifyState',r.status==='passed_with_sorryAx'?'Lean accepted · sorryAx dependency':passed?'Lean passed':r.status,passed?'pass':'dirty');notice('Lean check: '+r.status,!passed);if(auditCurrent&&loaded===mathFormalizationLoadedResult){loaded.verification={status:r.status,output:checkedOutput,axioms:r.axioms||[],axiomsByDeclaration:r.axiomsByDeclaration||{}};if(loaded===mathFormalizationResult)renderMathFormalization(loaded);}}catch(e){if(snapshotRev===rev&&requestId===checkGeneration){state('verifyState','Unavailable','dirty');$('output').textContent=e.message;notice('Checker unavailable: '+e.message,true);}}finally{if(requestId===checkGeneration){if(checkController===controller)checkController=null;$('check').disabled=false;}}};

function traceGoalText(goals){
  if(!goals.length)return ui.t('No goals remain.');
  return goals.map((goal,index)=>{
    const context=(goal.localContext||[]).map(decl=>decl.name+' : '+decl.type).join('\n');
    return 'Goal '+(index+1)+': '+goal.target+(context?'\n'+ui.t('Local context')+':\n'+context:'');
  }).join('\n\n');
}
function renderTacticTrace(result){
  const root=$('tacticTrace');root.replaceChildren();
  const tactics=Array.isArray(result?.tactics)?result.tactics:[];
  if(!tactics.length){root.append(element('li',ui.t('No tactic entries were recorded for this proof.')));return;}
  for(const tactic of tactics){
    const item=element('li',undefined,'traceStep');
    const range=tactic.sourceRange;
    if(range){
      item.append(element('div',ui.t('Source range')+': '+ui.t('line')+' '+range.start.line+':'+range.start.column+'–'+range.end.line+':'+range.end.column+' · '+ui.t('UTF-8 byte range')+' ['+range.startByte+', '+range.endByte+')','traceRange'));
    }
    item.append(element('pre',tactic.syntax||'','traceSyntax'));
    item.append(element('h4',ui.t('Goals before')));
    item.append(element('pre',traceGoalText(tactic.goalsBefore||[]),'traceGoals'));
    item.append(element('h4',ui.t('Goals after')));
    item.append(element('pre',traceGoalText(tactic.goalsAfter||[]),'traceGoals'));
    const locals=[...new Set((tactic.referencedLocals||[]).map(ref=>ref.name))];
    const declarations=[...new Set(tactic.referencedDeclarations||[])];
    const references=[...locals,...declarations];
    if(references.length)item.append(element('p',ui.t('Recorded references')+': '+references.join(', '),'traceReferences'));
    if(tactic.opaque)item.append(element('p',ui.t('No child TermInfo expression was recorded; this tactic maps to its whole source range.'),'hint'));
    else if((tactic.termInfoCount||0)>0)item.append(element('p',ui.t('TermInfo was recorded; this is not necessarily a complete dependency list.'),'hint'));
    root.append(item);
  }
}
$('traceProof').onclick=async()=>{
  if(!local){$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');return;}
  const snapshotRev=rev,source=lean.value,button=$('traceProof');
  button.disabled=true;$('traceStatus').textContent=ui.t('Tracing this revision in Lean…');
  try{
    const result=await api('trace',{source});
    if(snapshotRev!==rev)return;
    lastTacticTrace=result;renderTacticTrace(result);
    $('traceStatus').textContent=ui.t(result.tactics?.length?"Captured tactic trace from Lean's elaboration.":"Lean returned no tactic information for this proof.");
  }catch(error){
    if(snapshotRev===rev){$('tacticTrace').replaceChildren();$('traceStatus').textContent=error.message;}
  }finally{button.disabled=false;}
};
if(!local){$('traceProof').disabled=true;$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');}

function renderTyped(node,container,depth=0){
  if(!node||typeof node.kind!=='string'||depth>12)return;
  const block=element('details',undefined,'typedNode');block.open=depth<3;
  if(typeof node.path==='string')block.dataset.proofPath=node.path;
  const title=element('summary');
  const label={assume:'Assume',introduce:'Introduce',apply:'Apply',let:'Establish local binding',hypothesis:'Use hypothesis',reference:'Use declaration',opaque:'Opaque term',witness:'Choose witness'}[node.kind]||node.kind;
  title.append(element('strong',label+(node.binder?' '+node.binder:node.reference?' '+node.reference:'')));
  block.append(title);
  if(node.editable&&node.path&&local&&!projectActive){const edit=element('button',node.kind==='witness'?'Replace witness':'Replace this proof','typedEdit');edit.onclick=()=>openPatch(node);block.append(edit);}
  const typ=element('div',undefined,'typedType');typ.append(element('span','Type / conclusion','eyebrow'));typ.append(element('code',node.type||''));block.append(typ);
  if(node.binderType)block.append(element('code','Binder: '+node.binderType));
  if(node.referenceType)block.append(element('code','Reference type: '+node.referenceType));
  const term=element('details');term.append(element('summary','Elaborated term'));term.append(element('pre',node.term||''));block.append(term);
  for(const child of node.children||[])renderTyped(child,block,depth+1);
  container.append(block);
}
function findTypedNode(root,path){
  if(!root)return null;
  if(root===typedRoot&&proofIndex)return proofIndex.find(path);
  if(root.path===path)return root;
  for(const child of root.children||[]){const found=findTypedNode(child,path);if(found)return found;}
  return null;
}
// Only exact, synchronized built-in source gets an offline authored reading.
function showStaticNarrative(){
  const target=$('typedNarrative'), treeContainer=$('typedTree');target.replaceChildren();treeContainer.replaceChildren();
  target.classList.remove('staleReading');treeContainer.classList.remove('staleReading');
  const lang=$('typedLanguage').value;
  const source=base&&clean()?lean.value:null;
  const cached=staticProofs.get(source);
  if(cached){
    $('typedStatus').textContent='Build-time Lean extraction · exact built-in source · no live checking.';
    target.append(element('div',ui.t('BUILD-TIME LEAN EXTRACTION · READ-ONLY'),'eyebrow'));
    target.append(element('p',staticToolchain,'hint'));
    for(const row of narrate(cached,lang,{style:'detail'})){
      const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
      line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
      if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
      target.append(line);
    }
    renderTyped(cached,treeContainer);
    return;
  }
  const authored=source?authoredNarrative(source,lang):null;
  $('typedStatus').textContent=authored?'Static example · authored reading, not an elaborated proof tree.':'Static demo: select a built-in example for multilingual reading; arbitrary proof extraction requires local Lean.';
  if(!authored)return;
  target.append(element('div',ui.t('AUTHORED EXAMPLE · NOT VERIFIED'),'eyebrow'));
  const statement=element('p');appendNarrative(statement,authored.statement);target.append(statement);
  for(const [line,parts] of Object.entries(authored.steps)){
    const row=element('div',undefined,'derivedStep');
    row.append(element('span',line+' ','inferenceNumber'));appendNarrative(row,parts);target.append(row);
  }
}
function refreshAuthoredReading(){
  if(!ir)return;
  const lang=$('typedLanguage').value, authored=authoredNarrative(renderLean(ir),lang);
  if(!authored)return;
  const statement=$('statement');statement.replaceChildren();appendNarrative(statement,authored.statement);
  for(const n of ir.nodes){
    const content=document.querySelector('#reading [data-node="'+n.id+'"] .steptext');
    if(content&&authored.steps[n.leanLine]){content.replaceChildren();appendNarrative(content,authored.steps[n.leanLine]);}
  }
  $('narrativeStatus').textContent=['en','zh','ja'].includes(lang)?'Authored example · alignment not formally certified':'Authored example · English fallback for this language pack.';
}
function showTypedNarrative(){
  if(projectExtracted){showProjectTypedNarrative();return;}
  if(!local){showStaticNarrative();return;}
  const target=$('typedNarrative');target.replaceChildren();if(!typedRoot)return;
  target.append(element('div','DERIVED READING · TYPE-DRIVEN','eyebrow'));
  const wordingByKey=new Map(wording.map(a=>[a.anchor,a.text]));
  const detached=wording.filter(a=>!proofIndex.unique(a.anchor));if(detached.length){const details=element('details');details.append(element('summary',detached.length+' detached author annotation(s)'));for(const a of detached){const p=element('p',a.path+' · '+a.text);const b=element('button','Copy to exploration');b.onclick=()=>appendNotes('Detached wording: '+a.text);const attach=element('button','Reattach to selected step');attach.type='button';
    attach.onclick=()=>{
     if(!patchNode||!clean()||proofIndex?.find(patchNode.path)!==patchNode){notice('Select a current proof step before reattaching wording.',true);return;}
     try{
      wording=reattachWording(wording,typedRoot,a.anchor,patchNode);
      $('wordingInput').value=wordingFor(typedRoot,patchNode,wording);
      $('wordingStatus').textContent='Reattached by author; Lean unchanged.';
      showTypedNarrative();persist();notice('Author wording reattached without changing Lean.');
     }catch(e){notice(e.message,true);}
    };
    p.append(b,attach);details.append(p);}target.append(details);}
  for(const row of narrate(typedRoot,$('typedLanguage').value,{collapsed:foldedPaths,counts:proofIndex.counts,style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
    const lang=$('typedLanguage').value;
    if(row.foldable){
      const toggle=element('button',row.folded?'▸':'▾','proofDisclosure');
      toggle.setAttribute('aria-expanded',String(!row.folded));
      toggle.setAttribute('aria-label',(row.folded?'Expand ':'Collapse ')+row.path);
      toggle.onclick=()=>{if(row.folded)foldedPaths.delete(row.path);else foldedPaths.add(row.path);showTypedNarrative();};
      line.append(toggle);
    }
    const owner=findTypedNode(typedRoot,row.path);const authored=proofIndex.wording(owner,wordingByKey);if(row.stepLabel)line.append(element('span',row.stepLabel+' ','inferenceNumber'));if(authored)line.append(element('span',authored+' ','authorWording'));line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
    if(row.bindingValue){line.append(document.createTextNode(' := '));formula(line,row.bindingValue);}
    if(row.premises?.length){const premises=element('div',undefined,'narrativePremises');premises.append(element('span',({en:'Premises shown:',zh:'所用前提：',ja:'表示された前提：'})[lang]||'Premises shown:'));for(const p of row.premises){const detail=element('span',p.label||p.term||p.type,'premiseRef');detail.title=p.type;if(p.path)detail.dataset.proofPath=p.path;premises.append(detail);}line.append(premises);}
    if(row.folded)line.append(element('span',' · '+row.hiddenCount+' '+phrase(lang,'hidden'),'foldCount'));
    if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    if(local&&row.editable){
      const node=findTypedNode(typedRoot,row.path);
      if(node){
        const lang=$('typedLanguage').value;
        const edit=element('button',phrase(lang,'edit'),'narrativeEdit');
        edit.dataset.proofPath=row.path;
        edit.onclick=()=>{if(findTypedNode(typedRoot,row.path)===node)openPatch(node);};
        line.append(edit);
      }
    }
    target.append(line);
  }
}
function showProjectTypedNarrative(){
  const {row,result}=projectExtracted,target=$('typedNarrative'),lang=$('typedLanguage').value;target.replaceChildren();
  target.append(element('div','LEAN-ELABORATED IMPORTED DECLARATION · READ-ONLY','eyebrow'));
  target.append(element('p',`从 ${result.source.module} 的 Lean elaboration 读取 ${row.qualifiedName} 的实际证明项。下列叙述按类型与证明项结构生成；tactic 代码通常已被 elaborator 展开或压缩，不能据此恢复作者原来的逐步论述。下方的源码观察来自 Lean InfoTree，独立于证明项的结构化解读。`,'hint'));
  if(result.proofStatus==='contains_sorryAx')target.append(element('p','未完成证明义务：传递公理列表含 sorryAx。该声明不能表述为已完成的实质证明。','projectWarning'));
  const axioms=element('details',undefined,'projectAxioms');const summary=element('summary',`Lean 报告的传递公理 (${result.axioms.length})`);axioms.append(summary);
  axioms.append(element('code',result.axioms.length?result.axioms.join(', '):'[]'));target.append(axioms);
  if(projectExtracted.narrative){
    const draft=projectExtracted.narrative,section=element('section',undefined,'projectNarrativeDraft');
    section.append(element('div','AI 草稿 · Lean 证据链接 · 数学叙事忠实度未验证','eyebrow'));
    section.append(element('strong',draft.title||`${row.qualifiedName} · 中文阅读草稿`));
    section.append(element('p','这是基于所选源码、Lean 证明项、InfoTree 目标观察和传递公理生成的待审稿。引文可跳转到对应证据；引文存在不等于中文解释已被形式化验证。','hint'));
    for(const paragraph of draft.paragraphs||[]){
      const item=element('p',paragraph.text,'projectNarrativeParagraph');
      item.dataset.grounding=paragraph.grounding;
      for(const id of paragraph.evidence||[]){
        const ref=(draft.evidenceCatalog||[]).find(entry=>entry.id===id);if(!ref)continue;
        const button=element('button',narrativeEvidenceLabel(ref),'projectNarrativeEvidence');button.type='button';
        button.onclick=()=>selectProjectNarrativeEvidence(ref);item.append(' ',button);
      }
      section.append(item);
    }
    if(draft.coverage?.partial)section.append(element('p','证据输入经过截断或省略；当前内容只是阶段性提纲。','projectWarning'));
    for(const limitation of draft.limitations||[])section.append(element('small',limitation,'projectNarrativeLimitation'));
    target.append(section);
  }
  if(lang==='zh'&&projectSourceTrace)appendProjectTraceReading(target,projectSourceTrace);
  for(const step of narrate(result.tree,lang,{style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(step.depth,6)*9+'px';
    line.append(document.createTextNode(step.phrase+' '));formula(line,step.expr);
    const referenced=step.reference&&projectDeclarationsByName.get(step.reference);
    if(referenced){const jump=element('button',`源码 ${referenced.qualifiedName} · ${referenced.path}:${referenced.line}`,'projectReferenceJump');jump.type='button';jump.dataset.projectReference=referenced.qualifiedName;jump.onclick=()=>{projectSelection={path:referenced.path,declaration:referenced};clearProjectExtraction();renderProjectNavigation();showProjectDeclaration(referenced);loadProjectFile(referenced.path,referenced);setView('project');notice(`已跳转至 ${referenced.qualifiedName} 的源码声明。`);};line.append(jump);}
    if(step.truncated||step.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    target.append(line);
  }
}
function appendProjectTraceReading(target,trace){
  const tactics=trace.tactics.filter(tactic=>tactic.sourceRange&&tactic.goalsBefore?.length);
  if(!tactics.length)return;
  const section=element('section',undefined,'projectTraceReading');
  section.append(element('h3','原源码中的目标与局部上下文'));
  const seen=new Set();
  for(const tactic of tactics){
    const range=tactic.sourceRange;
    const key=range.startByte+':'+range.endByte;
    if(seen.has(key))continue;
    seen.add(key);
    const step=element('details',undefined,'derivedStep');
    const snippet=(tactic.syntax||'').trim().split('\n')[0].slice(0,100);
    step.append(element('summary',`第 ${range.start.line} 行 · ${snippet}`));
    const jump=element('button','定位原 Lean','projectTraceLink');
    jump.type='button';
    jump.onclick=()=>selectProjectTraceRange(range);
    step.append(jump);
    for(const goal of tactic.goalsBefore){
      const before=element('p','当前目标：');
      formula(before,goal.target);
      step.append(before);
      if(goal.localContext?.length){
        const locals=element('details');
        locals.append(element('summary','此目标的局部上下文'));
        for(const entry of goal.localContext){
          const binding=element('div',entry.name+'：');
          formula(binding,entry.type);
          locals.append(binding);
        }
        step.append(locals);
      }
    }
    const after=tactic.goalsAfter||[];
    if(after.length){
      const remaining=element('div','执行后剩余目标：');
      for(const goal of after){const line=element('div');formula(line,goal.target);remaining.append(line);}
      step.append(remaining);
    }else step.append(element('p','执行后没有剩余目标。'));
    const refs=[...(tactic.referencedDeclarations||[]),...(tactic.referencedLocals||[]).map(local=>local.name)];
    if(refs.length)step.append(element('p','Lean 记录的引用：'+refs.join('、')));
    section.append(step);
  }
  target.append(section);
}
function narrativeEvidenceLabel(ref){
  if(ref.kind==='selected-source')return `定理源码 ${ref.path||''}`;
  if(ref.id?.startsWith('term:'))return `Lean 项 ${ref.path||ref.id.slice(5)}`;
  const line=ref.sourceRange?.start?.line;
  return `InfoTree 源码${line?` L${line}`:''}`;
}
function selectProjectNarrativeEvidence(ref){
  if(ref.id?.startsWith('term:')){focusProjectProofNode(ref.path||ref.id.slice(5));return;}
  if(ref.sourceRange){selectProjectTraceRange(ref.sourceRange);notice('已定位到被引用的 Lean 源码证据。');return;}
  notice('该证据没有可映射到原文件的源码范围。',true);
}
async function draftProjectNarrative({consented=false}={}){
  if(!projectExtracted||!local){notice('请先通过本地项目后端提取一个 Lean 定理。',true);return;}
  const {row}=projectExtracted;
  if(!consented&&!confirm('将只把当前所选定理的源码片段、Lean 证明项、InfoTree 目标观察和公理清单发送给本地配置的 AI 服务。不会发送项目其他文件。AI 中文叙事未经形式化验证，继续吗？'))return;
  const file=projectIndex?.filesByPath.get(row.path);if(!file){notice('所选项目源码已不可用，请重新打开项目。',true);return;}
  const button=$('draftProjectNarrative'),generation=projectGeneration;button.disabled=true;$('typedStatus').textContent='正在重新提取所选源码与 Lean 证据，并请求一份带可跳转引文的中文阅读草稿…';
  try{
    const digest=await crypto.subtle.digest('SHA-256',await file.arrayBuffer());
    const sha256=Array.from(new Uint8Array(digest),byte=>byte.toString(16).padStart(2,'0')).join('');
    if(generation!==projectGeneration||projectExtracted?.row!==row||projectSelection?.declaration!==row)return;
    const draft=await api('project-narrative',{path:row.path,declaration:row.qualifiedName,sha256});
    if(generation!==projectGeneration||projectExtracted?.row!==row)return;
    if(draft.schema!==1||!Array.isArray(draft.paragraphs)||!Array.isArray(draft.evidenceCatalog))throw Error('The backend returned an invalid evidence-linked narrative.');
    projectExtracted.narrative=draft;showProjectTypedNarrative();
    $('typedStatus').textContent=`AI 生成的中文阅读候选已引用 ${draft.evidenceCatalog.length} 条证据；Lean 检查的是原始证明项，不是中文叙述的忠实度。${draft.proofStatus==='contains_sorryAx'?' 检测到传递 sorryAx，定理仍未完成。':''}`;
  }catch(error){if(generation===projectGeneration&&projectExtracted?.row===row)$('typedStatus').textContent=error.message;}
  finally{button.disabled=false;}
}
function refreshLanguageOptions(selected){
  const select=$('typedLanguage');select.replaceChildren();
  for(const p of languagePacks()){const o=element('option',p.label);o.value=p.id;select.append(o);}
  select.value=languagePacks().some(p=>p.id===selected)?selected:'en';
  $('ruleConcepts').replaceChildren();
  for(const label of conceptLabels()){const o=element('option');o.value=label;$('ruleConcepts').append(o);}
}
try{for(const p of JSON.parse(localStorage.getItem('leanduet.languages.v1')||'[]'))registerPack(p);}catch(e){$('languageStatus').textContent='Stored language pack rejected: '+e.message;}
refreshLanguageOptions(localStorage.getItem('leanduet.language')||ui.language());
try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}
$('typedLanguage').onchange=()=>{try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}refreshAuthoredReading();showTypedNarrative();};
$('importLanguage').onclick=()=>$('languageFile').click();
$('languageFile').onchange=async()=>{
  const f=$('languageFile').files[0];if(!f)return;
  try{if(f.size>262144)throw Error('Language pack exceeds 256 KiB.');
    const p=registerPack(JSON.parse(await f.text()));
    localStorage.setItem('leanduet.languages.v1',JSON.stringify(customPacks()));
    refreshLanguageOptions(p.id);$('typedLanguage').onchange();$('languageStatus').textContent='Loaded '+p.label+' · data-only language pack.';
  }catch(e){$('languageStatus').textContent=e.message;}
  finally{$('languageFile').value='';}
};
$('narrativeStyle').onchange=showTypedNarrative;
$('collapseProof').onclick=()=>{foldedPaths=outlinePaths(typedRoot);showTypedNarrative();};
$('expandProof').onclick=()=>{foldedPaths.clear();showTypedNarrative();};
$('draftProjectNarrative').onclick=draftProjectNarrative;
function openPatch(node){
  if(!clean()||!typedRoot||proofIndex?.find(node.path)!==node)return;
  clearDraftChoices();draftSession.reset();patchNode=node;patchCandidate=null;interpretVersion++;clearTimeout(interpretTimer);$('interpretPanel').hidden=node.kind==='witness';$('interpretPanel').open=false;$('interpretText').value='';$('aiInterpretText').value='';$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='';$('interpretAiPanel').open=false;$('interpretResults').replaceChildren();$('interpretStatus').textContent='';$('typedPatch').hidden=false;$('applyPatch').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='';$('irInspector').open=false;
  $('abstractPanel').hidden=node.kind==='witness';$('abstractPanel').open=false;$('abstractOutput').textContent='';$('abstractStatus').textContent='';$('factorProof').disabled=true;
  $('wordingInput').value=wordingFor(typedRoot,node,wording);$('wordingStatus').textContent='Author wording, not a checked assertion.';$('patchTarget').textContent=node.path+' · '+node.type;$('patchTerm').value=node.term||'';
  $('chainEditor').hidden=node.kind==='witness';$('chainEditor').open=false;$('chainText').value='';$('draftTranslation').replaceChildren();$('chainStatus').textContent='';$('chainBindings').replaceChildren();
  $('formulaRecovery').textContent='';$('setPreimageNotation').checked=false;$('ruleSearch').hidden=node.kind==='witness';$('ruleResults').replaceChildren();$('ruleIntent').value='';$('formulaGoal').value='';$('formulaPreview').textContent='';$('ruleStatus').textContent='Leave blank for goal-type search. You can also specify a rule and required premises.';
  const witness=(node.children||[]).find(x=>x.kind==='witness');
  const evidence=(node.children||[]).find(x=>x.kind!=='witness');
  const paired=node.reference==='Exists.intro'&&witness&&evidence;
  $('witnessPair').hidden=!paired;
  if(paired){$('witnessValue').value=witness.term||'';$('witnessEvidence').value=evidence.term||'';}
  $('patchScope').replaceChildren();$('patchChoices').replaceChildren();$('usedContextOnly').checked=false;
  const scope=node.scope||[];
  for(const d of scope){
    const row=element('div',undefined,'scopeRow');
    const info=element('div');info.append(element('code',d.type));
    row.dataset.needed=String(d.neededForContext===true);
    const dependencies=(d.dependsOn||[]).map(index=>scope.find(x=>x.contextIndex===index)).filter(Boolean);
    if(dependencies.length||d.hiddenDependencies)info.append(element('small','Context dependencies: '+dependencies.map(x=>x.name+' (#'+x.contextIndex+')').join(', ')+(d.hiddenDependencies?' · '+d.hiddenDependencies+' internal declaration(s)':''),'dependencyUse'));
    const usage=[d.usedInTerm?'term':null,d.usedInType?'type':null].filter(Boolean);
    if(usage.length)info.append(element('small','Direct occurrence: '+usage.join(' + '),'dependencyUse'));
    else if(d.neededForContext)info.append(element('small','Indirect context dependency','dependencyUse'));
    if(scope.filter(x=>x.name===d.name).length>1)row.dataset.contextIndex=String(d.contextIndex);
    row.append(element('strong',d.name+(row.dataset.contextIndex?' (#'+d.contextIndex+')':'')),info);$('patchScope').append(row);
    // Only offer unambiguous simple names; the actual term must still pass Lean.
    if(d.matchesGoal&&/^[A-Za-z_][A-Za-z0-9_']*$/.test(d.name)&&scope.filter(x=>x.name===d.name).length===1){
      const button=element('button',(node.kind==='witness'?($('typedLanguage').value==='zh'?'选取对象 ':'Choose object '):($('typedLanguage').value==='zh'?'使用假设 ':'Use hypothesis '))+d.name,'suggestion');
      button.onclick=()=>{$('patchTerm').value=d.name;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
      $('patchChoices').append(button);
    }
  }
  for(const a of node.applications||[]){
    const safe=n=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)&&scope.filter(x=>x.name===n).length===1;
    if(!safe(a.function)||!safe(a.argument))continue;
    const term=a.function+' '+a.argument;
    const button=element('button',($('typedLanguage').value==='zh'?'应用 ':'Apply ')+a.function+($('typedLanguage').value==='zh'?' 于 ':' to ')+a.argument,'suggestion');
    button.onclick=()=>{$('patchTerm').value=term;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
    $('patchChoices').append(button);
  }
  $('patchSuggestions').hidden=!$('patchChoices').children.length;
  $('patchPreview').textContent='';$('patchStatus').textContent=node.kind==='witness'?'Choose a new witness. Lean will recheck all dependent proof obligations; the unchanged evidence may become invalid.':'Edit the local proof term. Lean will check its type and the entire exported theorem.';
  $('typedPatch').scrollIntoView({block:'nearest'});$('patchTerm').focus();
}
$('abstractProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('abstractProof').disabled=true;$('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Abstracting the dependency-closed proof…';
  try{
    const r=await api('abstract',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.exportNote+' · '+r.parameters.length+' context declarations.';$('factorProof').disabled=!r.exportShapePreserved;
    $('abstractOutput').textContent=r.source||('Closed judgment (not certified as standalone source):\n'+r.type+'\n\n'+r.term);
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{$('abstractProof').disabled=false;}
};
$('factorProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Checking the factored two-theorem source…';
  try{
    const r=await api('factor',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.note+' Preview only: copy the source into a separate Lean document.';
    $('abstractOutput').textContent=r.source;
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{if(revision===rev&&node===patchNode)$('factorProof').disabled=false;}
};
$('inspectIR').onclick=async()=>{
  if(!patchNode||!clean()||!local)return;
  const node=patchNode,revision=rev,input=$('formulaGoal').value,preimageNotation=$('setPreimageNotation').checked;
  $('inspectIR').disabled=true;$('irOutput').textContent='';$('irStatus').textContent='Reading structured Lean judgment…';
  try{
    const formula=node.kind!=='witness'&&input.trim()?compileFormula(input,{preimageNotation}).lean:'';
    const ir=validateJudgment(await api('ir',{source:lean.value,path:node.path,formula}));
    if(revision!==rev||node!==patchNode||input!==$('formulaGoal').value||preimageNotation!==$('setPreimageNotation').checked)return;
    $('irOutput').textContent=JSON.stringify(ir,null,2);
    const match=ir.judgment.formula;
    $('irStatus').textContent=(ir.judgment.roundTrip?.checked?'Lean round trip checked · fresh context · ':'Scope and structure validated · ')+ir.judgment.context.length+' local declarations'+(match?(match.matchesGoal?' · formula matches goal':' · formula does not match goal'):'');
    // Recover a proof citation through the actual declaration telescope.
    // Keep IR inspection usable even when the proof is outside this fragment.
    const source=lean.value;
    const current=()=>revision===rev&&node===patchNode&&source===lean.value&&input===$('formulaGoal').value&&preimageNotation===$('setPreimageNotation').checked;
    try{
      const rule=proofDeclarationName(ir);
      const inventory=await api('declaration-signatures',{source,names:[rule]});
      if(!current())return;
      const citation=recoverProofCitation(ir,inventory,document.documentElement.lang==='zh-CN'?'zh':'en');
      const results=await api('declaration-applications',{source,path:node.path,plans:citation.plan.plans});
      if(!current())return;
      const fidelity=checkProofCitation(ir,inventory,citation,results);
      $('irStatus').textContent+=' · '+fidelity.status;
      $('irOutput').textContent=JSON.stringify({citation:citation.text,fidelity:fidelity.status,original:ir},null,2);
    }catch(e){if(current())$('irStatus').textContent+=' · proof citation unavailable: '+e.message;}
  }catch(e){if(revision===rev&&node===patchNode)$('irStatus').textContent=e.message;}
  finally{$('inspectIR').disabled=false;}
};
$('inspectRecursiveProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&source===lean.value;
  $('inspectRecursiveProof').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='Reading recursive native proof structure…';
  try{
    const ir=await api('recursive-proof-ir',{source,path:node.path});
    if(!current())return;
    const result=reconstructProofIR(ir);
    $('irStatus').textContent=result.nodes+' checked proof occurrences · '+result.opaque+' opaque · exact native reconstruction (not prose fidelity)';
    $('irOutput').textContent=JSON.stringify(result,null,2);
  }catch(e){if(current())$('irStatus').textContent=e.message;}
  finally{$('inspectRecursiveProof').disabled=false;}
};
$('recoverFormula').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&lean.value===source;
  $('recoverFormula').disabled=true;$('formulaRecovery').textContent='Recovering notation from exact Lean declarations…';
  try{
    const ir=await api('ir',{source,path:node.path});
    if(!current())return;
    const result=await recoverExpressionFormulaFromEnvironment(ir,async names=>{
      if(!current())throw Error('Source revision changed.');
      return api('declaration-signatures',{source,names});
    });
    const checked=await api('ir',{source,path:node.path,formula:result.lean});
    if(!current())return;
    const fidelity=checkExpressionRealization(ir,checked);
    $('formulaRecovery').textContent=result.text+'\n\nLean candidate: '+result.lean+'\n\n'+fidelity.status+
      '\nThis is a bounded notation view of the goal; no source was changed.';
  }catch(e){if(current())$('formulaRecovery').textContent=e.message;}
  finally{$('recoverFormula').disabled=false;}
};
$('usedContextOnly').onchange=()=>{for(const row of $('patchScope').children)row.hidden=$('usedContextOnly').checked&&row.dataset.needed!=='true';};
$('ruleIntent').addEventListener('input',()=>{$('ruleResults').replaceChildren();$('ruleStatus').textContent='Query changed. Search again.';});
$('setPreimageNotation').onchange=()=>$('formulaGoal').dispatchEvent(new Event('input'));
$('formulaGoal').addEventListener('input',()=>{
  $('formulaRecovery').textContent='';$('irOutput').textContent='';$('irStatus').textContent='Formula changed. Inspect again.';
  $('ruleResults').replaceChildren();$('ruleStatus').textContent='Formula changed. Search again.';
  const s=$('formulaGoal').value.trim();
  try{$('formulaPreview').textContent=s?'Lean candidate: '+compileFormula(s,{preimageNotation:$('setPreimageNotation').checked}).lean:'';}
  catch(e){$('formulaPreview').textContent=e.message;}
});
$('findRules').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,snapshotRev=rev,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const target=$('ruleResults');target.replaceChildren();
  $('findRules').disabled=true;$('ruleStatus').textContent='Searching in the selected Lean context…';
  try{
    const intent=parseRuleIntent(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const r=await api('search',{source:lean.value,path:node.path,...intent,formula});
    if(snapshotRev!==rev||patchNode!==node||$('ruleIntent').value!==query||$('formulaGoal').value!==formulaInput||$('setPreimageNotation').checked!==notation)return;
    const candidates=r.candidates||[];
    $('ruleStatus').textContent=candidates.length?candidates.length+' locally closed candidate(s) · select one, then check replacement.':'No closed candidate found in the bounded search. This is not a proof of impossibility.';
    for(const c of candidates){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule),element('code',c.term));
      const use=element('button','Use this proof');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
    }
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('ruleStatus').textContent=e.message;}
  finally{$('findRules').disabled=false;}
};
$('inspectObjectConstruction').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('objectConstruction').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('objectConstruction').value===input;
  const target=$('ruleResults');target.replaceChildren();$('inspectObjectConstruction').disabled=true;
  try{
    const request=parseObjectConstructionRequest(input);
    const result=await api('object-obligations',{source,path:node.path,...request});
    if(!current())return;
    if(result?.schema!==1||result.format!=='leanduet.object-obligations')throw Error('Invalid object construction result.');
    $('ruleStatus').textContent=result.status==='locally-checked'?'Object locally checked; no source change.':'Object construction blocked; no object introduced.';
    target.append(element('strong',result.rule+' : '+result.expected));
    for(const o of result.obligations){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',o.display),element('small',o.choices.length?'Matching local proof slots: '+o.choices.map(c=>c.slot).join(', '):'No matching local proof identified.'));
      target.append(row);
    }
    if(result.judgment)target.append(element('code',result.judgment.termDisplay));
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('inspectObjectConstruction').disabled=false;}
};
$('checkWitnessDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('checkWitnessDiscourse').disabled=true;
  try{
    const intro=/^(任取|假设)/u.test(input.trim());
    const request=intro?parseIntroDiscourse(input):parseWitnessDiscourse(input);
    const output=await api(intro?'intro-discourse':'witness-discourse',{source,path:node.path,request});
    if(!current())return;
    if(output?.schema!==1||output.format!==(intro?'leanduet.intro-discourse':'leanduet.witness-discourse'))throw Error('Invalid scoped witness result.');
    $('ruleStatus').textContent=output.complete?output.candidates.length+' checked closed proof(s); no automatic selection.':'Witness branch unresolved; no proof exported.';
    for(const j of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',j.termDisplay));
      const use=element('button','Stage displayed text for replacement check');
      use.onclick=()=>{if(!current())return;$('patchTerm').value=j.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));};
      row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('checkWitnessDiscourse').disabled=false;}
};
$('discoverDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('discoverDiscourse').disabled=true;
  try{
    const passage=parseDiscoursePassage(input);
    $('ruleStatus').textContent='Resolving proposition references and retrieving direct native declarations…';
    const checked=await api('discourse-passage',{source,path:node.path,steps:passage.steps.map(frame=>({...(frame.rule?{rule:frame.rule,objects:frame.objects}:{}),premises:frame.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean}),conclusion:frame.conclusion.lean}))});
    if(!current())return;
    if(checked?.schema!==1||checked.format!=='leanduet.discourse-passage-results'||!checked.steps.length)throw Error('Invalid discourse result.');
    const output=checked.steps.at(-1),frame=passage.steps[checked.steps.length-1];
    for(let i=0;i<checked.steps.length;i++)target.append(element('small','Step '+(i+1)+': '+checked.steps[i].candidates.length+' checked candidate(s)'));
    if(!checked.complete){$('ruleStatus').textContent='Passage unresolved at step '+checked.steps.length+'; no final proof exported.';return;}
    $('ruleStatus').textContent=output.candidates.length+' checked direct applications; '+output.attempts+' attempts'+(output.truncated?' (bounded search incomplete)':'')+'. No automatic selection.';
    for(const [i,domain] of output.premiseDomains.entries()){
      target.append(element('small',frame.premises[i].source+' → '+(domain.length?domain.map(d=>d.kind==='proof'?'preceding proof '+(d.discourseStep+1):'slot '+d.slot).join(', '):'unresolved: no matching local fact')));
    }
    for(const c of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule),element('code',c.judgment.termDisplay),element('small','Premise order: '+c.premiseOrder.map(i=>i+1).join(', ')));
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current())return;$('patchTerm').value=c.judgment.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));
      };row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('discoverDiscourse').disabled=false;}
};
$('resolveTypedConcept').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const mode=$('inferConceptConclusion').checked?'infer':'check';
  const current=()=>($('inferConceptConclusion').checked?'infer':'check')===mode&&revision===rev&&patchNode===node&&lean.value===source&&$('ruleIntent').value===query&&$('formulaGoal').value===formulaInput&&$('setPreimageNotation').checked===notation;
  const target=$('ruleResults');target.replaceChildren();
  $('resolveTypedConcept').disabled=true;$('findRules').disabled=true;
  $('ruleStatus').textContent='Checking lexical alternatives in the native context…';
  try{
    const intent=parseRuleIntentCandidates(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const ir=await api('ir',{source,path:node.path,formula});
    if(!current())return;
    const inventory=await api('declaration-signatures',{source,names:intent.rules});
    if(!current())return;
    const plan=planConceptCandidates(intent,inventory,ir,{mode});
    const results=plan.plans.length?await api('declaration-applications',{source,path:node.path,plans:plan.plans}):
      {schema:1,format:'leanduet.declaration-application-results',results:[]};
    if(!current())return;
    const resolved=resolveCheckedConcept(plan,inventory,results);
    $('ruleStatus').textContent=resolved.candidates.length+' locally checked application(s); '+resolved.unresolved.length+' unresolved. No automatic selection or source modification.';
    for(const c of resolved.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule+' · native application'),element('code',c.term),element('small','Conclusion: '+c.ir.judgment.typeDisplay),
        element('small','Local slots: '+c.route.arguments.filter(a=>a.localSlot!==null).map(a=>a.index+' → '+a.localSlot).join(', ')));
      // Pretty-printed text may elaborate differently. Existing replacement
      // check is still required and the native route is retained separately.
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current()||mode==='infer')return;
        $('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));
      };if(mode==='check')row.append(use);target.append(row);
    }
    for(const u of resolved.unresolved){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',u.rule+' · unresolved'),element('small',u.reason));for(const o of u.obligations||[])row.append(element('code','Missing premise '+(o.index+1)+': '+o.display));target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('resolveTypedConcept').disabled=false;$('findRules').disabled=false;}
};
$('wordingInput').oninput=()=>{if(!patchNode||!typedRoot||!clean())return;try{wording=putWording(wording,typedRoot,patchNode,$('wordingInput').value);showTypedNarrative();persist();$('wordingStatus').textContent='Author wording recorded; Lean unchanged.';}catch(e){$('wordingStatus').textContent=e.message;}};
$('saveInterpretDraft').onclick=()=>{if($('interpretText').value.trim())newObject({label:'Interpretation draft',expression:$('interpretText').value,comment:'Unverified alternatives'});};
function drawInterpretations(plan,checked=null){
  const target=$('interpretResults');target.replaceChildren();
  for(const a of plan.unresolved){const row=element('div',undefined,'ruleResult');row.append(element('strong','Unresolved · retained'),element('code',a.raw),element('small',a.reason));target.append(row);}
  if(!checked){for(const a of plan.alternatives){const row=element('div',undefined,'ruleResult');row.append(element('strong',a.origin+' · not checked'),element('code',a.term||[a.formula,a.rule,...a.required].filter(Boolean).join(' · ')));target.append(row);}return;}
  for(const row of checked.interpretations||[]){if(row.status==='locally-checked')continue;const a=plan.alternatives[row.index];const d=element('div',undefined,'ruleResult');d.append(element('strong',row.status+' · retained'),element('code',a.raw));target.append(d);}
  for(const c of rankInterpretations(plan,checked)){
    const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule+' · locally checked'),element('code',c.term),element('small','From: '+c.interpretation.raw));
    if(c.interpretation.modifiers.length)row.append(element('small','Discourse: '+c.interpretation.modifiers.join(' ')));
    const use=element('button','Use candidate');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
  }
}
function planInterpretation(){const scope=(patchNode?.scope||[]).map(d=>d.name);const facts=factsFromScope(patchNode?.scope);const primary=interpretations($('interpretText').value,scope,facts);return $('includeAiInterpret').checked?mergeInterpretations(primary,interpretations($('aiInterpretText').value,scope,facts)):primary;}
async function checkInterpretations(){
  if(!patchNode||!clean()||!local||patchNode.kind==='witness'||interpretBusy)return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  const plan=planInterpretation();drawInterpretations(plan);
  if(!plan.alternatives.length){$('interpretStatus').textContent='No supported interpretation yet. Your text is retained.';return;}
  interpretBusy=true;$('interpretRun').disabled=true;$('interpretStatus').textContent='Checking bounded alternatives in Lean…';
  try{
    const r=await api('interpret',{source:lean.value,path:node.path,alternatives:plan.alternatives});
    if(revision!==rev||version!==interpretVersion||node!==patchNode)return;
    drawInterpretations(plan,r);$('interpretStatus').textContent=rankInterpretations(plan,r).length+' locally checked candidate(s). Select, then check the rebuilt proof.';
  }catch(e){if(revision===rev&&version===interpretVersion&&node===patchNode)$('interpretStatus').textContent=e.message;}
  finally{interpretBusy=false;$('interpretRun').disabled=false;if(version!==interpretVersion&&patchNode&&clean()&&$('liveInterpret').checked)scheduleInterpretation();}
}
function scheduleInterpretation(){clearTimeout(interpretTimer);if($('liveInterpret').checked&&local)interpretTimer=setTimeout(checkInterpretations,750);}
$('interpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;if($('aiInterpretText').value)$('aiInterpretStatus').textContent='Original wording changed; suggestions are retained but no longer included.';try{drawInterpretations(planInterpretation());$('interpretStatus').textContent='Draft interpretations · not yet checked';scheduleInterpretation();}catch(e){$('interpretStatus').textContent=e.message;}};
$('liveInterpret').onchange=scheduleInterpretation;
$('aiInterpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='Review the modified alternatives before including them.';drawInterpretations(planInterpretation());};
$('includeAiInterpret').onchange=()=>{interpretVersion++;drawInterpretations(planInterpretation());scheduleInterpretation();};
$('interpretRun').onclick=checkInterpretations;
$('suggestInterpretations').onclick=async()=>{
  if(!local||!patchNode||!clean()||!$('interpretText').value.trim())return;
  if(!confirm('Send this mathematical wording, current Lean proof and selected context to your configured AI provider?'))return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  $('suggestInterpretations').disabled=true;$('aiInterpretStatus').textContent='Requesting unverified alternatives…';
  try{
    const r=await api('interpretations',{source:lean.value,prose:JSON.stringify({wording:raw,goal:node.type,scope:(node.scope||[]).map(x=>({name:x.name,type:x.type}))})});
    if(revision!==rev||node!==patchNode||version!==interpretVersion)return;
    if(!Array.isArray(r.lines))throw Error('Provider did not return alternatives.');
    $('aiInterpretText').value=r.lines.join('\n');$('includeAiInterpret').checked=false;
    $('aiInterpretStatus').textContent='Review or edit these unverified suggestions. Include them explicitly to check.';
    interpretVersion++;drawInterpretations(planInterpretation());
  }catch(e){if(revision===rev&&node===patchNode&&version===interpretVersion)$('aiInterpretStatus').textContent=e.message;}
  finally{$('suggestInterpretations').disabled=false;}
};
function parseChainInput(text,scope){const mode=$('chainFormat').value;return mode==='formula'?compileFormulaSequence(text,scope):mode==='natural'?draftSession.compile(text,scope,factsFromScope(patchNode?.scope),{choices:draftChoices,goal:patchNode?.type}):compileChain(text,scope);}
$('chainFormat').onchange=()=>{$('chainText').placeholder=$('chainFormat').value==='formula'?'$Q$\n$R$':$('chainFormat').value==='natural'?'建立 hq : $Q$，由 f，使用 p\n因此 $R$，由 g，使用 hq\n\n分情况讨论 h，建立 hR : $R$\n  左支 hp\n    $R$ | f hp\n  右支 hq\n    $R$ | g hq\n$R$ | hR':'Establish hq | f using p\nConclude | g using hq';$('chainText').dispatchEvent(new Event('input'));};
$('chainText').addEventListener('input',()=>{draftChoiceVersion++;if($('chainFormat').value!=='natural')clearDraftChoices();$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('chainStatus').textContent='Narrative changed. Stage the new candidate.';previewDraft({edited:true});});
function previewDraft({edited=false,choices=draftChoices}={}){
 const target=$('draftTranslation');target.replaceChildren();
 if($('chainFormat').value!=='natural'||!patchNode)return;
 try{
   const input=$('chainText').value,scope=(patchNode.scope||[]).map(d=>d.name),facts=factsFromScope(patchNode.scope);
    if(edited&&choices.size){
     // Earlier restored choices can reveal later candidate domains. Replay
     // until the choice map stabilizes; abandon migration on nonconvergence.
     const original=new Map(choices);let migrated=new Map(),stable=false;
     for(let pass=0;pass<=original.size+1;pass++){
      const probe=draftSession.evaluate(input,scope,facts,{goal:patchNode.type,choices:migrated});
      const correspondence=reconcileDraftIdentity(draftIdentity,probe.graph);
      const next=migrateDraftChoices(draftIdentity,correspondence,original);
      if(JSON.stringify([...next])===JSON.stringify([...migrated])){stable=true;break;}
      migrated=next;
     }
     choices.clear();if(stable)for(const [line,term] of migrated)choices.set(line,term);
    }
    const r=draftSession.evaluate(input,scope,facts,{choices,goal:patchNode.type});
    draftIdentity=reconcileDraftIdentity(draftIdentity,r.graph);
   const shownGroups=new Set();
   function refreshChoice(line=null,key=null){draftChoiceVersion++;$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));if(line!==null){if(key===null)draftChoices.delete(line);else draftChoices.set(line,key);} $('chainStatus').textContent='Candidate choice changed. Stage and check again.';previewDraft({choices:new Map(draftChoices)});}
   for(const x of r.rows){
     const d=element('div',undefined,'ruleResult');
     d.dataset.objectId=draftIdentity.ids.get(x.graphId||'line:'+x.line)||'';
     d.append(element('small','Line '+x.line+' · '+x.status+(x.proofStatus?' · '+x.proofStatus:'')),element('span',x.raw));
     appendResolutionStatus(d,x);
     if(x.step)d.append(element('code',['introduce','assume'].includes(x.step.kind)?'intro '+x.step.name:x.step.kind==='obtain'?'obtain ⟨'+x.step.name+', '+x.step.evidenceName+'⟩ from '+x.step.source+' : '+x.step.type+'; '+x.step.evidenceType:x.step.kind==='define'?'let '+x.step.name+' : '+x.step.type+' := '+x.step.value:x.step.kind==='establish'?'have '+x.step.name+' : '+x.step.type+' := '+x.step.application:x.step.kind==='local-lemma'?'have '+x.step.name+' : '+x.step.type+' by a scoped subproof':x.step.kind==='cases'?'cases '+x.step.source+' into '+x.step.branches.map(b=>b.constructor+' '+b.name+': '+b.type).join(' / ')+'; establish '+x.step.name+' : '+x.step.type:x.step.kind==='nat-induction'?'induction on '+x.step.inductionVariable+' with base and successor cases':x.step.kind==='and-intro'?'split conjunction into '+x.step.subgoals.map(g=>g.id+': '+g.goal).join(' and '):x.step.kind==='iff-intro'?'prove both directions of '+x.type:x.step.kind==='exists-intro'?'construct witness '+x.step.witness+' for '+x.type:x.step.kind==='classical-reductio'?'classical reductio for '+x.type+' with '+x.step.assumptionName+': '+x.step.assumptionType:'show '+x.step.type+'; '+x.step.application));
     if((x.step?.kind==='cases'||x.kind==='cases')&&x.branches?.length){
      const branches=element('details');branches.append(element('summary','Branch-local assumptions · common result '+(x.step?.name||x.name)+' : '+x.type));
      for(const branch of x.branches)branches.append(element('small',branch.constructor+' '+branch.name+' : '+branch.type+' ⊢ '+(branch.goal||x.type)+' · '+(branch.status||'open')));
      d.append(branches);
     }
     if((['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.step?.kind)||['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.kind))&&x.subgoals?.length){
      const subgoals=element('details');subgoals.append(element('summary','Child goals · '+x.type));
      for(const subgoal of x.subgoals)subgoals.append(element('small',(subgoal.key||subgoal.id)+' · '+subgoal.goal+' · '+(subgoal.status||'open')));
      d.append(subgoals);
     }
     if(x.reason)d.append(element('small',x.reason));
     if(x.rejectedCandidates?.length){
      const rejected=element('details');rejected.append(element('summary','Other operation readings ruled out by the explicit goal'));
      for(const candidate of x.rejectedCandidates){
       const line=candidate.rejectedBy?.line;
       rejected.append(element('small',candidate.term+' · '+candidate.schema+(line?' · conflicts with line '+line+' goal '+candidate.rejectedBy.goal:'')));
      }
      d.append(rejected);
     }
     if(x.constraints?.length)d.append(element('small','Later structural constraints: '+x.constraints.map(c=>'line '+c.line+' ('+c.status+')').join(', ')));
     if(x.constraintGroup?.variables.length>1){
      const group=x.constraintGroup;
      if(!shownGroups.has(group.id)){
       shownGroups.add(group.id);
       const details=element('details');
       details.append(element('summary','Joint constraints · '+group.variables.map(v=>v.name).join(', ')+' · '+(group.status==='overflow'?'search incomplete':group.assignments.length+' compatible assignments')));
       for(const assignment of group.assignments.slice(0,8)){
        const item=element('div',undefined,'ruleResult');
        item.append(element('code',assignment.map((key,i)=>{const v=group.variables[i],candidate=v.domain?.find(c=>c.key===key);return v.name+' : '+(candidate?.type||'?')+' := '+(candidate?.term||key);}).join(' · ')));
        const use=element('button','Use this assignment');use.type='button';
        use.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach((v,i)=>draftChoices.set(v.line,assignment[i]));refreshChoice();};
        item.append(use);details.append(item);
       }
       if(group.assignments.length>8)details.append(element('small','Showing the first 8 assignments. Individual candidate choices can narrow the remaining possibilities.'));
       if(group.variables.some(v=>draftChoices.has(v.line))){
        const clear=element('button','Clear joint choices');clear.type='button';
        clear.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach(v=>draftChoices.delete(v.line));refreshChoice();};
        details.append(clear);
       }
       d.append(details);
      }
     }
     if(x.dependencies?.length)d.append(element('small','Depends on open obligations: '+x.dependencies.join(', ')));
     for(const c of x.candidates||[]){
      d.append(element('code',(c.type?c.type+' ← ':'')+c.term+' · '+c.schema));
      if(c.requiredCondition)d.append(element('small','After introduction, establish '+c.requiredCondition));
      if(c.evidenceType)d.append(element('small',c.evidenceName+' : '+c.evidenceType));
      if(c.constraints?.length)d.append(element('small','Compatible with the remaining goal at line '+c.constraints.at(-1).line));
      if(c.premiseFacts?.length)d.append(element('small',c.premiseFacts.map(p=>p.type+' ['+p.name+']').join(' · ')));
      const key=c.choice??c.term,selected=choices.get(x.line)===key;
      const b=element('button',selected?'Clear choice':'Use this candidate');b.type='button';
      b.onclick=()=>{
       if(!patchNode||!clean())return;
       refreshChoice(x.line,selected?null:key);
      };
      d.append(b);
     }
     target.append(d);
   }
   if(r.term)target.append(element('pre',r.term));
 }catch(e){target.append(element('p',e.message));}
}
$('compileChain').onclick=()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  try{
    const r=parseChainInput($('chainText').value,(patchNode.scope||[]).map(d=>d.name));
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    $('chainStatus').textContent=r.steps.length+' steps compiled to a candidate. Check replacement to validate with Lean.';
  }catch(e){$('chainStatus').textContent=e.message;}
};
$('inferChain').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,query=$('chainText').value,format=$('chainFormat').value,choiceVersion=draftChoiceVersion;
  $('chainBindings').replaceChildren();$('inferChain').disabled=true;
  $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));
  $('chainStatus').textContent='Inferring intermediate propositions in Lean…';
  try{
    const {steps}=parseChainInput(query,(node.scope||[]).map(d=>d.name));
    const r=await api('chain',{source:lean.value,path:node.path,steps});
    if(revision!==rev||node!==patchNode||query!==$('chainText').value||format!==$('chainFormat').value||choiceVersion!==draftChoiceVersion)return;
    if(r.status!=='inferred')throw Error('Lean did not confirm inference.');
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    for(const b of r.bindings){const row=element('div',undefined,'scopeRow');row.append(element('strong',b.name),element('code',b.type));$('chainBindings').append(row);}
    const goal=element('div',undefined,'scopeRow');goal.append(element('strong','Conclusion'),element('code',r.goal));$('chainBindings').append(goal);
    $('chainStatus').textContent='Intermediate propositions inferred by Lean. Check replacement before applying.';
  }catch(e){if(revision===rev&&node===patchNode&&query===$('chainText').value&&format===$('chainFormat').value&&choiceVersion===draftChoiceVersion)$('chainStatus').textContent=e.message;}
  finally{$('inferChain').disabled=false;}
};
function stageWitness(){
  if(!patchNode||$('witnessPair').hidden)return;
  try{
    $('patchTerm').value=witnessTerm($('witnessValue').value,$('witnessEvidence').value);
    $('patchTerm').dispatchEvent(new Event('input'));
    $('patchStatus').textContent='Witness and evidence staged together. Check the entire replacement.';
  }catch(e){
    $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('patchStatus').textContent=e.message;
  }
}
$('buildWitness').onclick=stageWitness;
for(const id of ['witnessValue','witnessEvidence'])$(id).addEventListener('input',stageWitness);
$('cancelPatch').onclick=()=>{patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;};
$('patchTerm').addEventListener('input',()=>{patchCandidate=null;$('applyPatch').disabled=true;$('patchPreview').textContent='';$('patchStatus').textContent='Replacement changed. Check it again.';});
$('checkPatch').onclick=async()=>{
  if(!patchNode||!clean())return;
  const snapshotRev=rev,node=patchNode,term=$('patchTerm').value;
  patchCandidate=null;$('applyPatch').disabled=true;$('checkPatch').disabled=true;$('patchStatus').textContent='Checking local term, rebuilt proof and exported declaration…';
  try{const r=await api('patch',{source:lean.value,path:node.path,replacement:term});
    if(snapshotRev!==rev||patchNode!==node||$('patchTerm').value!==term)return;
    if(r.status!=='checked'||!r.statementDefEq||!r.proofShapePreserved)throw Error('The server did not confirm type preservation.');
    if(r.unchanged){$('patchStatus').textContent='No structural change · original source preserved exactly.';return;}
    patchCandidate=parseLean(r.source);$('patchPreview').textContent=r.source;
    $('patchStatus').textContent='Checked by Lean · same statement type · proof structure preserved after re-elaboration.';
    $('applyPatch').disabled=false;
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('patchStatus').textContent=e.message;}
  finally{$('checkPatch').disabled=false;}
};
$('applyPatch').onclick=()=>{
  if(!patchCandidate||!clean())return;
  if(!confirm('Replace the current source with the checked term-style theorem? Export the original workspace first if you want to retain the tactic layout.'))return;
  install(patchCandidate);setView('reading');notice('Checked typed export applied. The local checker can recheck this revision.');
};
function scheduleTypedReading(){clearTimeout(liveTimer);if($('liveNarrative').checked)liveTimer=setTimeout(()=>{if(local&&clean())typedRequest('structure','reading');},400);}
$('liveNarrative').onchange=scheduleTypedReading;
async function typedRequest(mode,profile='full'){
  if(typedBusy)return;
  if(!clean()){notice('Synchronize first.',true);return;}
  const snapshotRev=rev;typedBusy=true;
  $('extractTerm').disabled=$('informath').disabled=true;
  $('typedStatus').textContent=mode==='structure'?'Elaborating trusted proof locally…':'Running separately installed Informath…';
  try{const source=lean.value;
    const reusable=mode==='structure'&&profile==='reading'&&source===lastTypedSource&&lastTypedTree;
    const r=reusable?{tree:lastTypedTree}:await api(mode,{source,profile});if(snapshotRev!==rev)return;
    if(mode==='structure'){$('typedTree').replaceChildren();patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;$('applyPatch').disabled=true;foldedPaths.clear();typedRoot=r.tree;proofIndex=indexProof(typedRoot);if(!reusable){lastTypedSource=source;lastTypedProfile=profile;lastTypedTree=r.tree;}$('typedNarrative').classList.remove('staleReading');$('typedTree').classList.remove('staleReading');showTypedNarrative();renderTyped(r.tree,$('typedTree'));$('typedStatus').textContent='Extracted from Lean elaboration. Tree is depth-limited; inspect the original proof separately.'+(profile==='reading'?' Live reading: alternative search deferred.':'');}
    else{$('informathOutput').textContent=r.narrative;$('typedStatus').textContent='Informath output · alignment not certified.';}
  }catch(e){if(snapshotRev===rev)$('typedStatus').textContent=e.message;}
  finally{typedBusy=false;$('extractTerm').disabled=$('informath').disabled=false;if(snapshotRev!==rev&&$('liveNarrative').checked)scheduleTypedReading();}
}
$('extractTerm').onclick=()=>typedRequest('structure');$('informath').onclick=()=>typedRequest('informath');
async function ai(mode){if(!clean()){notice('Synchronize first.',true);return;}if(mode==='propose'&&!notes.value.trim()){notice('Enter a mathematical argument first.',true);return;}if(!confirm('Send the current Lean proof and notes to your configured AI provider?'))return;const snapshotRev=rev,snapshotNotes=notesRev;candidate=null;narrative=null;$('accept').disabled=$('useNarrative').disabled=true;$('propose').disabled=$('explain').disabled=true;$('proposal').textContent='Requesting unverified output…';try{const r=await api(mode,{source:lean.value,prose:notes.value});if(snapshotRev!==rev||snapshotNotes!==notesRev)return;if(mode==='explain'){narrative=r.narrative;$('proposal').textContent=narrative;$('useNarrative').disabled=false;notice('AI explanation · unverified.');return;}const next=parseLean(r.source);if(!sameStatement(ir,next))throw Error('Theorem header or environment changed.');candidate=next;$('proposal').textContent=r.source;$('accept').disabled=false;notice('Unverified proposal · review before applying and checking.');}catch(e){if(snapshotRev===rev&&snapshotNotes===notesRev){$('proposal').textContent=e.message;notice('AI unavailable or rejected.',true);}}finally{$('propose').disabled=$('explain').disabled=false;}}
$('propose').onclick=()=>ai('propose');$('explain').onclick=()=>ai('explain');$('accept').onclick=()=>{if(candidate&&clean()&&confirm('Apply the proposed Lean source? Review before running Lean.'))install(candidate);};
$('useNarrative').onclick=()=>{if(narrative)appendNotes('### AI explanation — unverified\n\n'+narrative);};
function theme(t){document.documentElement.dataset.theme=t;$('theme').textContent=t==='dark'?'Light mode':'Dark mode';try{localStorage.setItem(THEME,t);}catch{}}
$('theme').onclick=()=>theme(document.documentElement.dataset.theme==='dark'?'light':'dark');
try{theme(localStorage.getItem(THEME)||'light');}catch{theme('light');}
initMathDocument();
try{const saved=localStorage.getItem(KEY);if(saved)loadWorkspace(JSON.parse(saved));else{name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source));}}catch(e){name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source),{save:false});notice('Saved workspace could not be restored: '+e.message+'. Original storage retained until the next edit.',true);}

setView('document');
if(local){
  fileWorkspace=connectFileWorkspace({
    api,element,
    editor:leanFile=>leanFile?lean:$('mathDocument'),
    activate(path,source,pair){
      if(!fileWorkspace.activePath()&&!projectActive&&!mayReplace())return false;
      openEditableFile(path,source,{mounted:true,pair});
      return true;
    },
    showReading(content){
      $('mathDocument').value=content;
      refreshMathDocument();
      setView('document');
      setMathDocumentMode('preview');
    },
    async markdownCandidate(source,{signal}={}){
      const plan=nativeDraftPlan(source);
      if(!plan)return deterministicExport(source);
      const checked=await api('draft-discourse',{plan},{signal});
      const result=nativeDraftResult(source,plan,checked);
      return result.readyToLoad?result.candidateSource:null;
    },
    captureDocument(){
      if(!mathFormalizationResult||mathFormalizationSourceSnapshot!==$('mathDocument').value)return null;
      const loaded=mathFormalizationResult===mathFormalizationLoadedResult;
      return {result:mathFormalizationResult,loaded,leanSource:loaded?lean.value:null};
    },
    restoreDocument({result,loaded,leanSource}){
      mathFormalizationSourceSnapshot=$('mathDocument').value;
      if(loaded){
        mathFormalizationLoadedResult=result;
        lean.value=leanSource;
        lean.readOnly=false;
        $('codeFilename').textContent=fileWorkspace.activePath().replace(/\.[^.]+$/u,'.lean')+' (candidate)';
        const verification=result.verification;
        const passed=['passed','passed_with_axioms'].includes(verification?.status);
        state('verifyState',passed?'Lean passed · previous check':verification?.status==='not_checked'?'Not checked':verification?.status||'Not checked',passed?'pass':'');
        $('output').textContent=verification?.output||'Run the Lean checker for this revision.';
        dirty();
      }
      renderMathFormalization(result);
    },
    showState(leanFile,unsaved){
      state('saveState',unsaved?'Unsaved file':'Saved to disk',unsaved?'dirty':'pass');
      state(leanFile?'leanDirty':'proseDirty',unsaved?'Edited':'Saved',unsaved?'dirty':'pass');
    },
    download,
    jumpTo(leanFile,line){
      const field=leanFile?lean:$('mathDocument');
      if(!leanFile)setMathDocumentMode('split');
      const lines=field.value.split('\n');
      const index=Math.min(line,lines.length)-1;
      const start=lines.slice(0,index).reduce((sum,text)=>sum+text.length+1,0);
      field.focus();
      field.setSelectionRange(start,start+lines[index].length);
      if(leanFile){field.scrollTop=Math.max(0,(index-2)*23);gutter();}
    },
    language:()=>$('typedLanguage').value,
  });
}else $('fileWorkspace').hidden=true;

$('envState').textContent=local?'Local workspace':'Static demo · checker and AI require local server';
ui.refresh();
if(!local){$('collapseProof').disabled=true;$('expandProof').disabled=true;$('narrativeStyle').disabled=true;showStaticNarrative();$('liveNarrative').disabled=true;$('liveInterpret').disabled=true;for(const id of ['check','propose','explain','extractTerm','informath','inferChain','findRules','checkPatch','completeLean','formalizeMathDocument']){$(id).disabled=true;$(id).title='Start the local Python server to use this feature.';}$('output').textContent='Browser-only demo. To verify in Lean or use AI, clone the repository and run python server.py.';state('verifyState','Local server required');}
// Same-origin data generated by the Pages build. No user source is sent to a server.
if(!local)fetch(new URL('./demo-proof-trees.json',import.meta.url)).then(async response=>{
  if(!response.ok)return;
  const data=await response.json();
  if(data.schema!==1||!Array.isArray(data.entries)||typeof data.toolchain!=='string')return;
  staticToolchain=data.toolchain;
  for(const entry of data.entries)if(EXAMPLES.some(e=>e.source===entry.source)&&entry.tree&&typeof entry.tree.kind==='string')staticProofs.set(entry.source,entry.tree);
  showStaticNarrative();
}).catch(()=>{/* Authored, explicitly uncertified fallback remains available. */});
document.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='s'){e.preventDefault();persist();notice('Workspace saved locally. Export for a portable backup.');}});
+x.math+'
$('file').onchange=async()=>{try{const f=$('file').files[0];if(!f||!mayReplace())return;fileWorkspace?.detach();if(f.size>1024*1024)throw Error('File exceeds 1 MiB.');const s=await f.text();if(f.name.endsWith('.json'))loadWorkspace(JSON.parse(s));else if(/\.(?:md|markdown)$/i.test(f.name)){if(s.length>262144)throw Error('Math document exceeds 256 KiB.');name=f.name;$('mathDocument').value=s;notes.value='';exploration=emptyExploration();wording=[];mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;drawExploration();install(parseLean('theorem imported_document : True := by\n  ?_\n'));refreshMathDocument();setView('document');notice('Markdown opened as an editable mathematical document. Its prose has not been translated into Lean.');}else{
    let parsed;
    try{parsed=parseLean(s.replace(/\r\n/g,'\n'));}catch{}
    if(parsed){name=f.name;notes.value='';exploration=emptyExploration();wording=[];drawExploration();install(parsed);setView('reading');}
    else{openEditableFile(f.name,s);notice('Lean source opened as an independent draft.');}
  }}catch(e){notice(e.message,true);}finally{$('file').value='';}};
function openEditableFile(path,source,{mounted=false,pair=null}={}){
  fileWorkspace?.detach();
  if(projectActive)leaveProjectReader();
  const leanFile=/\.lean$/i.test(path);
  name=path;
  notes.value='';exploration=emptyExploration();wording=[];
  mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;
  $('mathDocument').value=leanFile?(pair?.content||''):source;
  drawExploration();
  install(parseLean('theorem file_placeholder : True := by\n  ?_\n'),{save:false});
  document.body.classList.add('file-editor');
  $('mathDocument').readOnly=mounted&&leanFile;
  lean.value=leanFile?source:(pair?.content||'');
  lean.readOnly=mounted&&!leanFile&&!!pair;
  if(leanFile){
    mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
    $('codeFilename').textContent=path;
  }else{
    $('codeFilename').textContent=pair?.path||path.replace(/\.[^.]+$/u,'.lean');
    if(pair)mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
  }
  $('theoremName').textContent=path;
  $('theoremMeta').textContent='';
  $('docname').textContent=path;
  state('saveState',mounted?'Connected file':'Local draft');
  state('verifyState',local?'Not checked':'Local server required');
  $('output').textContent='Run the Lean checker for this revision.';
  refreshMathDocument();
  dirty();
  setView('document');
  setMathDocumentMode('source');
  if(mounted)notice('');
  else persist();
}

function download(content,filename,type){const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([content],{type}));a.download=filename;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);}
$('download').onclick=()=>download(lean.value,'proof.lean','text/plain');
$('saveDoc').onclick=()=>download(JSON.stringify(snapshot(base,{lean:lean.value,prose:prose.value},notes.value,name,exploration,wording,$('mathDocument').value,!!mathFormalizationLoadedResult),null,2),'proof.leanduet.json','application/json');
$('exportNotes').onclick=()=>download(notes.value+(exploration.items.length?'\n\n## Working objects (unverified)\n\n'+explorationMarkdown(exploration):''),'exploration.md','text/markdown;charset=utf-8');
function drawExploration(){
  const target=$('exploreObjects');target.replaceChildren();
  for(const item of exploration.items){
    const detail=document.createElement('details');detail.className='exploreObject';
    const summary=document.createElement('summary');
    const title=()=>{const current=exploration.items.find(x=>x.id===item.id);summary.textContent='#'+item.id+' '+(current.label||'(untitled)')+' · '+current.state+' · unverified';};
    title();detail.append(summary);
    const refs=element('p','','hint');
    const showRefs=()=>{const current=exploration.items.find(x=>x.id===item.id);refs.textContent=referencedObjects(exploration,current).map(r=>'#'+r.id+(r.present?'':' (not recorded)')).join(', ');};
    function edit(key,value){try{exploration=updateObject(exploration,item.id,{[key]:value});title();showRefs();persist();}catch(e){$('objectStatus').textContent=e.message;}}
    function field(label,key,multi,max){
      const wrapper=document.createElement('label');wrapper.className='objectField';wrapper.append(document.createTextNode(label));
      const input=document.createElement(multi?'textarea':'input');input.value=item[key];input.maxLength=max;input.spellcheck=false;input.setAttribute('aria-label','#'+item.id+' '+label);input.oninput=()=>edit(key,input.value);wrapper.append(input);detail.append(wrapper);
    }
    field('Name or notation','label',false,256);
    field('Expression / provisional definition','expression',true,12000);
    field('Why it might work or fail','comment',true,12000);
    field('Related objects (free text, e.g. #1, #3)','links',false,1000);
    showRefs();detail.append(refs);
    const label=element('label','Research status (your assessment)','objectField'),select=document.createElement('select');
    for(const status of ['idea','working','doubtful','discarded']){const option=element('option',status);option.value=status;select.append(option);}
    select.value=item.state;select.setAttribute('aria-label','#'+item.id+' Research status');select.onchange=()=>edit('state',select.value);label.append(select);detail.append(label);
    const row=element('div',undefined,'panelactions exploreActions');
    const copy=element('button','Append to notes');copy.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);appendNotes(explorationMarkdown({schema:1,next:exploration.next,items:[current]}));};
    const alternative=element('button','Try an alternative');alternative.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);newObject({label:current.label,expression:current.expression,links:'#'+item.id,comment:'Alternative to #'+item.id});};
    const stage=element('button','Try as goal');stage.onclick=()=>{
      const current=exploration.items.find(x=>x.id===item.id);
      stageExplorationFormula(current.expression,'objectStatus');
    };
    row.append(copy,alternative,stage);detail.append(row);target.append(detail);
  }
}
function newObject(initial={}){
  try{exploration=addObject(exploration,initial);drawExploration();const last=$('exploreObjects').lastElementChild;if(last){last.open=true;last.querySelector('input').focus();}persist();$('objectStatus').textContent='Working object recorded. No mathematical validity is implied.';}
  catch(e){$('objectStatus').textContent=e.message;}
}
$('addObject').onclick=()=>newObject();
$('captureObject').onclick=()=>newObject({expression:notes.value.slice(notes.selectionStart,notes.selectionEnd)});
drawExploration();
let offlineTerm=null;
function refreshOffline(){
 const out=$('offlineResult');out.replaceChildren();offlineTerm=null;$('saveDraftFragment').disabled=true;
 try{
   const scope=$('offlineScope').value.trim().split(/\s+/).filter(Boolean);
   if(scope.length>128||scope.some(s=>!/^[A-Za-z_][A-Za-z0-9_']{0,63}$/.test(s)))throw Error('Enter up to 128 simple Lean context names.');
   const r=offlineSession.evaluate($('offlineDraft').value,scope);
   for(const row of r.rows){
     const p=element('div',undefined,'ruleResult');p.append(element('small','Line '+row.line+' · '+row.status+(row.proofStatus?' · '+row.proofStatus:'')),element('span',row.raw));appendResolutionStatus(p,row);
     if(row.reason)p.append(element('small',row.reason));out.append(p);
   }
   if(r.term){offlineTerm=r.term;out.append(element('p','Candidate fragment · not checked','hint'),element('pre',r.term));$('saveDraftFragment').disabled=false;}
 }catch(e){out.append(element('p',e.message));}
}
$('offlineDraft').oninput=refreshOffline;$('offlineScope').oninput=refreshOffline;
$('copyNotesToDraft').onclick=()=>{const selected=notes.value.slice(notes.selectionStart,notes.selectionEnd);$('offlineDraft').value=(selected||notes.value).slice(0,12000);refreshOffline();};
$('saveDraftFragment').onclick=()=>{if(offlineTerm)download(offlineTerm+'\n','candidate-fragment.lean','text/plain;charset=utf-8');};
function refreshStage(){
  $('stageFormula').disabled=!(patchNode&&typedRoot&&clean()&&patchNode.kind!=='witness'&&notes.selectionStart!==notes.selectionEnd);
}
for(const evt of ['select','keyup','mouseup','focus'])notes.addEventListener(evt,refreshStage);
function appendNotes(text){
  const separator=notes.value&&!notes.value.endsWith('\n\n')?(notes.value.endsWith('\n')?'\n':'\n\n'):'';
  notes.value+=separator+text;
  notes.dispatchEvent(new Event('input'));
}
$('noteGoal').onclick=()=>{
  if(!patchNode||!typedRoot||!clean())return;
  const n=patchNode;
  const context=(n.scope||[]).map(d=>d.name+' : '+d.type).join('\n');
  appendNotes('### Goal snapshot — unverified notes\n\n'+
    'Source: '+name+' · '+n.path+'\n\n'+(context?'Context:\n'+context+'\n\n':'')+
    'Goal:\n'+n.type+'\n\nIdeas:\n');
  setView('notes');notes.focus();notes.setSelectionRange(notes.value.length,notes.value.length);
};
$('stageFormula').onclick=()=>stageExplorationFormula(notes.value.slice(notes.selectionStart,notes.selectionEnd),'exploreStatus');
function stageExplorationFormula(raw,statusId){
  if(!patchNode||!typedRoot||!clean()||patchNode.kind==='witness'){
    $(statusId).textContent='Select a typed proof goal first. Your working expression is retained.';return;
  }
  const selected=raw.trim();
  try{
    if(!((selected.startsWith('$')&&selected.endsWith('$'))||(selected.startsWith('\\(')&&selected.endsWith('\\)'))||(selected.startsWith('\\[')&&selected.endsWith('\\]'))))throw Error('Select one delimited LaTeX formula, not the entire argument.');
    compileFormula(selected);
    $('formulaGoal').value=selected;$('formulaGoal').dispatchEvent(new Event('input'));
    $('ruleStatus').textContent='Staged from exploration. Find typed proofs to check the goal in Lean.';
    $(statusId).textContent='Formula staged; working objects, notes and Lean source are unchanged.';
    setView('typed');$('formulaGoal').focus();
  }catch(e){$(statusId).textContent='Not staged: '+e.message+' Your exploration is unchanged.';}
}
let completionVersion=0;
function hideCompletion(){completionVersion++;$('completionPanel').hidden=true;}
$('closeCompletion').onclick=hideCompletion;
lean.addEventListener('input',hideCompletion);
lean.addEventListener('keydown',e=>{
  if(e.ctrlKey&&e.code==='Space'&&local){e.preventDefault();$('completeLean').click();}
  if(e.key==='Escape')hideCompletion();
});
$('completeLean').onclick=async()=>{
  if(!local||lean.readOnly)return;
  if(lean.selectionStart!==lean.selectionEnd){notice('Place the cursor at a single completion position.',true);return;}
  const source=lean.value,cursor=lean.selectionStart,version=++completionVersion;
  $('completionPanel').hidden=false;$('completionItems').replaceChildren();$('completionStatus').textContent='Requesting native Lean language-server completion…';
  try{
    const r=await api('completion',{source,...positionAt(source,cursor)});
    if(version!==completionVersion||source!==lean.value)return;
    $('completionStatus').textContent=r.items.length?r.items.length+' suggestions from Lean LSP · select to insert.':'No completion suggestions at this position.';
    for(const item of r.items){
      const b=element('button',item.label,'completionItem');if(item.detail)b.title=item.detail;
      b.onclick=()=>{
        if(lean.readOnly)return;
        if(version!==completionVersion||source!==lean.value||lean.selectionStart!==cursor||lean.selectionEnd!==cursor){hideCompletion();notice('Source or cursor changed. Request completion again.',true);return;}
        try{const e=completionEdit(source,cursor,item);lean.setRangeText(e.text,e.start,e.end,'end');lean.dispatchEvent(new Event('input'));lean.focus();}
        catch(err){$('completionStatus').textContent=err.message;}
      };
      $('completionItems').append(b);
    }
  }catch(e){if(version===completionVersion)$('completionStatus').textContent=e.message;}
};
async function api(path,payload,{signal}={}){const r=await fetch('/api/'+path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload),...(signal?{signal}:{})});if(!r.headers.get('content-type')?.includes('application/json'))throw Error('Local backend not available. Start python server.py.');const d=await r.json();if(!r.ok)throw Error(d.error||'Request failed');return d;}
function leanCheckOutput(result,includeAxiomAudit){
  let output=typeof result.output==='string'?result.output:'';
  if(includeAxiomAudit)output=output.replace(/^[ \t]*LEANDUET_FORMALIZATION_AXIOM_AUDIT[ \t]*$/gmu,'').trim();
  if(includeAxiomAudit){
    const completed=['passed','passed_with_axioms','passed_with_sorryAx'].includes(result.status);
    const axioms=Array.isArray(result.axioms)?result.axioms:[];
    const summary=completed?(axioms.length?axioms.join(', '):'none'):'audit incomplete';
    output+=(output?'\n':'')+'Transitive axioms: '+summary;
  }
  return output||'(no diagnostics)';
}
$('check').onclick=async()=>{const loaded=mathFormalizationLoadedResult,auditCurrent=!!loaded&&!loaded.rawFile;if(!clean()&&!loaded){notice('Synchronize first.',true);return;}if(loaded?.rawFile&&!confirm('Run this trusted file through Lean?'))return;if(auditCurrent&&!confirm('This runs the current independently edited Lean source in the local Lean toolchain and prints the transitive axioms of recognized theorem declarations. Review the code first; Lean elaborators and tactics are not sandboxed. Continue?'))return;const snapshotRev=rev,requestId=++checkGeneration,controller=new AbortController();checkController=controller;$('check').disabled=true;state('verifyState','Checking…');$('output').textContent='Running Lean…';try{const payload={source:lean.value,...(auditCurrent?(lean.value===loaded.candidateSource?{auditDeclarations:(loaded.declarations||[]).map(item=>item.name)}:{auditCurrentSource:true}):{})};const r=await api('check',payload,{signal:controller.signal});if(snapshotRev!==rev||requestId!==checkGeneration)return;const checkedOutput=leanCheckOutput(r,auditCurrent);$('output').textContent=checkedOutput;const passed=['passed','passed_with_axioms'].includes(r.status);state('verifyState',r.status==='passed_with_sorryAx'?'Lean accepted · sorryAx dependency':passed?'Lean passed':r.status,passed?'pass':'dirty');notice('Lean check: '+r.status,!passed);if(auditCurrent&&loaded===mathFormalizationLoadedResult){loaded.verification={status:r.status,output:checkedOutput,axioms:r.axioms||[],axiomsByDeclaration:r.axiomsByDeclaration||{}};if(loaded===mathFormalizationResult)renderMathFormalization(loaded);}}catch(e){if(snapshotRev===rev&&requestId===checkGeneration){state('verifyState','Unavailable','dirty');$('output').textContent=e.message;notice('Checker unavailable: '+e.message,true);}}finally{if(requestId===checkGeneration){if(checkController===controller)checkController=null;$('check').disabled=false;}}};

function traceGoalText(goals){
  if(!goals.length)return ui.t('No goals remain.');
  return goals.map((goal,index)=>{
    const context=(goal.localContext||[]).map(decl=>decl.name+' : '+decl.type).join('\n');
    return 'Goal '+(index+1)+': '+goal.target+(context?'\n'+ui.t('Local context')+':\n'+context:'');
  }).join('\n\n');
}
function renderTacticTrace(result){
  const root=$('tacticTrace');root.replaceChildren();
  const tactics=Array.isArray(result?.tactics)?result.tactics:[];
  if(!tactics.length){root.append(element('li',ui.t('No tactic entries were recorded for this proof.')));return;}
  for(const tactic of tactics){
    const item=element('li',undefined,'traceStep');
    const range=tactic.sourceRange;
    if(range){
      item.append(element('div',ui.t('Source range')+': '+ui.t('line')+' '+range.start.line+':'+range.start.column+'–'+range.end.line+':'+range.end.column+' · '+ui.t('UTF-8 byte range')+' ['+range.startByte+', '+range.endByte+')','traceRange'));
    }
    item.append(element('pre',tactic.syntax||'','traceSyntax'));
    item.append(element('h4',ui.t('Goals before')));
    item.append(element('pre',traceGoalText(tactic.goalsBefore||[]),'traceGoals'));
    item.append(element('h4',ui.t('Goals after')));
    item.append(element('pre',traceGoalText(tactic.goalsAfter||[]),'traceGoals'));
    const locals=[...new Set((tactic.referencedLocals||[]).map(ref=>ref.name))];
    const declarations=[...new Set(tactic.referencedDeclarations||[])];
    const references=[...locals,...declarations];
    if(references.length)item.append(element('p',ui.t('Recorded references')+': '+references.join(', '),'traceReferences'));
    if(tactic.opaque)item.append(element('p',ui.t('No child TermInfo expression was recorded; this tactic maps to its whole source range.'),'hint'));
    else if((tactic.termInfoCount||0)>0)item.append(element('p',ui.t('TermInfo was recorded; this is not necessarily a complete dependency list.'),'hint'));
    root.append(item);
  }
}
$('traceProof').onclick=async()=>{
  if(!local){$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');return;}
  const snapshotRev=rev,source=lean.value,button=$('traceProof');
  button.disabled=true;$('traceStatus').textContent=ui.t('Tracing this revision in Lean…');
  try{
    const result=await api('trace',{source});
    if(snapshotRev!==rev)return;
    lastTacticTrace=result;renderTacticTrace(result);
    $('traceStatus').textContent=ui.t(result.tactics?.length?"Captured tactic trace from Lean's elaboration.":"Lean returned no tactic information for this proof.");
  }catch(error){
    if(snapshotRev===rev){$('tacticTrace').replaceChildren();$('traceStatus').textContent=error.message;}
  }finally{button.disabled=false;}
};
if(!local){$('traceProof').disabled=true;$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');}

function renderTyped(node,container,depth=0){
  if(!node||typeof node.kind!=='string'||depth>12)return;
  const block=element('details',undefined,'typedNode');block.open=depth<3;
  if(typeof node.path==='string')block.dataset.proofPath=node.path;
  const title=element('summary');
  const label={assume:'Assume',introduce:'Introduce',apply:'Apply',let:'Establish local binding',hypothesis:'Use hypothesis',reference:'Use declaration',opaque:'Opaque term',witness:'Choose witness'}[node.kind]||node.kind;
  title.append(element('strong',label+(node.binder?' '+node.binder:node.reference?' '+node.reference:'')));
  block.append(title);
  if(node.editable&&node.path&&local&&!projectActive){const edit=element('button',node.kind==='witness'?'Replace witness':'Replace this proof','typedEdit');edit.onclick=()=>openPatch(node);block.append(edit);}
  const typ=element('div',undefined,'typedType');typ.append(element('span','Type / conclusion','eyebrow'));typ.append(element('code',node.type||''));block.append(typ);
  if(node.binderType)block.append(element('code','Binder: '+node.binderType));
  if(node.referenceType)block.append(element('code','Reference type: '+node.referenceType));
  const term=element('details');term.append(element('summary','Elaborated term'));term.append(element('pre',node.term||''));block.append(term);
  for(const child of node.children||[])renderTyped(child,block,depth+1);
  container.append(block);
}
function findTypedNode(root,path){
  if(!root)return null;
  if(root===typedRoot&&proofIndex)return proofIndex.find(path);
  if(root.path===path)return root;
  for(const child of root.children||[]){const found=findTypedNode(child,path);if(found)return found;}
  return null;
}
// Only exact, synchronized built-in source gets an offline authored reading.
function showStaticNarrative(){
  const target=$('typedNarrative'), treeContainer=$('typedTree');target.replaceChildren();treeContainer.replaceChildren();
  target.classList.remove('staleReading');treeContainer.classList.remove('staleReading');
  const lang=$('typedLanguage').value;
  const source=base&&clean()?lean.value:null;
  const cached=staticProofs.get(source);
  if(cached){
    $('typedStatus').textContent='Build-time Lean extraction · exact built-in source · no live checking.';
    target.append(element('div',ui.t('BUILD-TIME LEAN EXTRACTION · READ-ONLY'),'eyebrow'));
    target.append(element('p',staticToolchain,'hint'));
    for(const row of narrate(cached,lang,{style:'detail'})){
      const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
      line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
      if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
      target.append(line);
    }
    renderTyped(cached,treeContainer);
    return;
  }
  const authored=source?authoredNarrative(source,lang):null;
  $('typedStatus').textContent=authored?'Static example · authored reading, not an elaborated proof tree.':'Static demo: select a built-in example for multilingual reading; arbitrary proof extraction requires local Lean.';
  if(!authored)return;
  target.append(element('div',ui.t('AUTHORED EXAMPLE · NOT VERIFIED'),'eyebrow'));
  const statement=element('p');appendNarrative(statement,authored.statement);target.append(statement);
  for(const [line,parts] of Object.entries(authored.steps)){
    const row=element('div',undefined,'derivedStep');
    row.append(element('span',line+' ','inferenceNumber'));appendNarrative(row,parts);target.append(row);
  }
}
function refreshAuthoredReading(){
  if(!ir)return;
  const lang=$('typedLanguage').value, authored=authoredNarrative(renderLean(ir),lang);
  if(!authored)return;
  const statement=$('statement');statement.replaceChildren();appendNarrative(statement,authored.statement);
  for(const n of ir.nodes){
    const content=document.querySelector('#reading [data-node="'+n.id+'"] .steptext');
    if(content&&authored.steps[n.leanLine]){content.replaceChildren();appendNarrative(content,authored.steps[n.leanLine]);}
  }
  $('narrativeStatus').textContent=['en','zh','ja'].includes(lang)?'Authored example · alignment not formally certified':'Authored example · English fallback for this language pack.';
}
function showTypedNarrative(){
  if(projectExtracted){showProjectTypedNarrative();return;}
  if(!local){showStaticNarrative();return;}
  const target=$('typedNarrative');target.replaceChildren();if(!typedRoot)return;
  target.append(element('div','DERIVED READING · TYPE-DRIVEN','eyebrow'));
  const wordingByKey=new Map(wording.map(a=>[a.anchor,a.text]));
  const detached=wording.filter(a=>!proofIndex.unique(a.anchor));if(detached.length){const details=element('details');details.append(element('summary',detached.length+' detached author annotation(s)'));for(const a of detached){const p=element('p',a.path+' · '+a.text);const b=element('button','Copy to exploration');b.onclick=()=>appendNotes('Detached wording: '+a.text);const attach=element('button','Reattach to selected step');attach.type='button';
    attach.onclick=()=>{
     if(!patchNode||!clean()||proofIndex?.find(patchNode.path)!==patchNode){notice('Select a current proof step before reattaching wording.',true);return;}
     try{
      wording=reattachWording(wording,typedRoot,a.anchor,patchNode);
      $('wordingInput').value=wordingFor(typedRoot,patchNode,wording);
      $('wordingStatus').textContent='Reattached by author; Lean unchanged.';
      showTypedNarrative();persist();notice('Author wording reattached without changing Lean.');
     }catch(e){notice(e.message,true);}
    };
    p.append(b,attach);details.append(p);}target.append(details);}
  for(const row of narrate(typedRoot,$('typedLanguage').value,{collapsed:foldedPaths,counts:proofIndex.counts,style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
    const lang=$('typedLanguage').value;
    if(row.foldable){
      const toggle=element('button',row.folded?'▸':'▾','proofDisclosure');
      toggle.setAttribute('aria-expanded',String(!row.folded));
      toggle.setAttribute('aria-label',(row.folded?'Expand ':'Collapse ')+row.path);
      toggle.onclick=()=>{if(row.folded)foldedPaths.delete(row.path);else foldedPaths.add(row.path);showTypedNarrative();};
      line.append(toggle);
    }
    const owner=findTypedNode(typedRoot,row.path);const authored=proofIndex.wording(owner,wordingByKey);if(row.stepLabel)line.append(element('span',row.stepLabel+' ','inferenceNumber'));if(authored)line.append(element('span',authored+' ','authorWording'));line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
    if(row.bindingValue){line.append(document.createTextNode(' := '));formula(line,row.bindingValue);}
    if(row.premises?.length){const premises=element('div',undefined,'narrativePremises');premises.append(element('span',({en:'Premises shown:',zh:'所用前提：',ja:'表示された前提：'})[lang]||'Premises shown:'));for(const p of row.premises){const detail=element('span',p.label||p.term||p.type,'premiseRef');detail.title=p.type;if(p.path)detail.dataset.proofPath=p.path;premises.append(detail);}line.append(premises);}
    if(row.folded)line.append(element('span',' · '+row.hiddenCount+' '+phrase(lang,'hidden'),'foldCount'));
    if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    if(local&&row.editable){
      const node=findTypedNode(typedRoot,row.path);
      if(node){
        const lang=$('typedLanguage').value;
        const edit=element('button',phrase(lang,'edit'),'narrativeEdit');
        edit.dataset.proofPath=row.path;
        edit.onclick=()=>{if(findTypedNode(typedRoot,row.path)===node)openPatch(node);};
        line.append(edit);
      }
    }
    target.append(line);
  }
}
function showProjectTypedNarrative(){
  const {row,result}=projectExtracted,target=$('typedNarrative'),lang=$('typedLanguage').value;target.replaceChildren();
  target.append(element('div','LEAN-ELABORATED IMPORTED DECLARATION · READ-ONLY','eyebrow'));
  target.append(element('p',`从 ${result.source.module} 的 Lean elaboration 读取 ${row.qualifiedName} 的实际证明项。下列叙述按类型与证明项结构生成；tactic 代码通常已被 elaborator 展开或压缩，不能据此恢复作者原来的逐步论述。下方的源码观察来自 Lean InfoTree，独立于证明项的结构化解读。`,'hint'));
  if(result.proofStatus==='contains_sorryAx')target.append(element('p','未完成证明义务：传递公理列表含 sorryAx。该声明不能表述为已完成的实质证明。','projectWarning'));
  const axioms=element('details',undefined,'projectAxioms');const summary=element('summary',`Lean 报告的传递公理 (${result.axioms.length})`);axioms.append(summary);
  axioms.append(element('code',result.axioms.length?result.axioms.join(', '):'[]'));target.append(axioms);
  if(projectExtracted.narrative){
    const draft=projectExtracted.narrative,section=element('section',undefined,'projectNarrativeDraft');
    section.append(element('div','AI 草稿 · Lean 证据链接 · 数学叙事忠实度未验证','eyebrow'));
    section.append(element('strong',draft.title||`${row.qualifiedName} · 中文阅读草稿`));
    section.append(element('p','这是基于所选源码、Lean 证明项、InfoTree 目标观察和传递公理生成的待审稿。引文可跳转到对应证据；引文存在不等于中文解释已被形式化验证。','hint'));
    for(const paragraph of draft.paragraphs||[]){
      const item=element('p',paragraph.text,'projectNarrativeParagraph');
      item.dataset.grounding=paragraph.grounding;
      for(const id of paragraph.evidence||[]){
        const ref=(draft.evidenceCatalog||[]).find(entry=>entry.id===id);if(!ref)continue;
        const button=element('button',narrativeEvidenceLabel(ref),'projectNarrativeEvidence');button.type='button';
        button.onclick=()=>selectProjectNarrativeEvidence(ref);item.append(' ',button);
      }
      section.append(item);
    }
    if(draft.coverage?.partial)section.append(element('p','证据输入经过截断或省略；当前内容只是阶段性提纲。','projectWarning'));
    for(const limitation of draft.limitations||[])section.append(element('small',limitation,'projectNarrativeLimitation'));
    target.append(section);
  }
  if(lang==='zh'&&projectSourceTrace)appendProjectTraceReading(target,projectSourceTrace);
  for(const step of narrate(result.tree,lang,{style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(step.depth,6)*9+'px';
    line.append(document.createTextNode(step.phrase+' '));formula(line,step.expr);
    const referenced=step.reference&&projectDeclarationsByName.get(step.reference);
    if(referenced){const jump=element('button',`源码 ${referenced.qualifiedName} · ${referenced.path}:${referenced.line}`,'projectReferenceJump');jump.type='button';jump.dataset.projectReference=referenced.qualifiedName;jump.onclick=()=>{projectSelection={path:referenced.path,declaration:referenced};clearProjectExtraction();renderProjectNavigation();showProjectDeclaration(referenced);loadProjectFile(referenced.path,referenced);setView('project');notice(`已跳转至 ${referenced.qualifiedName} 的源码声明。`);};line.append(jump);}
    if(step.truncated||step.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    target.append(line);
  }
}
function appendProjectTraceReading(target,trace){
  const tactics=trace.tactics.filter(tactic=>tactic.sourceRange&&tactic.goalsBefore?.length);
  if(!tactics.length)return;
  const section=element('section',undefined,'projectTraceReading');
  section.append(element('h3','原源码中的目标与局部上下文'));
  const seen=new Set();
  for(const tactic of tactics){
    const range=tactic.sourceRange;
    const key=range.startByte+':'+range.endByte;
    if(seen.has(key))continue;
    seen.add(key);
    const step=element('details',undefined,'derivedStep');
    const snippet=(tactic.syntax||'').trim().split('\n')[0].slice(0,100);
    step.append(element('summary',`第 ${range.start.line} 行 · ${snippet}`));
    const jump=element('button','定位原 Lean','projectTraceLink');
    jump.type='button';
    jump.onclick=()=>selectProjectTraceRange(range);
    step.append(jump);
    for(const goal of tactic.goalsBefore){
      const before=element('p','当前目标：');
      formula(before,goal.target);
      step.append(before);
      if(goal.localContext?.length){
        const locals=element('details');
        locals.append(element('summary','此目标的局部上下文'));
        for(const entry of goal.localContext){
          const binding=element('div',entry.name+'：');
          formula(binding,entry.type);
          locals.append(binding);
        }
        step.append(locals);
      }
    }
    const after=tactic.goalsAfter||[];
    if(after.length){
      const remaining=element('div','执行后剩余目标：');
      for(const goal of after){const line=element('div');formula(line,goal.target);remaining.append(line);}
      step.append(remaining);
    }else step.append(element('p','执行后没有剩余目标。'));
    const refs=[...(tactic.referencedDeclarations||[]),...(tactic.referencedLocals||[]).map(local=>local.name)];
    if(refs.length)step.append(element('p','Lean 记录的引用：'+refs.join('、')));
    section.append(step);
  }
  target.append(section);
}
function narrativeEvidenceLabel(ref){
  if(ref.kind==='selected-source')return `定理源码 ${ref.path||''}`;
  if(ref.id?.startsWith('term:'))return `Lean 项 ${ref.path||ref.id.slice(5)}`;
  const line=ref.sourceRange?.start?.line;
  return `InfoTree 源码${line?` L${line}`:''}`;
}
function selectProjectNarrativeEvidence(ref){
  if(ref.id?.startsWith('term:')){focusProjectProofNode(ref.path||ref.id.slice(5));return;}
  if(ref.sourceRange){selectProjectTraceRange(ref.sourceRange);notice('已定位到被引用的 Lean 源码证据。');return;}
  notice('该证据没有可映射到原文件的源码范围。',true);
}
async function draftProjectNarrative({consented=false}={}){
  if(!projectExtracted||!local){notice('请先通过本地项目后端提取一个 Lean 定理。',true);return;}
  const {row}=projectExtracted;
  if(!consented&&!confirm('将只把当前所选定理的源码片段、Lean 证明项、InfoTree 目标观察和公理清单发送给本地配置的 AI 服务。不会发送项目其他文件。AI 中文叙事未经形式化验证，继续吗？'))return;
  const file=projectIndex?.filesByPath.get(row.path);if(!file){notice('所选项目源码已不可用，请重新打开项目。',true);return;}
  const button=$('draftProjectNarrative'),generation=projectGeneration;button.disabled=true;$('typedStatus').textContent='正在重新提取所选源码与 Lean 证据，并请求一份带可跳转引文的中文阅读草稿…';
  try{
    const digest=await crypto.subtle.digest('SHA-256',await file.arrayBuffer());
    const sha256=Array.from(new Uint8Array(digest),byte=>byte.toString(16).padStart(2,'0')).join('');
    if(generation!==projectGeneration||projectExtracted?.row!==row||projectSelection?.declaration!==row)return;
    const draft=await api('project-narrative',{path:row.path,declaration:row.qualifiedName,sha256});
    if(generation!==projectGeneration||projectExtracted?.row!==row)return;
    if(draft.schema!==1||!Array.isArray(draft.paragraphs)||!Array.isArray(draft.evidenceCatalog))throw Error('The backend returned an invalid evidence-linked narrative.');
    projectExtracted.narrative=draft;showProjectTypedNarrative();
    $('typedStatus').textContent=`AI 生成的中文阅读候选已引用 ${draft.evidenceCatalog.length} 条证据；Lean 检查的是原始证明项，不是中文叙述的忠实度。${draft.proofStatus==='contains_sorryAx'?' 检测到传递 sorryAx，定理仍未完成。':''}`;
  }catch(error){if(generation===projectGeneration&&projectExtracted?.row===row)$('typedStatus').textContent=error.message;}
  finally{button.disabled=false;}
}
function refreshLanguageOptions(selected){
  const select=$('typedLanguage');select.replaceChildren();
  for(const p of languagePacks()){const o=element('option',p.label);o.value=p.id;select.append(o);}
  select.value=languagePacks().some(p=>p.id===selected)?selected:'en';
  $('ruleConcepts').replaceChildren();
  for(const label of conceptLabels()){const o=element('option');o.value=label;$('ruleConcepts').append(o);}
}
try{for(const p of JSON.parse(localStorage.getItem('leanduet.languages.v1')||'[]'))registerPack(p);}catch(e){$('languageStatus').textContent='Stored language pack rejected: '+e.message;}
refreshLanguageOptions(localStorage.getItem('leanduet.language')||ui.language());
try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}
$('typedLanguage').onchange=()=>{try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}refreshAuthoredReading();showTypedNarrative();};
$('importLanguage').onclick=()=>$('languageFile').click();
$('languageFile').onchange=async()=>{
  const f=$('languageFile').files[0];if(!f)return;
  try{if(f.size>262144)throw Error('Language pack exceeds 256 KiB.');
    const p=registerPack(JSON.parse(await f.text()));
    localStorage.setItem('leanduet.languages.v1',JSON.stringify(customPacks()));
    refreshLanguageOptions(p.id);$('typedLanguage').onchange();$('languageStatus').textContent='Loaded '+p.label+' · data-only language pack.';
  }catch(e){$('languageStatus').textContent=e.message;}
  finally{$('languageFile').value='';}
};
$('narrativeStyle').onchange=showTypedNarrative;
$('collapseProof').onclick=()=>{foldedPaths=outlinePaths(typedRoot);showTypedNarrative();};
$('expandProof').onclick=()=>{foldedPaths.clear();showTypedNarrative();};
$('draftProjectNarrative').onclick=draftProjectNarrative;
function openPatch(node){
  if(!clean()||!typedRoot||proofIndex?.find(node.path)!==node)return;
  clearDraftChoices();draftSession.reset();patchNode=node;patchCandidate=null;interpretVersion++;clearTimeout(interpretTimer);$('interpretPanel').hidden=node.kind==='witness';$('interpretPanel').open=false;$('interpretText').value='';$('aiInterpretText').value='';$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='';$('interpretAiPanel').open=false;$('interpretResults').replaceChildren();$('interpretStatus').textContent='';$('typedPatch').hidden=false;$('applyPatch').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='';$('irInspector').open=false;
  $('abstractPanel').hidden=node.kind==='witness';$('abstractPanel').open=false;$('abstractOutput').textContent='';$('abstractStatus').textContent='';$('factorProof').disabled=true;
  $('wordingInput').value=wordingFor(typedRoot,node,wording);$('wordingStatus').textContent='Author wording, not a checked assertion.';$('patchTarget').textContent=node.path+' · '+node.type;$('patchTerm').value=node.term||'';
  $('chainEditor').hidden=node.kind==='witness';$('chainEditor').open=false;$('chainText').value='';$('draftTranslation').replaceChildren();$('chainStatus').textContent='';$('chainBindings').replaceChildren();
  $('formulaRecovery').textContent='';$('setPreimageNotation').checked=false;$('ruleSearch').hidden=node.kind==='witness';$('ruleResults').replaceChildren();$('ruleIntent').value='';$('formulaGoal').value='';$('formulaPreview').textContent='';$('ruleStatus').textContent='Leave blank for goal-type search. You can also specify a rule and required premises.';
  const witness=(node.children||[]).find(x=>x.kind==='witness');
  const evidence=(node.children||[]).find(x=>x.kind!=='witness');
  const paired=node.reference==='Exists.intro'&&witness&&evidence;
  $('witnessPair').hidden=!paired;
  if(paired){$('witnessValue').value=witness.term||'';$('witnessEvidence').value=evidence.term||'';}
  $('patchScope').replaceChildren();$('patchChoices').replaceChildren();$('usedContextOnly').checked=false;
  const scope=node.scope||[];
  for(const d of scope){
    const row=element('div',undefined,'scopeRow');
    const info=element('div');info.append(element('code',d.type));
    row.dataset.needed=String(d.neededForContext===true);
    const dependencies=(d.dependsOn||[]).map(index=>scope.find(x=>x.contextIndex===index)).filter(Boolean);
    if(dependencies.length||d.hiddenDependencies)info.append(element('small','Context dependencies: '+dependencies.map(x=>x.name+' (#'+x.contextIndex+')').join(', ')+(d.hiddenDependencies?' · '+d.hiddenDependencies+' internal declaration(s)':''),'dependencyUse'));
    const usage=[d.usedInTerm?'term':null,d.usedInType?'type':null].filter(Boolean);
    if(usage.length)info.append(element('small','Direct occurrence: '+usage.join(' + '),'dependencyUse'));
    else if(d.neededForContext)info.append(element('small','Indirect context dependency','dependencyUse'));
    if(scope.filter(x=>x.name===d.name).length>1)row.dataset.contextIndex=String(d.contextIndex);
    row.append(element('strong',d.name+(row.dataset.contextIndex?' (#'+d.contextIndex+')':'')),info);$('patchScope').append(row);
    // Only offer unambiguous simple names; the actual term must still pass Lean.
    if(d.matchesGoal&&/^[A-Za-z_][A-Za-z0-9_']*$/.test(d.name)&&scope.filter(x=>x.name===d.name).length===1){
      const button=element('button',(node.kind==='witness'?($('typedLanguage').value==='zh'?'选取对象 ':'Choose object '):($('typedLanguage').value==='zh'?'使用假设 ':'Use hypothesis '))+d.name,'suggestion');
      button.onclick=()=>{$('patchTerm').value=d.name;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
      $('patchChoices').append(button);
    }
  }
  for(const a of node.applications||[]){
    const safe=n=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)&&scope.filter(x=>x.name===n).length===1;
    if(!safe(a.function)||!safe(a.argument))continue;
    const term=a.function+' '+a.argument;
    const button=element('button',($('typedLanguage').value==='zh'?'应用 ':'Apply ')+a.function+($('typedLanguage').value==='zh'?' 于 ':' to ')+a.argument,'suggestion');
    button.onclick=()=>{$('patchTerm').value=term;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
    $('patchChoices').append(button);
  }
  $('patchSuggestions').hidden=!$('patchChoices').children.length;
  $('patchPreview').textContent='';$('patchStatus').textContent=node.kind==='witness'?'Choose a new witness. Lean will recheck all dependent proof obligations; the unchanged evidence may become invalid.':'Edit the local proof term. Lean will check its type and the entire exported theorem.';
  $('typedPatch').scrollIntoView({block:'nearest'});$('patchTerm').focus();
}
$('abstractProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('abstractProof').disabled=true;$('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Abstracting the dependency-closed proof…';
  try{
    const r=await api('abstract',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.exportNote+' · '+r.parameters.length+' context declarations.';$('factorProof').disabled=!r.exportShapePreserved;
    $('abstractOutput').textContent=r.source||('Closed judgment (not certified as standalone source):\n'+r.type+'\n\n'+r.term);
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{$('abstractProof').disabled=false;}
};
$('factorProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Checking the factored two-theorem source…';
  try{
    const r=await api('factor',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.note+' Preview only: copy the source into a separate Lean document.';
    $('abstractOutput').textContent=r.source;
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{if(revision===rev&&node===patchNode)$('factorProof').disabled=false;}
};
$('inspectIR').onclick=async()=>{
  if(!patchNode||!clean()||!local)return;
  const node=patchNode,revision=rev,input=$('formulaGoal').value,preimageNotation=$('setPreimageNotation').checked;
  $('inspectIR').disabled=true;$('irOutput').textContent='';$('irStatus').textContent='Reading structured Lean judgment…';
  try{
    const formula=node.kind!=='witness'&&input.trim()?compileFormula(input,{preimageNotation}).lean:'';
    const ir=validateJudgment(await api('ir',{source:lean.value,path:node.path,formula}));
    if(revision!==rev||node!==patchNode||input!==$('formulaGoal').value||preimageNotation!==$('setPreimageNotation').checked)return;
    $('irOutput').textContent=JSON.stringify(ir,null,2);
    const match=ir.judgment.formula;
    $('irStatus').textContent=(ir.judgment.roundTrip?.checked?'Lean round trip checked · fresh context · ':'Scope and structure validated · ')+ir.judgment.context.length+' local declarations'+(match?(match.matchesGoal?' · formula matches goal':' · formula does not match goal'):'');
    // Recover a proof citation through the actual declaration telescope.
    // Keep IR inspection usable even when the proof is outside this fragment.
    const source=lean.value;
    const current=()=>revision===rev&&node===patchNode&&source===lean.value&&input===$('formulaGoal').value&&preimageNotation===$('setPreimageNotation').checked;
    try{
      const rule=proofDeclarationName(ir);
      const inventory=await api('declaration-signatures',{source,names:[rule]});
      if(!current())return;
      const citation=recoverProofCitation(ir,inventory,document.documentElement.lang==='zh-CN'?'zh':'en');
      const results=await api('declaration-applications',{source,path:node.path,plans:citation.plan.plans});
      if(!current())return;
      const fidelity=checkProofCitation(ir,inventory,citation,results);
      $('irStatus').textContent+=' · '+fidelity.status;
      $('irOutput').textContent=JSON.stringify({citation:citation.text,fidelity:fidelity.status,original:ir},null,2);
    }catch(e){if(current())$('irStatus').textContent+=' · proof citation unavailable: '+e.message;}
  }catch(e){if(revision===rev&&node===patchNode)$('irStatus').textContent=e.message;}
  finally{$('inspectIR').disabled=false;}
};
$('inspectRecursiveProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&source===lean.value;
  $('inspectRecursiveProof').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='Reading recursive native proof structure…';
  try{
    const ir=await api('recursive-proof-ir',{source,path:node.path});
    if(!current())return;
    const result=reconstructProofIR(ir);
    $('irStatus').textContent=result.nodes+' checked proof occurrences · '+result.opaque+' opaque · exact native reconstruction (not prose fidelity)';
    $('irOutput').textContent=JSON.stringify(result,null,2);
  }catch(e){if(current())$('irStatus').textContent=e.message;}
  finally{$('inspectRecursiveProof').disabled=false;}
};
$('recoverFormula').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&lean.value===source;
  $('recoverFormula').disabled=true;$('formulaRecovery').textContent='Recovering notation from exact Lean declarations…';
  try{
    const ir=await api('ir',{source,path:node.path});
    if(!current())return;
    const result=await recoverExpressionFormulaFromEnvironment(ir,async names=>{
      if(!current())throw Error('Source revision changed.');
      return api('declaration-signatures',{source,names});
    });
    const checked=await api('ir',{source,path:node.path,formula:result.lean});
    if(!current())return;
    const fidelity=checkExpressionRealization(ir,checked);
    $('formulaRecovery').textContent=result.text+'\n\nLean candidate: '+result.lean+'\n\n'+fidelity.status+
      '\nThis is a bounded notation view of the goal; no source was changed.';
  }catch(e){if(current())$('formulaRecovery').textContent=e.message;}
  finally{$('recoverFormula').disabled=false;}
};
$('usedContextOnly').onchange=()=>{for(const row of $('patchScope').children)row.hidden=$('usedContextOnly').checked&&row.dataset.needed!=='true';};
$('ruleIntent').addEventListener('input',()=>{$('ruleResults').replaceChildren();$('ruleStatus').textContent='Query changed. Search again.';});
$('setPreimageNotation').onchange=()=>$('formulaGoal').dispatchEvent(new Event('input'));
$('formulaGoal').addEventListener('input',()=>{
  $('formulaRecovery').textContent='';$('irOutput').textContent='';$('irStatus').textContent='Formula changed. Inspect again.';
  $('ruleResults').replaceChildren();$('ruleStatus').textContent='Formula changed. Search again.';
  const s=$('formulaGoal').value.trim();
  try{$('formulaPreview').textContent=s?'Lean candidate: '+compileFormula(s,{preimageNotation:$('setPreimageNotation').checked}).lean:'';}
  catch(e){$('formulaPreview').textContent=e.message;}
});
$('findRules').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,snapshotRev=rev,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const target=$('ruleResults');target.replaceChildren();
  $('findRules').disabled=true;$('ruleStatus').textContent='Searching in the selected Lean context…';
  try{
    const intent=parseRuleIntent(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const r=await api('search',{source:lean.value,path:node.path,...intent,formula});
    if(snapshotRev!==rev||patchNode!==node||$('ruleIntent').value!==query||$('formulaGoal').value!==formulaInput||$('setPreimageNotation').checked!==notation)return;
    const candidates=r.candidates||[];
    $('ruleStatus').textContent=candidates.length?candidates.length+' locally closed candidate(s) · select one, then check replacement.':'No closed candidate found in the bounded search. This is not a proof of impossibility.';
    for(const c of candidates){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule),element('code',c.term));
      const use=element('button','Use this proof');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
    }
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('ruleStatus').textContent=e.message;}
  finally{$('findRules').disabled=false;}
};
$('inspectObjectConstruction').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('objectConstruction').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('objectConstruction').value===input;
  const target=$('ruleResults');target.replaceChildren();$('inspectObjectConstruction').disabled=true;
  try{
    const request=parseObjectConstructionRequest(input);
    const result=await api('object-obligations',{source,path:node.path,...request});
    if(!current())return;
    if(result?.schema!==1||result.format!=='leanduet.object-obligations')throw Error('Invalid object construction result.');
    $('ruleStatus').textContent=result.status==='locally-checked'?'Object locally checked; no source change.':'Object construction blocked; no object introduced.';
    target.append(element('strong',result.rule+' : '+result.expected));
    for(const o of result.obligations){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',o.display),element('small',o.choices.length?'Matching local proof slots: '+o.choices.map(c=>c.slot).join(', '):'No matching local proof identified.'));
      target.append(row);
    }
    if(result.judgment)target.append(element('code',result.judgment.termDisplay));
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('inspectObjectConstruction').disabled=false;}
};
$('checkWitnessDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('checkWitnessDiscourse').disabled=true;
  try{
    const intro=/^(任取|假设)/u.test(input.trim());
    const request=intro?parseIntroDiscourse(input):parseWitnessDiscourse(input);
    const output=await api(intro?'intro-discourse':'witness-discourse',{source,path:node.path,request});
    if(!current())return;
    if(output?.schema!==1||output.format!==(intro?'leanduet.intro-discourse':'leanduet.witness-discourse'))throw Error('Invalid scoped witness result.');
    $('ruleStatus').textContent=output.complete?output.candidates.length+' checked closed proof(s); no automatic selection.':'Witness branch unresolved; no proof exported.';
    for(const j of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',j.termDisplay));
      const use=element('button','Stage displayed text for replacement check');
      use.onclick=()=>{if(!current())return;$('patchTerm').value=j.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));};
      row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('checkWitnessDiscourse').disabled=false;}
};
$('discoverDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('discoverDiscourse').disabled=true;
  try{
    const passage=parseDiscoursePassage(input);
    $('ruleStatus').textContent='Resolving proposition references and retrieving direct native declarations…';
    const checked=await api('discourse-passage',{source,path:node.path,steps:passage.steps.map(frame=>({...(frame.rule?{rule:frame.rule,objects:frame.objects}:{}),premises:frame.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean}),conclusion:frame.conclusion.lean}))});
    if(!current())return;
    if(checked?.schema!==1||checked.format!=='leanduet.discourse-passage-results'||!checked.steps.length)throw Error('Invalid discourse result.');
    const output=checked.steps.at(-1),frame=passage.steps[checked.steps.length-1];
    for(let i=0;i<checked.steps.length;i++)target.append(element('small','Step '+(i+1)+': '+checked.steps[i].candidates.length+' checked candidate(s)'));
    if(!checked.complete){$('ruleStatus').textContent='Passage unresolved at step '+checked.steps.length+'; no final proof exported.';return;}
    $('ruleStatus').textContent=output.candidates.length+' checked direct applications; '+output.attempts+' attempts'+(output.truncated?' (bounded search incomplete)':'')+'. No automatic selection.';
    for(const [i,domain] of output.premiseDomains.entries()){
      target.append(element('small',frame.premises[i].source+' → '+(domain.length?domain.map(d=>d.kind==='proof'?'preceding proof '+(d.discourseStep+1):'slot '+d.slot).join(', '):'unresolved: no matching local fact')));
    }
    for(const c of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule),element('code',c.judgment.termDisplay),element('small','Premise order: '+c.premiseOrder.map(i=>i+1).join(', ')));
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current())return;$('patchTerm').value=c.judgment.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));
      };row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('discoverDiscourse').disabled=false;}
};
$('resolveTypedConcept').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const mode=$('inferConceptConclusion').checked?'infer':'check';
  const current=()=>($('inferConceptConclusion').checked?'infer':'check')===mode&&revision===rev&&patchNode===node&&lean.value===source&&$('ruleIntent').value===query&&$('formulaGoal').value===formulaInput&&$('setPreimageNotation').checked===notation;
  const target=$('ruleResults');target.replaceChildren();
  $('resolveTypedConcept').disabled=true;$('findRules').disabled=true;
  $('ruleStatus').textContent='Checking lexical alternatives in the native context…';
  try{
    const intent=parseRuleIntentCandidates(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const ir=await api('ir',{source,path:node.path,formula});
    if(!current())return;
    const inventory=await api('declaration-signatures',{source,names:intent.rules});
    if(!current())return;
    const plan=planConceptCandidates(intent,inventory,ir,{mode});
    const results=plan.plans.length?await api('declaration-applications',{source,path:node.path,plans:plan.plans}):
      {schema:1,format:'leanduet.declaration-application-results',results:[]};
    if(!current())return;
    const resolved=resolveCheckedConcept(plan,inventory,results);
    $('ruleStatus').textContent=resolved.candidates.length+' locally checked application(s); '+resolved.unresolved.length+' unresolved. No automatic selection or source modification.';
    for(const c of resolved.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule+' · native application'),element('code',c.term),element('small','Conclusion: '+c.ir.judgment.typeDisplay),
        element('small','Local slots: '+c.route.arguments.filter(a=>a.localSlot!==null).map(a=>a.index+' → '+a.localSlot).join(', ')));
      // Pretty-printed text may elaborate differently. Existing replacement
      // check is still required and the native route is retained separately.
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current()||mode==='infer')return;
        $('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));
      };if(mode==='check')row.append(use);target.append(row);
    }
    for(const u of resolved.unresolved){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',u.rule+' · unresolved'),element('small',u.reason));for(const o of u.obligations||[])row.append(element('code','Missing premise '+(o.index+1)+': '+o.display));target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('resolveTypedConcept').disabled=false;$('findRules').disabled=false;}
};
$('wordingInput').oninput=()=>{if(!patchNode||!typedRoot||!clean())return;try{wording=putWording(wording,typedRoot,patchNode,$('wordingInput').value);showTypedNarrative();persist();$('wordingStatus').textContent='Author wording recorded; Lean unchanged.';}catch(e){$('wordingStatus').textContent=e.message;}};
$('saveInterpretDraft').onclick=()=>{if($('interpretText').value.trim())newObject({label:'Interpretation draft',expression:$('interpretText').value,comment:'Unverified alternatives'});};
function drawInterpretations(plan,checked=null){
  const target=$('interpretResults');target.replaceChildren();
  for(const a of plan.unresolved){const row=element('div',undefined,'ruleResult');row.append(element('strong','Unresolved · retained'),element('code',a.raw),element('small',a.reason));target.append(row);}
  if(!checked){for(const a of plan.alternatives){const row=element('div',undefined,'ruleResult');row.append(element('strong',a.origin+' · not checked'),element('code',a.term||[a.formula,a.rule,...a.required].filter(Boolean).join(' · ')));target.append(row);}return;}
  for(const row of checked.interpretations||[]){if(row.status==='locally-checked')continue;const a=plan.alternatives[row.index];const d=element('div',undefined,'ruleResult');d.append(element('strong',row.status+' · retained'),element('code',a.raw));target.append(d);}
  for(const c of rankInterpretations(plan,checked)){
    const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule+' · locally checked'),element('code',c.term),element('small','From: '+c.interpretation.raw));
    if(c.interpretation.modifiers.length)row.append(element('small','Discourse: '+c.interpretation.modifiers.join(' ')));
    const use=element('button','Use candidate');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
  }
}
function planInterpretation(){const scope=(patchNode?.scope||[]).map(d=>d.name);const facts=factsFromScope(patchNode?.scope);const primary=interpretations($('interpretText').value,scope,facts);return $('includeAiInterpret').checked?mergeInterpretations(primary,interpretations($('aiInterpretText').value,scope,facts)):primary;}
async function checkInterpretations(){
  if(!patchNode||!clean()||!local||patchNode.kind==='witness'||interpretBusy)return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  const plan=planInterpretation();drawInterpretations(plan);
  if(!plan.alternatives.length){$('interpretStatus').textContent='No supported interpretation yet. Your text is retained.';return;}
  interpretBusy=true;$('interpretRun').disabled=true;$('interpretStatus').textContent='Checking bounded alternatives in Lean…';
  try{
    const r=await api('interpret',{source:lean.value,path:node.path,alternatives:plan.alternatives});
    if(revision!==rev||version!==interpretVersion||node!==patchNode)return;
    drawInterpretations(plan,r);$('interpretStatus').textContent=rankInterpretations(plan,r).length+' locally checked candidate(s). Select, then check the rebuilt proof.';
  }catch(e){if(revision===rev&&version===interpretVersion&&node===patchNode)$('interpretStatus').textContent=e.message;}
  finally{interpretBusy=false;$('interpretRun').disabled=false;if(version!==interpretVersion&&patchNode&&clean()&&$('liveInterpret').checked)scheduleInterpretation();}
}
function scheduleInterpretation(){clearTimeout(interpretTimer);if($('liveInterpret').checked&&local)interpretTimer=setTimeout(checkInterpretations,750);}
$('interpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;if($('aiInterpretText').value)$('aiInterpretStatus').textContent='Original wording changed; suggestions are retained but no longer included.';try{drawInterpretations(planInterpretation());$('interpretStatus').textContent='Draft interpretations · not yet checked';scheduleInterpretation();}catch(e){$('interpretStatus').textContent=e.message;}};
$('liveInterpret').onchange=scheduleInterpretation;
$('aiInterpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='Review the modified alternatives before including them.';drawInterpretations(planInterpretation());};
$('includeAiInterpret').onchange=()=>{interpretVersion++;drawInterpretations(planInterpretation());scheduleInterpretation();};
$('interpretRun').onclick=checkInterpretations;
$('suggestInterpretations').onclick=async()=>{
  if(!local||!patchNode||!clean()||!$('interpretText').value.trim())return;
  if(!confirm('Send this mathematical wording, current Lean proof and selected context to your configured AI provider?'))return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  $('suggestInterpretations').disabled=true;$('aiInterpretStatus').textContent='Requesting unverified alternatives…';
  try{
    const r=await api('interpretations',{source:lean.value,prose:JSON.stringify({wording:raw,goal:node.type,scope:(node.scope||[]).map(x=>({name:x.name,type:x.type}))})});
    if(revision!==rev||node!==patchNode||version!==interpretVersion)return;
    if(!Array.isArray(r.lines))throw Error('Provider did not return alternatives.');
    $('aiInterpretText').value=r.lines.join('\n');$('includeAiInterpret').checked=false;
    $('aiInterpretStatus').textContent='Review or edit these unverified suggestions. Include them explicitly to check.';
    interpretVersion++;drawInterpretations(planInterpretation());
  }catch(e){if(revision===rev&&node===patchNode&&version===interpretVersion)$('aiInterpretStatus').textContent=e.message;}
  finally{$('suggestInterpretations').disabled=false;}
};
function parseChainInput(text,scope){const mode=$('chainFormat').value;return mode==='formula'?compileFormulaSequence(text,scope):mode==='natural'?draftSession.compile(text,scope,factsFromScope(patchNode?.scope),{choices:draftChoices,goal:patchNode?.type}):compileChain(text,scope);}
$('chainFormat').onchange=()=>{$('chainText').placeholder=$('chainFormat').value==='formula'?'$Q$\n$R$':$('chainFormat').value==='natural'?'建立 hq : $Q$，由 f，使用 p\n因此 $R$，由 g，使用 hq\n\n分情况讨论 h，建立 hR : $R$\n  左支 hp\n    $R$ | f hp\n  右支 hq\n    $R$ | g hq\n$R$ | hR':'Establish hq | f using p\nConclude | g using hq';$('chainText').dispatchEvent(new Event('input'));};
$('chainText').addEventListener('input',()=>{draftChoiceVersion++;if($('chainFormat').value!=='natural')clearDraftChoices();$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('chainStatus').textContent='Narrative changed. Stage the new candidate.';previewDraft({edited:true});});
function previewDraft({edited=false,choices=draftChoices}={}){
 const target=$('draftTranslation');target.replaceChildren();
 if($('chainFormat').value!=='natural'||!patchNode)return;
 try{
   const input=$('chainText').value,scope=(patchNode.scope||[]).map(d=>d.name),facts=factsFromScope(patchNode.scope);
    if(edited&&choices.size){
     // Earlier restored choices can reveal later candidate domains. Replay
     // until the choice map stabilizes; abandon migration on nonconvergence.
     const original=new Map(choices);let migrated=new Map(),stable=false;
     for(let pass=0;pass<=original.size+1;pass++){
      const probe=draftSession.evaluate(input,scope,facts,{goal:patchNode.type,choices:migrated});
      const correspondence=reconcileDraftIdentity(draftIdentity,probe.graph);
      const next=migrateDraftChoices(draftIdentity,correspondence,original);
      if(JSON.stringify([...next])===JSON.stringify([...migrated])){stable=true;break;}
      migrated=next;
     }
     choices.clear();if(stable)for(const [line,term] of migrated)choices.set(line,term);
    }
    const r=draftSession.evaluate(input,scope,facts,{choices,goal:patchNode.type});
    draftIdentity=reconcileDraftIdentity(draftIdentity,r.graph);
   const shownGroups=new Set();
   function refreshChoice(line=null,key=null){draftChoiceVersion++;$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));if(line!==null){if(key===null)draftChoices.delete(line);else draftChoices.set(line,key);} $('chainStatus').textContent='Candidate choice changed. Stage and check again.';previewDraft({choices:new Map(draftChoices)});}
   for(const x of r.rows){
     const d=element('div',undefined,'ruleResult');
     d.dataset.objectId=draftIdentity.ids.get(x.graphId||'line:'+x.line)||'';
     d.append(element('small','Line '+x.line+' · '+x.status+(x.proofStatus?' · '+x.proofStatus:'')),element('span',x.raw));
     appendResolutionStatus(d,x);
     if(x.step)d.append(element('code',['introduce','assume'].includes(x.step.kind)?'intro '+x.step.name:x.step.kind==='obtain'?'obtain ⟨'+x.step.name+', '+x.step.evidenceName+'⟩ from '+x.step.source+' : '+x.step.type+'; '+x.step.evidenceType:x.step.kind==='define'?'let '+x.step.name+' : '+x.step.type+' := '+x.step.value:x.step.kind==='establish'?'have '+x.step.name+' : '+x.step.type+' := '+x.step.application:x.step.kind==='local-lemma'?'have '+x.step.name+' : '+x.step.type+' by a scoped subproof':x.step.kind==='cases'?'cases '+x.step.source+' into '+x.step.branches.map(b=>b.constructor+' '+b.name+': '+b.type).join(' / ')+'; establish '+x.step.name+' : '+x.step.type:x.step.kind==='nat-induction'?'induction on '+x.step.inductionVariable+' with base and successor cases':x.step.kind==='and-intro'?'split conjunction into '+x.step.subgoals.map(g=>g.id+': '+g.goal).join(' and '):x.step.kind==='iff-intro'?'prove both directions of '+x.type:x.step.kind==='exists-intro'?'construct witness '+x.step.witness+' for '+x.type:x.step.kind==='classical-reductio'?'classical reductio for '+x.type+' with '+x.step.assumptionName+': '+x.step.assumptionType:'show '+x.step.type+'; '+x.step.application));
     if((x.step?.kind==='cases'||x.kind==='cases')&&x.branches?.length){
      const branches=element('details');branches.append(element('summary','Branch-local assumptions · common result '+(x.step?.name||x.name)+' : '+x.type));
      for(const branch of x.branches)branches.append(element('small',branch.constructor+' '+branch.name+' : '+branch.type+' ⊢ '+(branch.goal||x.type)+' · '+(branch.status||'open')));
      d.append(branches);
     }
     if((['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.step?.kind)||['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.kind))&&x.subgoals?.length){
      const subgoals=element('details');subgoals.append(element('summary','Child goals · '+x.type));
      for(const subgoal of x.subgoals)subgoals.append(element('small',(subgoal.key||subgoal.id)+' · '+subgoal.goal+' · '+(subgoal.status||'open')));
      d.append(subgoals);
     }
     if(x.reason)d.append(element('small',x.reason));
     if(x.rejectedCandidates?.length){
      const rejected=element('details');rejected.append(element('summary','Other operation readings ruled out by the explicit goal'));
      for(const candidate of x.rejectedCandidates){
       const line=candidate.rejectedBy?.line;
       rejected.append(element('small',candidate.term+' · '+candidate.schema+(line?' · conflicts with line '+line+' goal '+candidate.rejectedBy.goal:'')));
      }
      d.append(rejected);
     }
     if(x.constraints?.length)d.append(element('small','Later structural constraints: '+x.constraints.map(c=>'line '+c.line+' ('+c.status+')').join(', ')));
     if(x.constraintGroup?.variables.length>1){
      const group=x.constraintGroup;
      if(!shownGroups.has(group.id)){
       shownGroups.add(group.id);
       const details=element('details');
       details.append(element('summary','Joint constraints · '+group.variables.map(v=>v.name).join(', ')+' · '+(group.status==='overflow'?'search incomplete':group.assignments.length+' compatible assignments')));
       for(const assignment of group.assignments.slice(0,8)){
        const item=element('div',undefined,'ruleResult');
        item.append(element('code',assignment.map((key,i)=>{const v=group.variables[i],candidate=v.domain?.find(c=>c.key===key);return v.name+' : '+(candidate?.type||'?')+' := '+(candidate?.term||key);}).join(' · ')));
        const use=element('button','Use this assignment');use.type='button';
        use.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach((v,i)=>draftChoices.set(v.line,assignment[i]));refreshChoice();};
        item.append(use);details.append(item);
       }
       if(group.assignments.length>8)details.append(element('small','Showing the first 8 assignments. Individual candidate choices can narrow the remaining possibilities.'));
       if(group.variables.some(v=>draftChoices.has(v.line))){
        const clear=element('button','Clear joint choices');clear.type='button';
        clear.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach(v=>draftChoices.delete(v.line));refreshChoice();};
        details.append(clear);
       }
       d.append(details);
      }
     }
     if(x.dependencies?.length)d.append(element('small','Depends on open obligations: '+x.dependencies.join(', ')));
     for(const c of x.candidates||[]){
      d.append(element('code',(c.type?c.type+' ← ':'')+c.term+' · '+c.schema));
      if(c.requiredCondition)d.append(element('small','After introduction, establish '+c.requiredCondition));
      if(c.evidenceType)d.append(element('small',c.evidenceName+' : '+c.evidenceType));
      if(c.constraints?.length)d.append(element('small','Compatible with the remaining goal at line '+c.constraints.at(-1).line));
      if(c.premiseFacts?.length)d.append(element('small',c.premiseFacts.map(p=>p.type+' ['+p.name+']').join(' · ')));
      const key=c.choice??c.term,selected=choices.get(x.line)===key;
      const b=element('button',selected?'Clear choice':'Use this candidate');b.type='button';
      b.onclick=()=>{
       if(!patchNode||!clean())return;
       refreshChoice(x.line,selected?null:key);
      };
      d.append(b);
     }
     target.append(d);
   }
   if(r.term)target.append(element('pre',r.term));
 }catch(e){target.append(element('p',e.message));}
}
$('compileChain').onclick=()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  try{
    const r=parseChainInput($('chainText').value,(patchNode.scope||[]).map(d=>d.name));
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    $('chainStatus').textContent=r.steps.length+' steps compiled to a candidate. Check replacement to validate with Lean.';
  }catch(e){$('chainStatus').textContent=e.message;}
};
$('inferChain').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,query=$('chainText').value,format=$('chainFormat').value,choiceVersion=draftChoiceVersion;
  $('chainBindings').replaceChildren();$('inferChain').disabled=true;
  $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));
  $('chainStatus').textContent='Inferring intermediate propositions in Lean…';
  try{
    const {steps}=parseChainInput(query,(node.scope||[]).map(d=>d.name));
    const r=await api('chain',{source:lean.value,path:node.path,steps});
    if(revision!==rev||node!==patchNode||query!==$('chainText').value||format!==$('chainFormat').value||choiceVersion!==draftChoiceVersion)return;
    if(r.status!=='inferred')throw Error('Lean did not confirm inference.');
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    for(const b of r.bindings){const row=element('div',undefined,'scopeRow');row.append(element('strong',b.name),element('code',b.type));$('chainBindings').append(row);}
    const goal=element('div',undefined,'scopeRow');goal.append(element('strong','Conclusion'),element('code',r.goal));$('chainBindings').append(goal);
    $('chainStatus').textContent='Intermediate propositions inferred by Lean. Check replacement before applying.';
  }catch(e){if(revision===rev&&node===patchNode&&query===$('chainText').value&&format===$('chainFormat').value&&choiceVersion===draftChoiceVersion)$('chainStatus').textContent=e.message;}
  finally{$('inferChain').disabled=false;}
};
function stageWitness(){
  if(!patchNode||$('witnessPair').hidden)return;
  try{
    $('patchTerm').value=witnessTerm($('witnessValue').value,$('witnessEvidence').value);
    $('patchTerm').dispatchEvent(new Event('input'));
    $('patchStatus').textContent='Witness and evidence staged together. Check the entire replacement.';
  }catch(e){
    $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('patchStatus').textContent=e.message;
  }
}
$('buildWitness').onclick=stageWitness;
for(const id of ['witnessValue','witnessEvidence'])$(id).addEventListener('input',stageWitness);
$('cancelPatch').onclick=()=>{patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;};
$('patchTerm').addEventListener('input',()=>{patchCandidate=null;$('applyPatch').disabled=true;$('patchPreview').textContent='';$('patchStatus').textContent='Replacement changed. Check it again.';});
$('checkPatch').onclick=async()=>{
  if(!patchNode||!clean())return;
  const snapshotRev=rev,node=patchNode,term=$('patchTerm').value;
  patchCandidate=null;$('applyPatch').disabled=true;$('checkPatch').disabled=true;$('patchStatus').textContent='Checking local term, rebuilt proof and exported declaration…';
  try{const r=await api('patch',{source:lean.value,path:node.path,replacement:term});
    if(snapshotRev!==rev||patchNode!==node||$('patchTerm').value!==term)return;
    if(r.status!=='checked'||!r.statementDefEq||!r.proofShapePreserved)throw Error('The server did not confirm type preservation.');
    if(r.unchanged){$('patchStatus').textContent='No structural change · original source preserved exactly.';return;}
    patchCandidate=parseLean(r.source);$('patchPreview').textContent=r.source;
    $('patchStatus').textContent='Checked by Lean · same statement type · proof structure preserved after re-elaboration.';
    $('applyPatch').disabled=false;
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('patchStatus').textContent=e.message;}
  finally{$('checkPatch').disabled=false;}
};
$('applyPatch').onclick=()=>{
  if(!patchCandidate||!clean())return;
  if(!confirm('Replace the current source with the checked term-style theorem? Export the original workspace first if you want to retain the tactic layout.'))return;
  install(patchCandidate);setView('reading');notice('Checked typed export applied. The local checker can recheck this revision.');
};
function scheduleTypedReading(){clearTimeout(liveTimer);if($('liveNarrative').checked)liveTimer=setTimeout(()=>{if(local&&clean())typedRequest('structure','reading');},400);}
$('liveNarrative').onchange=scheduleTypedReading;
async function typedRequest(mode,profile='full'){
  if(typedBusy)return;
  if(!clean()){notice('Synchronize first.',true);return;}
  const snapshotRev=rev;typedBusy=true;
  $('extractTerm').disabled=$('informath').disabled=true;
  $('typedStatus').textContent=mode==='structure'?'Elaborating trusted proof locally…':'Running separately installed Informath…';
  try{const source=lean.value;
    const reusable=mode==='structure'&&profile==='reading'&&source===lastTypedSource&&lastTypedTree;
    const r=reusable?{tree:lastTypedTree}:await api(mode,{source,profile});if(snapshotRev!==rev)return;
    if(mode==='structure'){$('typedTree').replaceChildren();patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;$('applyPatch').disabled=true;foldedPaths.clear();typedRoot=r.tree;proofIndex=indexProof(typedRoot);if(!reusable){lastTypedSource=source;lastTypedProfile=profile;lastTypedTree=r.tree;}$('typedNarrative').classList.remove('staleReading');$('typedTree').classList.remove('staleReading');showTypedNarrative();renderTyped(r.tree,$('typedTree'));$('typedStatus').textContent='Extracted from Lean elaboration. Tree is depth-limited; inspect the original proof separately.'+(profile==='reading'?' Live reading: alternative search deferred.':'');}
    else{$('informathOutput').textContent=r.narrative;$('typedStatus').textContent='Informath output · alignment not certified.';}
  }catch(e){if(snapshotRev===rev)$('typedStatus').textContent=e.message;}
  finally{typedBusy=false;$('extractTerm').disabled=$('informath').disabled=false;if(snapshotRev!==rev&&$('liveNarrative').checked)scheduleTypedReading();}
}
$('extractTerm').onclick=()=>typedRequest('structure');$('informath').onclick=()=>typedRequest('informath');
async function ai(mode){if(!clean()){notice('Synchronize first.',true);return;}if(mode==='propose'&&!notes.value.trim()){notice('Enter a mathematical argument first.',true);return;}if(!confirm('Send the current Lean proof and notes to your configured AI provider?'))return;const snapshotRev=rev,snapshotNotes=notesRev;candidate=null;narrative=null;$('accept').disabled=$('useNarrative').disabled=true;$('propose').disabled=$('explain').disabled=true;$('proposal').textContent='Requesting unverified output…';try{const r=await api(mode,{source:lean.value,prose:notes.value});if(snapshotRev!==rev||snapshotNotes!==notesRev)return;if(mode==='explain'){narrative=r.narrative;$('proposal').textContent=narrative;$('useNarrative').disabled=false;notice('AI explanation · unverified.');return;}const next=parseLean(r.source);if(!sameStatement(ir,next))throw Error('Theorem header or environment changed.');candidate=next;$('proposal').textContent=r.source;$('accept').disabled=false;notice('Unverified proposal · review before applying and checking.');}catch(e){if(snapshotRev===rev&&snapshotNotes===notesRev){$('proposal').textContent=e.message;notice('AI unavailable or rejected.',true);}}finally{$('propose').disabled=$('explain').disabled=false;}}
$('propose').onclick=()=>ai('propose');$('explain').onclick=()=>ai('explain');$('accept').onclick=()=>{if(candidate&&clean()&&confirm('Apply the proposed Lean source? Review before running Lean.'))install(candidate);};
$('useNarrative').onclick=()=>{if(narrative)appendNotes('### AI explanation — unverified\n\n'+narrative);};
function theme(t){document.documentElement.dataset.theme=t;$('theme').textContent=t==='dark'?'Light mode':'Dark mode';try{localStorage.setItem(THEME,t);}catch{}}
$('theme').onclick=()=>theme(document.documentElement.dataset.theme==='dark'?'light':'dark');
try{theme(localStorage.getItem(THEME)||'light');}catch{theme('light');}
initMathDocument();
try{const saved=localStorage.getItem(KEY);if(saved)loadWorkspace(JSON.parse(saved));else{name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source));}}catch(e){name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source),{save:false});notice('Saved workspace could not be restored: '+e.message+'. Original storage retained until the next edit.',true);}

if(local){
  fileWorkspace=connectFileWorkspace({
    api,element,
    editor:leanFile=>leanFile?lean:$('mathDocument'),
    activate(path,source,pair){
      if(!fileWorkspace.activePath()&&!projectActive&&!mayReplace())return false;
      openEditableFile(path,source,{mounted:true,pair});
      return true;
    },
    showReading(content){
      $('mathDocument').value=content;
      refreshMathDocument();
      setView('document');
      setMathDocumentMode('preview');
    },
    async markdownCandidate(source,{signal}={}){
      const plan=nativeDraftPlan(source);
      if(!plan)return deterministicExport(source);
      const checked=await api('draft-discourse',{plan},{signal});
      const result=nativeDraftResult(source,plan,checked);
      return result.readyToLoad?result.candidateSource:null;
    },
    captureDocument(){
      if(!mathFormalizationResult||mathFormalizationSourceSnapshot!==$('mathDocument').value)return null;
      const loaded=mathFormalizationResult===mathFormalizationLoadedResult;
      return {result:mathFormalizationResult,loaded,leanSource:loaded?lean.value:null};
    },
    restoreDocument({result,loaded,leanSource}){
      mathFormalizationSourceSnapshot=$('mathDocument').value;
      if(loaded){
        mathFormalizationLoadedResult=result;
        lean.value=leanSource;
        lean.readOnly=false;
        $('codeFilename').textContent=fileWorkspace.activePath().replace(/\.[^.]+$/u,'.lean')+' (candidate)';
        const verification=result.verification;
        const passed=['passed','passed_with_axioms'].includes(verification?.status);
        state('verifyState',passed?'Lean passed · previous check':verification?.status==='not_checked'?'Not checked':verification?.status||'Not checked',passed?'pass':'');
        $('output').textContent=verification?.output||'Run the Lean checker for this revision.';
        dirty();
      }
      renderMathFormalization(result);
    },
    showState(leanFile,unsaved){
      state('saveState',unsaved?'Unsaved file':'Saved to disk',unsaved?'dirty':'pass');
      state(leanFile?'leanDirty':'proseDirty',unsaved?'Edited':'Saved',unsaved?'dirty':'pass');
    },
    download,
    jumpTo(leanFile,line){
      const field=leanFile?lean:$('mathDocument');
      if(!leanFile)setMathDocumentMode('split');
      const lines=field.value.split('\n');
      const index=Math.min(line,lines.length)-1;
      const start=lines.slice(0,index).reduce((sum,text)=>sum+text.length+1,0);
      field.focus();
      field.setSelectionRange(start,start+lines[index].length);
      if(leanFile){field.scrollTop=Math.max(0,(index-2)*23);gutter();}
    },
    language:()=>$('typedLanguage').value,
  });
}else $('fileWorkspace').hidden=true;

$('envState').textContent=local?'Local workspace':'Static demo · checker and AI require local server';
ui.refresh();
if(!local){$('collapseProof').disabled=true;$('expandProof').disabled=true;$('narrativeStyle').disabled=true;showStaticNarrative();$('liveNarrative').disabled=true;$('liveInterpret').disabled=true;for(const id of ['check','propose','explain','extractTerm','informath','inferChain','findRules','checkPatch','completeLean','formalizeMathDocument']){$(id).disabled=true;$(id).title='Start the local Python server to use this feature.';}$('output').textContent='Browser-only demo. To verify in Lean or use AI, clone the repository and run python server.py.';state('verifyState','Local server required');}
// Same-origin data generated by the Pages build. No user source is sent to a server.
if(!local)fetch(new URL('./demo-proof-trees.json',import.meta.url)).then(async response=>{
  if(!response.ok)return;
  const data=await response.json();
  if(data.schema!==1||!Array.isArray(data.entries)||typeof data.toolchain!=='string')return;
  staticToolchain=data.toolchain;
  for(const entry of data.entries)if(EXAMPLES.some(e=>e.source===entry.source)&&entry.tree&&typeof entry.tree.kind==='string')staticProofs.set(entry.source,entry.tree);
  showStaticNarrative();
}).catch(()=>{/* Authored, explicitly uncertified fallback remains available. */});
document.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='s'){e.preventDefault();persist();notice('Workspace saved locally. Export for a portable backup.');}});
).join('');
  if(authored)return '## Theorem\n\n'+parts(authored.statement)+'\n\n**Proof.**\n\n'+Object.values(authored.steps).map(parts).join('\n\n')+'\n';
  try{
    const parsed=parseLean(source.replace(/\r\n/g,'\n'));
    const inline=x=>{const ticks='\x60'.repeat(Math.max(1,...Array.from(x.matchAll(/\x60+/g),m=>m[0].length+1)));return ticks+' '+x+' '+ticks;};
    return '## '+inline(parsed.header.replace(/\s*:= by$/,''))+'\n\n> Structural reading only; not an elaborated mathematical proof.\n\n'+parsed.nodes.filter(n=>n.kind!=='blank').map(n=>'  '.repeat(Math.max(0,Math.floor((n.indent-2)/2)))+'- '+inline(stepSentence(n))).join('\n')+'\n';
  }catch{
    const fence='\x60'.repeat(Math.max(3,...Array.from(source.matchAll(/\x60+/g),m=>m[0].length+1)));
    return '## Lean source\n\n> Full mathematical reading requires local Lean. Source preserved below; no proof reconstruction is claimed.\n\n'+fence+'lean\n'+source+(source.endsWith('\n')?'':'\n')+fence+'\n';
  }
}
function convertLeanToMarkdown(){
  if(!lean.value.trim()){notice('Open or write Lean source first.',true);return;}
  if($('mathDocument').readOnly){notice('Open the editable Markdown counterpart first.',true);return;}
  const field=$('mathDocument'),next=markdownReading(lean.value);
  if(field.value.trim()&&field.value!==next&&field.value!==STARTER_DOCUMENT&&!confirm('Replace the Markdown draft with a reading of the current Lean source?'))return;
  field.value=next;field.dispatchEvent(new Event('input',{bubbles:true}));
  setView('document');setMathDocumentMode('source');notice('Markdown reading updated · not verified.');
}
$('file').onchange=async()=>{try{const f=$('file').files[0];if(!f||!mayReplace())return;fileWorkspace?.detach();if(f.size>1024*1024)throw Error('File exceeds 1 MiB.');const s=await f.text();if(f.name.endsWith('.json'))loadWorkspace(JSON.parse(s));else if(/\.(?:md|markdown)$/i.test(f.name)){if(s.length>262144)throw Error('Math document exceeds 256 KiB.');name=f.name;$('mathDocument').value=s;notes.value='';exploration=emptyExploration();wording=[];mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;drawExploration();install(parseLean('theorem imported_document : True := by\n  ?_\n'));refreshMathDocument();setView('document');notice('Markdown opened as an editable mathematical document. Its prose has not been translated into Lean.');}else{
    let parsed;
    try{parsed=parseLean(s.replace(/\r\n/g,'\n'));}catch{}
    if(parsed){name=f.name;notes.value='';exploration=emptyExploration();wording=[];drawExploration();install(parsed);setView('reading');}
    else{openEditableFile(f.name,s);notice('Lean source opened as an independent draft.');}
  }}catch(e){notice(e.message,true);}finally{$('file').value='';}};
function openEditableFile(path,source,{mounted=false,pair=null}={}){
  fileWorkspace?.detach();
  if(projectActive)leaveProjectReader();
  const leanFile=/\.lean$/i.test(path);
  name=path;
  notes.value='';exploration=emptyExploration();wording=[];
  mathFormulaSelection=null;$('mathFormulaEditor').hidden=true;
  $('mathDocument').value=leanFile?(pair?.content||''):source;
  drawExploration();
  install(parseLean('theorem file_placeholder : True := by\n  ?_\n'),{save:false});
  document.body.classList.add('file-editor');
  $('mathDocument').readOnly=mounted&&leanFile;
  lean.value=leanFile?source:(pair?.content||'');
  lean.readOnly=mounted&&!leanFile&&!!pair;
  if(leanFile){
    mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
    $('codeFilename').textContent=path;
  }else{
    $('codeFilename').textContent=pair?.path||path.replace(/\.[^.]+$/u,'.lean');
    if(pair)mathFormalizationLoadedResult={rawFile:true,verification:{status:'not_checked'}};
  }
  $('theoremName').textContent=path;
  $('theoremMeta').textContent='';
  $('docname').textContent=path;
  state('saveState',mounted?'Connected file':'Local draft');
  state('verifyState',local?'Not checked':'Local server required');
  $('output').textContent='Run the Lean checker for this revision.';
  refreshMathDocument();
  dirty();
  setView('document');
  setMathDocumentMode('source');
  if(mounted)notice('');
  else persist();
}

function download(content,filename,type){const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([content],{type}));a.download=filename;a.click();setTimeout(()=>URL.revokeObjectURL(a.href),1000);}
$('download').onclick=()=>download(lean.value,'proof.lean','text/plain');
$('saveDoc').onclick=()=>download(JSON.stringify(snapshot(base,{lean:lean.value,prose:prose.value},notes.value,name,exploration,wording,$('mathDocument').value,!!mathFormalizationLoadedResult),null,2),'proof.leanduet.json','application/json');
$('exportNotes').onclick=()=>download(notes.value+(exploration.items.length?'\n\n## Working objects (unverified)\n\n'+explorationMarkdown(exploration):''),'exploration.md','text/markdown;charset=utf-8');
function drawExploration(){
  const target=$('exploreObjects');target.replaceChildren();
  for(const item of exploration.items){
    const detail=document.createElement('details');detail.className='exploreObject';
    const summary=document.createElement('summary');
    const title=()=>{const current=exploration.items.find(x=>x.id===item.id);summary.textContent='#'+item.id+' '+(current.label||'(untitled)')+' · '+current.state+' · unverified';};
    title();detail.append(summary);
    const refs=element('p','','hint');
    const showRefs=()=>{const current=exploration.items.find(x=>x.id===item.id);refs.textContent=referencedObjects(exploration,current).map(r=>'#'+r.id+(r.present?'':' (not recorded)')).join(', ');};
    function edit(key,value){try{exploration=updateObject(exploration,item.id,{[key]:value});title();showRefs();persist();}catch(e){$('objectStatus').textContent=e.message;}}
    function field(label,key,multi,max){
      const wrapper=document.createElement('label');wrapper.className='objectField';wrapper.append(document.createTextNode(label));
      const input=document.createElement(multi?'textarea':'input');input.value=item[key];input.maxLength=max;input.spellcheck=false;input.setAttribute('aria-label','#'+item.id+' '+label);input.oninput=()=>edit(key,input.value);wrapper.append(input);detail.append(wrapper);
    }
    field('Name or notation','label',false,256);
    field('Expression / provisional definition','expression',true,12000);
    field('Why it might work or fail','comment',true,12000);
    field('Related objects (free text, e.g. #1, #3)','links',false,1000);
    showRefs();detail.append(refs);
    const label=element('label','Research status (your assessment)','objectField'),select=document.createElement('select');
    for(const status of ['idea','working','doubtful','discarded']){const option=element('option',status);option.value=status;select.append(option);}
    select.value=item.state;select.setAttribute('aria-label','#'+item.id+' Research status');select.onchange=()=>edit('state',select.value);label.append(select);detail.append(label);
    const row=element('div',undefined,'panelactions exploreActions');
    const copy=element('button','Append to notes');copy.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);appendNotes(explorationMarkdown({schema:1,next:exploration.next,items:[current]}));};
    const alternative=element('button','Try an alternative');alternative.onclick=()=>{const current=exploration.items.find(x=>x.id===item.id);newObject({label:current.label,expression:current.expression,links:'#'+item.id,comment:'Alternative to #'+item.id});};
    const stage=element('button','Try as goal');stage.onclick=()=>{
      const current=exploration.items.find(x=>x.id===item.id);
      stageExplorationFormula(current.expression,'objectStatus');
    };
    row.append(copy,alternative,stage);detail.append(row);target.append(detail);
  }
}
function newObject(initial={}){
  try{exploration=addObject(exploration,initial);drawExploration();const last=$('exploreObjects').lastElementChild;if(last){last.open=true;last.querySelector('input').focus();}persist();$('objectStatus').textContent='Working object recorded. No mathematical validity is implied.';}
  catch(e){$('objectStatus').textContent=e.message;}
}
$('addObject').onclick=()=>newObject();
$('captureObject').onclick=()=>newObject({expression:notes.value.slice(notes.selectionStart,notes.selectionEnd)});
drawExploration();
let offlineTerm=null;
function refreshOffline(){
 const out=$('offlineResult');out.replaceChildren();offlineTerm=null;$('saveDraftFragment').disabled=true;
 try{
   const scope=$('offlineScope').value.trim().split(/\s+/).filter(Boolean);
   if(scope.length>128||scope.some(s=>!/^[A-Za-z_][A-Za-z0-9_']{0,63}$/.test(s)))throw Error('Enter up to 128 simple Lean context names.');
   const r=offlineSession.evaluate($('offlineDraft').value,scope);
   for(const row of r.rows){
     const p=element('div',undefined,'ruleResult');p.append(element('small','Line '+row.line+' · '+row.status+(row.proofStatus?' · '+row.proofStatus:'')),element('span',row.raw));appendResolutionStatus(p,row);
     if(row.reason)p.append(element('small',row.reason));out.append(p);
   }
   if(r.term){offlineTerm=r.term;out.append(element('p','Candidate fragment · not checked','hint'),element('pre',r.term));$('saveDraftFragment').disabled=false;}
 }catch(e){out.append(element('p',e.message));}
}
$('offlineDraft').oninput=refreshOffline;$('offlineScope').oninput=refreshOffline;
$('copyNotesToDraft').onclick=()=>{const selected=notes.value.slice(notes.selectionStart,notes.selectionEnd);$('offlineDraft').value=(selected||notes.value).slice(0,12000);refreshOffline();};
$('saveDraftFragment').onclick=()=>{if(offlineTerm)download(offlineTerm+'\n','candidate-fragment.lean','text/plain;charset=utf-8');};
function refreshStage(){
  $('stageFormula').disabled=!(patchNode&&typedRoot&&clean()&&patchNode.kind!=='witness'&&notes.selectionStart!==notes.selectionEnd);
}
for(const evt of ['select','keyup','mouseup','focus'])notes.addEventListener(evt,refreshStage);
function appendNotes(text){
  const separator=notes.value&&!notes.value.endsWith('\n\n')?(notes.value.endsWith('\n')?'\n':'\n\n'):'';
  notes.value+=separator+text;
  notes.dispatchEvent(new Event('input'));
}
$('noteGoal').onclick=()=>{
  if(!patchNode||!typedRoot||!clean())return;
  const n=patchNode;
  const context=(n.scope||[]).map(d=>d.name+' : '+d.type).join('\n');
  appendNotes('### Goal snapshot — unverified notes\n\n'+
    'Source: '+name+' · '+n.path+'\n\n'+(context?'Context:\n'+context+'\n\n':'')+
    'Goal:\n'+n.type+'\n\nIdeas:\n');
  setView('notes');notes.focus();notes.setSelectionRange(notes.value.length,notes.value.length);
};
$('stageFormula').onclick=()=>stageExplorationFormula(notes.value.slice(notes.selectionStart,notes.selectionEnd),'exploreStatus');
function stageExplorationFormula(raw,statusId){
  if(!patchNode||!typedRoot||!clean()||patchNode.kind==='witness'){
    $(statusId).textContent='Select a typed proof goal first. Your working expression is retained.';return;
  }
  const selected=raw.trim();
  try{
    if(!((selected.startsWith('$')&&selected.endsWith('$'))||(selected.startsWith('\\(')&&selected.endsWith('\\)'))||(selected.startsWith('\\[')&&selected.endsWith('\\]'))))throw Error('Select one delimited LaTeX formula, not the entire argument.');
    compileFormula(selected);
    $('formulaGoal').value=selected;$('formulaGoal').dispatchEvent(new Event('input'));
    $('ruleStatus').textContent='Staged from exploration. Find typed proofs to check the goal in Lean.';
    $(statusId).textContent='Formula staged; working objects, notes and Lean source are unchanged.';
    setView('typed');$('formulaGoal').focus();
  }catch(e){$(statusId).textContent='Not staged: '+e.message+' Your exploration is unchanged.';}
}
let completionVersion=0;
function hideCompletion(){completionVersion++;$('completionPanel').hidden=true;}
$('closeCompletion').onclick=hideCompletion;
lean.addEventListener('input',hideCompletion);
lean.addEventListener('keydown',e=>{
  if(e.ctrlKey&&e.code==='Space'&&local){e.preventDefault();$('completeLean').click();}
  if(e.key==='Escape')hideCompletion();
});
$('completeLean').onclick=async()=>{
  if(!local||lean.readOnly)return;
  if(lean.selectionStart!==lean.selectionEnd){notice('Place the cursor at a single completion position.',true);return;}
  const source=lean.value,cursor=lean.selectionStart,version=++completionVersion;
  $('completionPanel').hidden=false;$('completionItems').replaceChildren();$('completionStatus').textContent='Requesting native Lean language-server completion…';
  try{
    const r=await api('completion',{source,...positionAt(source,cursor)});
    if(version!==completionVersion||source!==lean.value)return;
    $('completionStatus').textContent=r.items.length?r.items.length+' suggestions from Lean LSP · select to insert.':'No completion suggestions at this position.';
    for(const item of r.items){
      const b=element('button',item.label,'completionItem');if(item.detail)b.title=item.detail;
      b.onclick=()=>{
        if(lean.readOnly)return;
        if(version!==completionVersion||source!==lean.value||lean.selectionStart!==cursor||lean.selectionEnd!==cursor){hideCompletion();notice('Source or cursor changed. Request completion again.',true);return;}
        try{const e=completionEdit(source,cursor,item);lean.setRangeText(e.text,e.start,e.end,'end');lean.dispatchEvent(new Event('input'));lean.focus();}
        catch(err){$('completionStatus').textContent=err.message;}
      };
      $('completionItems').append(b);
    }
  }catch(e){if(version===completionVersion)$('completionStatus').textContent=e.message;}
};
async function api(path,payload,{signal}={}){const r=await fetch('/api/'+path,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload),...(signal?{signal}:{})});if(!r.headers.get('content-type')?.includes('application/json'))throw Error('Local backend not available. Start python server.py.');const d=await r.json();if(!r.ok)throw Error(d.error||'Request failed');return d;}
function leanCheckOutput(result,includeAxiomAudit){
  let output=typeof result.output==='string'?result.output:'';
  if(includeAxiomAudit)output=output.replace(/^[ \t]*LEANDUET_FORMALIZATION_AXIOM_AUDIT[ \t]*$/gmu,'').trim();
  if(includeAxiomAudit){
    const completed=['passed','passed_with_axioms','passed_with_sorryAx'].includes(result.status);
    const axioms=Array.isArray(result.axioms)?result.axioms:[];
    const summary=completed?(axioms.length?axioms.join(', '):'none'):'audit incomplete';
    output+=(output?'\n':'')+'Transitive axioms: '+summary;
  }
  return output||'(no diagnostics)';
}
$('check').onclick=async()=>{const loaded=mathFormalizationLoadedResult,auditCurrent=!!loaded&&!loaded.rawFile;if(!clean()&&!loaded){notice('Synchronize first.',true);return;}if(loaded?.rawFile&&!confirm('Run this trusted file through Lean?'))return;if(auditCurrent&&!confirm('This runs the current independently edited Lean source in the local Lean toolchain and prints the transitive axioms of recognized theorem declarations. Review the code first; Lean elaborators and tactics are not sandboxed. Continue?'))return;const snapshotRev=rev,requestId=++checkGeneration,controller=new AbortController();checkController=controller;$('check').disabled=true;state('verifyState','Checking…');$('output').textContent='Running Lean…';try{const payload={source:lean.value,...(auditCurrent?(lean.value===loaded.candidateSource?{auditDeclarations:(loaded.declarations||[]).map(item=>item.name)}:{auditCurrentSource:true}):{})};const r=await api('check',payload,{signal:controller.signal});if(snapshotRev!==rev||requestId!==checkGeneration)return;const checkedOutput=leanCheckOutput(r,auditCurrent);$('output').textContent=checkedOutput;const passed=['passed','passed_with_axioms'].includes(r.status);state('verifyState',r.status==='passed_with_sorryAx'?'Lean accepted · sorryAx dependency':passed?'Lean passed':r.status,passed?'pass':'dirty');notice('Lean check: '+r.status,!passed);if(auditCurrent&&loaded===mathFormalizationLoadedResult){loaded.verification={status:r.status,output:checkedOutput,axioms:r.axioms||[],axiomsByDeclaration:r.axiomsByDeclaration||{}};if(loaded===mathFormalizationResult)renderMathFormalization(loaded);}}catch(e){if(snapshotRev===rev&&requestId===checkGeneration){state('verifyState','Unavailable','dirty');$('output').textContent=e.message;notice('Checker unavailable: '+e.message,true);}}finally{if(requestId===checkGeneration){if(checkController===controller)checkController=null;$('check').disabled=false;}}};

function traceGoalText(goals){
  if(!goals.length)return ui.t('No goals remain.');
  return goals.map((goal,index)=>{
    const context=(goal.localContext||[]).map(decl=>decl.name+' : '+decl.type).join('\n');
    return 'Goal '+(index+1)+': '+goal.target+(context?'\n'+ui.t('Local context')+':\n'+context:'');
  }).join('\n\n');
}
function renderTacticTrace(result){
  const root=$('tacticTrace');root.replaceChildren();
  const tactics=Array.isArray(result?.tactics)?result.tactics:[];
  if(!tactics.length){root.append(element('li',ui.t('No tactic entries were recorded for this proof.')));return;}
  for(const tactic of tactics){
    const item=element('li',undefined,'traceStep');
    const range=tactic.sourceRange;
    if(range){
      item.append(element('div',ui.t('Source range')+': '+ui.t('line')+' '+range.start.line+':'+range.start.column+'–'+range.end.line+':'+range.end.column+' · '+ui.t('UTF-8 byte range')+' ['+range.startByte+', '+range.endByte+')','traceRange'));
    }
    item.append(element('pre',tactic.syntax||'','traceSyntax'));
    item.append(element('h4',ui.t('Goals before')));
    item.append(element('pre',traceGoalText(tactic.goalsBefore||[]),'traceGoals'));
    item.append(element('h4',ui.t('Goals after')));
    item.append(element('pre',traceGoalText(tactic.goalsAfter||[]),'traceGoals'));
    const locals=[...new Set((tactic.referencedLocals||[]).map(ref=>ref.name))];
    const declarations=[...new Set(tactic.referencedDeclarations||[])];
    const references=[...locals,...declarations];
    if(references.length)item.append(element('p',ui.t('Recorded references')+': '+references.join(', '),'traceReferences'));
    if(tactic.opaque)item.append(element('p',ui.t('No child TermInfo expression was recorded; this tactic maps to its whole source range.'),'hint'));
    else if((tactic.termInfoCount||0)>0)item.append(element('p',ui.t('TermInfo was recorded; this is not necessarily a complete dependency list.'),'hint'));
    root.append(item);
  }
}
$('traceProof').onclick=async()=>{
  if(!local){$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');return;}
  const snapshotRev=rev,source=lean.value,button=$('traceProof');
  button.disabled=true;$('traceStatus').textContent=ui.t('Tracing this revision in Lean…');
  try{
    const result=await api('trace',{source});
    if(snapshotRev!==rev)return;
    lastTacticTrace=result;renderTacticTrace(result);
    $('traceStatus').textContent=ui.t(result.tactics?.length?"Captured tactic trace from Lean's elaboration.":"Lean returned no tactic information for this proof.");
  }catch(error){
    if(snapshotRev===rev){$('tacticTrace').replaceChildren();$('traceStatus').textContent=error.message;}
  }finally{button.disabled=false;}
};
if(!local){$('traceProof').disabled=true;$('traceStatus').textContent=ui.t('Tactic tracing requires the local Lean backend.');}

function renderTyped(node,container,depth=0){
  if(!node||typeof node.kind!=='string'||depth>12)return;
  const block=element('details',undefined,'typedNode');block.open=depth<3;
  if(typeof node.path==='string')block.dataset.proofPath=node.path;
  const title=element('summary');
  const label={assume:'Assume',introduce:'Introduce',apply:'Apply',let:'Establish local binding',hypothesis:'Use hypothesis',reference:'Use declaration',opaque:'Opaque term',witness:'Choose witness'}[node.kind]||node.kind;
  title.append(element('strong',label+(node.binder?' '+node.binder:node.reference?' '+node.reference:'')));
  block.append(title);
  if(node.editable&&node.path&&local&&!projectActive){const edit=element('button',node.kind==='witness'?'Replace witness':'Replace this proof','typedEdit');edit.onclick=()=>openPatch(node);block.append(edit);}
  const typ=element('div',undefined,'typedType');typ.append(element('span','Type / conclusion','eyebrow'));typ.append(element('code',node.type||''));block.append(typ);
  if(node.binderType)block.append(element('code','Binder: '+node.binderType));
  if(node.referenceType)block.append(element('code','Reference type: '+node.referenceType));
  const term=element('details');term.append(element('summary','Elaborated term'));term.append(element('pre',node.term||''));block.append(term);
  for(const child of node.children||[])renderTyped(child,block,depth+1);
  container.append(block);
}
function findTypedNode(root,path){
  if(!root)return null;
  if(root===typedRoot&&proofIndex)return proofIndex.find(path);
  if(root.path===path)return root;
  for(const child of root.children||[]){const found=findTypedNode(child,path);if(found)return found;}
  return null;
}
// Only exact, synchronized built-in source gets an offline authored reading.
function showStaticNarrative(){
  const target=$('typedNarrative'), treeContainer=$('typedTree');target.replaceChildren();treeContainer.replaceChildren();
  target.classList.remove('staleReading');treeContainer.classList.remove('staleReading');
  const lang=$('typedLanguage').value;
  const source=base&&clean()?lean.value:null;
  const cached=staticProofs.get(source);
  if(cached){
    $('typedStatus').textContent='Build-time Lean extraction · exact built-in source · no live checking.';
    target.append(element('div',ui.t('BUILD-TIME LEAN EXTRACTION · READ-ONLY'),'eyebrow'));
    target.append(element('p',staticToolchain,'hint'));
    for(const row of narrate(cached,lang,{style:'detail'})){
      const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
      line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
      if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
      target.append(line);
    }
    renderTyped(cached,treeContainer);
    return;
  }
  const authored=source?authoredNarrative(source,lang):null;
  $('typedStatus').textContent=authored?'Static example · authored reading, not an elaborated proof tree.':'Static demo: select a built-in example for multilingual reading; arbitrary proof extraction requires local Lean.';
  if(!authored)return;
  target.append(element('div',ui.t('AUTHORED EXAMPLE · NOT VERIFIED'),'eyebrow'));
  const statement=element('p');appendNarrative(statement,authored.statement);target.append(statement);
  for(const [line,parts] of Object.entries(authored.steps)){
    const row=element('div',undefined,'derivedStep');
    row.append(element('span',line+' ','inferenceNumber'));appendNarrative(row,parts);target.append(row);
  }
}
function refreshAuthoredReading(){
  if(!ir)return;
  const lang=$('typedLanguage').value, authored=authoredNarrative(renderLean(ir),lang);
  if(!authored)return;
  const statement=$('statement');statement.replaceChildren();appendNarrative(statement,authored.statement);
  for(const n of ir.nodes){
    const content=document.querySelector('#reading [data-node="'+n.id+'"] .steptext');
    if(content&&authored.steps[n.leanLine]){content.replaceChildren();appendNarrative(content,authored.steps[n.leanLine]);}
  }
  $('narrativeStatus').textContent=['en','zh','ja'].includes(lang)?'Authored example · alignment not formally certified':'Authored example · English fallback for this language pack.';
}
function showTypedNarrative(){
  if(projectExtracted){showProjectTypedNarrative();return;}
  if(!local){showStaticNarrative();return;}
  const target=$('typedNarrative');target.replaceChildren();if(!typedRoot)return;
  target.append(element('div','DERIVED READING · TYPE-DRIVEN','eyebrow'));
  const wordingByKey=new Map(wording.map(a=>[a.anchor,a.text]));
  const detached=wording.filter(a=>!proofIndex.unique(a.anchor));if(detached.length){const details=element('details');details.append(element('summary',detached.length+' detached author annotation(s)'));for(const a of detached){const p=element('p',a.path+' · '+a.text);const b=element('button','Copy to exploration');b.onclick=()=>appendNotes('Detached wording: '+a.text);const attach=element('button','Reattach to selected step');attach.type='button';
    attach.onclick=()=>{
     if(!patchNode||!clean()||proofIndex?.find(patchNode.path)!==patchNode){notice('Select a current proof step before reattaching wording.',true);return;}
     try{
      wording=reattachWording(wording,typedRoot,a.anchor,patchNode);
      $('wordingInput').value=wordingFor(typedRoot,patchNode,wording);
      $('wordingStatus').textContent='Reattached by author; Lean unchanged.';
      showTypedNarrative();persist();notice('Author wording reattached without changing Lean.');
     }catch(e){notice(e.message,true);}
    };
    p.append(b,attach);details.append(p);}target.append(details);}
  for(const row of narrate(typedRoot,$('typedLanguage').value,{collapsed:foldedPaths,counts:proofIndex.counts,style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(row.depth,6)*9+'px';
    const lang=$('typedLanguage').value;
    if(row.foldable){
      const toggle=element('button',row.folded?'▸':'▾','proofDisclosure');
      toggle.setAttribute('aria-expanded',String(!row.folded));
      toggle.setAttribute('aria-label',(row.folded?'Expand ':'Collapse ')+row.path);
      toggle.onclick=()=>{if(row.folded)foldedPaths.delete(row.path);else foldedPaths.add(row.path);showTypedNarrative();};
      line.append(toggle);
    }
    const owner=findTypedNode(typedRoot,row.path);const authored=proofIndex.wording(owner,wordingByKey);if(row.stepLabel)line.append(element('span',row.stepLabel+' ','inferenceNumber'));if(authored)line.append(element('span',authored+' ','authorWording'));line.append(document.createTextNode(row.phrase+' '));formula(line,row.expr);
    if(row.bindingValue){line.append(document.createTextNode(' := '));formula(line,row.bindingValue);}
    if(row.premises?.length){const premises=element('div',undefined,'narrativePremises');premises.append(element('span',({en:'Premises shown:',zh:'所用前提：',ja:'表示された前提：'})[lang]||'Premises shown:'));for(const p of row.premises){const detail=element('span',p.label||p.term||p.type,'premiseRef');detail.title=p.type;if(p.path)detail.dataset.proofPath=p.path;premises.append(detail);}line.append(premises);}
    if(row.folded)line.append(element('span',' · '+row.hiddenCount+' '+phrase(lang,'hidden'),'foldCount'));
    if(row.truncated||row.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    if(local&&row.editable){
      const node=findTypedNode(typedRoot,row.path);
      if(node){
        const lang=$('typedLanguage').value;
        const edit=element('button',phrase(lang,'edit'),'narrativeEdit');
        edit.dataset.proofPath=row.path;
        edit.onclick=()=>{if(findTypedNode(typedRoot,row.path)===node)openPatch(node);};
        line.append(edit);
      }
    }
    target.append(line);
  }
}
function showProjectTypedNarrative(){
  const {row,result}=projectExtracted,target=$('typedNarrative'),lang=$('typedLanguage').value;target.replaceChildren();
  target.append(element('div','LEAN-ELABORATED IMPORTED DECLARATION · READ-ONLY','eyebrow'));
  target.append(element('p',`从 ${result.source.module} 的 Lean elaboration 读取 ${row.qualifiedName} 的实际证明项。下列叙述按类型与证明项结构生成；tactic 代码通常已被 elaborator 展开或压缩，不能据此恢复作者原来的逐步论述。下方的源码观察来自 Lean InfoTree，独立于证明项的结构化解读。`,'hint'));
  if(result.proofStatus==='contains_sorryAx')target.append(element('p','未完成证明义务：传递公理列表含 sorryAx。该声明不能表述为已完成的实质证明。','projectWarning'));
  const axioms=element('details',undefined,'projectAxioms');const summary=element('summary',`Lean 报告的传递公理 (${result.axioms.length})`);axioms.append(summary);
  axioms.append(element('code',result.axioms.length?result.axioms.join(', '):'[]'));target.append(axioms);
  if(projectExtracted.narrative){
    const draft=projectExtracted.narrative,section=element('section',undefined,'projectNarrativeDraft');
    section.append(element('div','AI 草稿 · Lean 证据链接 · 数学叙事忠实度未验证','eyebrow'));
    section.append(element('strong',draft.title||`${row.qualifiedName} · 中文阅读草稿`));
    section.append(element('p','这是基于所选源码、Lean 证明项、InfoTree 目标观察和传递公理生成的待审稿。引文可跳转到对应证据；引文存在不等于中文解释已被形式化验证。','hint'));
    for(const paragraph of draft.paragraphs||[]){
      const item=element('p',paragraph.text,'projectNarrativeParagraph');
      item.dataset.grounding=paragraph.grounding;
      for(const id of paragraph.evidence||[]){
        const ref=(draft.evidenceCatalog||[]).find(entry=>entry.id===id);if(!ref)continue;
        const button=element('button',narrativeEvidenceLabel(ref),'projectNarrativeEvidence');button.type='button';
        button.onclick=()=>selectProjectNarrativeEvidence(ref);item.append(' ',button);
      }
      section.append(item);
    }
    if(draft.coverage?.partial)section.append(element('p','证据输入经过截断或省略；当前内容只是阶段性提纲。','projectWarning'));
    for(const limitation of draft.limitations||[])section.append(element('small',limitation,'projectNarrativeLimitation'));
    target.append(section);
  }
  if(lang==='zh'&&projectSourceTrace)appendProjectTraceReading(target,projectSourceTrace);
  for(const step of narrate(result.tree,lang,{style:$('narrativeStyle').value})){
    const line=element('div',undefined,'derivedStep');line.style.marginLeft=Math.min(step.depth,6)*9+'px';
    line.append(document.createTextNode(step.phrase+' '));formula(line,step.expr);
    const referenced=step.reference&&projectDeclarationsByName.get(step.reference);
    if(referenced){const jump=element('button',`源码 ${referenced.qualifiedName} · ${referenced.path}:${referenced.line}`,'projectReferenceJump');jump.type='button';jump.dataset.projectReference=referenced.qualifiedName;jump.onclick=()=>{projectSelection={path:referenced.path,declaration:referenced};clearProjectExtraction();renderProjectNavigation();showProjectDeclaration(referenced);loadProjectFile(referenced.path,referenced);setView('project');notice(`已跳转至 ${referenced.qualifiedName} 的源码声明。`);};line.append(jump);}
    if(step.truncated||step.omittedProofArguments)line.append(element('span',phrase(lang,'limited'),'foldCount'));
    target.append(line);
  }
}
function appendProjectTraceReading(target,trace){
  const tactics=trace.tactics.filter(tactic=>tactic.sourceRange&&tactic.goalsBefore?.length);
  if(!tactics.length)return;
  const section=element('section',undefined,'projectTraceReading');
  section.append(element('h3','原源码中的目标与局部上下文'));
  const seen=new Set();
  for(const tactic of tactics){
    const range=tactic.sourceRange;
    const key=range.startByte+':'+range.endByte;
    if(seen.has(key))continue;
    seen.add(key);
    const step=element('details',undefined,'derivedStep');
    const snippet=(tactic.syntax||'').trim().split('\n')[0].slice(0,100);
    step.append(element('summary',`第 ${range.start.line} 行 · ${snippet}`));
    const jump=element('button','定位原 Lean','projectTraceLink');
    jump.type='button';
    jump.onclick=()=>selectProjectTraceRange(range);
    step.append(jump);
    for(const goal of tactic.goalsBefore){
      const before=element('p','当前目标：');
      formula(before,goal.target);
      step.append(before);
      if(goal.localContext?.length){
        const locals=element('details');
        locals.append(element('summary','此目标的局部上下文'));
        for(const entry of goal.localContext){
          const binding=element('div',entry.name+'：');
          formula(binding,entry.type);
          locals.append(binding);
        }
        step.append(locals);
      }
    }
    const after=tactic.goalsAfter||[];
    if(after.length){
      const remaining=element('div','执行后剩余目标：');
      for(const goal of after){const line=element('div');formula(line,goal.target);remaining.append(line);}
      step.append(remaining);
    }else step.append(element('p','执行后没有剩余目标。'));
    const refs=[...(tactic.referencedDeclarations||[]),...(tactic.referencedLocals||[]).map(local=>local.name)];
    if(refs.length)step.append(element('p','Lean 记录的引用：'+refs.join('、')));
    section.append(step);
  }
  target.append(section);
}
function narrativeEvidenceLabel(ref){
  if(ref.kind==='selected-source')return `定理源码 ${ref.path||''}`;
  if(ref.id?.startsWith('term:'))return `Lean 项 ${ref.path||ref.id.slice(5)}`;
  const line=ref.sourceRange?.start?.line;
  return `InfoTree 源码${line?` L${line}`:''}`;
}
function selectProjectNarrativeEvidence(ref){
  if(ref.id?.startsWith('term:')){focusProjectProofNode(ref.path||ref.id.slice(5));return;}
  if(ref.sourceRange){selectProjectTraceRange(ref.sourceRange);notice('已定位到被引用的 Lean 源码证据。');return;}
  notice('该证据没有可映射到原文件的源码范围。',true);
}
async function draftProjectNarrative({consented=false}={}){
  if(!projectExtracted||!local){notice('请先通过本地项目后端提取一个 Lean 定理。',true);return;}
  const {row}=projectExtracted;
  if(!consented&&!confirm('将只把当前所选定理的源码片段、Lean 证明项、InfoTree 目标观察和公理清单发送给本地配置的 AI 服务。不会发送项目其他文件。AI 中文叙事未经形式化验证，继续吗？'))return;
  const file=projectIndex?.filesByPath.get(row.path);if(!file){notice('所选项目源码已不可用，请重新打开项目。',true);return;}
  const button=$('draftProjectNarrative'),generation=projectGeneration;button.disabled=true;$('typedStatus').textContent='正在重新提取所选源码与 Lean 证据，并请求一份带可跳转引文的中文阅读草稿…';
  try{
    const digest=await crypto.subtle.digest('SHA-256',await file.arrayBuffer());
    const sha256=Array.from(new Uint8Array(digest),byte=>byte.toString(16).padStart(2,'0')).join('');
    if(generation!==projectGeneration||projectExtracted?.row!==row||projectSelection?.declaration!==row)return;
    const draft=await api('project-narrative',{path:row.path,declaration:row.qualifiedName,sha256});
    if(generation!==projectGeneration||projectExtracted?.row!==row)return;
    if(draft.schema!==1||!Array.isArray(draft.paragraphs)||!Array.isArray(draft.evidenceCatalog))throw Error('The backend returned an invalid evidence-linked narrative.');
    projectExtracted.narrative=draft;showProjectTypedNarrative();
    $('typedStatus').textContent=`AI 生成的中文阅读候选已引用 ${draft.evidenceCatalog.length} 条证据；Lean 检查的是原始证明项，不是中文叙述的忠实度。${draft.proofStatus==='contains_sorryAx'?' 检测到传递 sorryAx，定理仍未完成。':''}`;
  }catch(error){if(generation===projectGeneration&&projectExtracted?.row===row)$('typedStatus').textContent=error.message;}
  finally{button.disabled=false;}
}
function refreshLanguageOptions(selected){
  const select=$('typedLanguage');select.replaceChildren();
  for(const p of languagePacks()){const o=element('option',p.label);o.value=p.id;select.append(o);}
  select.value=languagePacks().some(p=>p.id===selected)?selected:'en';
  $('ruleConcepts').replaceChildren();
  for(const label of conceptLabels()){const o=element('option');o.value=label;$('ruleConcepts').append(o);}
}
try{for(const p of JSON.parse(localStorage.getItem('leanduet.languages.v1')||'[]'))registerPack(p);}catch(e){$('languageStatus').textContent='Stored language pack rejected: '+e.message;}
refreshLanguageOptions(localStorage.getItem('leanduet.language')||ui.language());
try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}
$('typedLanguage').onchange=()=>{try{localStorage.setItem('leanduet.language',$('typedLanguage').value);}catch{}refreshAuthoredReading();showTypedNarrative();};
$('importLanguage').onclick=()=>$('languageFile').click();
$('languageFile').onchange=async()=>{
  const f=$('languageFile').files[0];if(!f)return;
  try{if(f.size>262144)throw Error('Language pack exceeds 256 KiB.');
    const p=registerPack(JSON.parse(await f.text()));
    localStorage.setItem('leanduet.languages.v1',JSON.stringify(customPacks()));
    refreshLanguageOptions(p.id);$('typedLanguage').onchange();$('languageStatus').textContent='Loaded '+p.label+' · data-only language pack.';
  }catch(e){$('languageStatus').textContent=e.message;}
  finally{$('languageFile').value='';}
};
$('narrativeStyle').onchange=showTypedNarrative;
$('collapseProof').onclick=()=>{foldedPaths=outlinePaths(typedRoot);showTypedNarrative();};
$('expandProof').onclick=()=>{foldedPaths.clear();showTypedNarrative();};
$('draftProjectNarrative').onclick=draftProjectNarrative;
function openPatch(node){
  if(!clean()||!typedRoot||proofIndex?.find(node.path)!==node)return;
  clearDraftChoices();draftSession.reset();patchNode=node;patchCandidate=null;interpretVersion++;clearTimeout(interpretTimer);$('interpretPanel').hidden=node.kind==='witness';$('interpretPanel').open=false;$('interpretText').value='';$('aiInterpretText').value='';$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='';$('interpretAiPanel').open=false;$('interpretResults').replaceChildren();$('interpretStatus').textContent='';$('typedPatch').hidden=false;$('applyPatch').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='';$('irInspector').open=false;
  $('abstractPanel').hidden=node.kind==='witness';$('abstractPanel').open=false;$('abstractOutput').textContent='';$('abstractStatus').textContent='';$('factorProof').disabled=true;
  $('wordingInput').value=wordingFor(typedRoot,node,wording);$('wordingStatus').textContent='Author wording, not a checked assertion.';$('patchTarget').textContent=node.path+' · '+node.type;$('patchTerm').value=node.term||'';
  $('chainEditor').hidden=node.kind==='witness';$('chainEditor').open=false;$('chainText').value='';$('draftTranslation').replaceChildren();$('chainStatus').textContent='';$('chainBindings').replaceChildren();
  $('formulaRecovery').textContent='';$('setPreimageNotation').checked=false;$('ruleSearch').hidden=node.kind==='witness';$('ruleResults').replaceChildren();$('ruleIntent').value='';$('formulaGoal').value='';$('formulaPreview').textContent='';$('ruleStatus').textContent='Leave blank for goal-type search. You can also specify a rule and required premises.';
  const witness=(node.children||[]).find(x=>x.kind==='witness');
  const evidence=(node.children||[]).find(x=>x.kind!=='witness');
  const paired=node.reference==='Exists.intro'&&witness&&evidence;
  $('witnessPair').hidden=!paired;
  if(paired){$('witnessValue').value=witness.term||'';$('witnessEvidence').value=evidence.term||'';}
  $('patchScope').replaceChildren();$('patchChoices').replaceChildren();$('usedContextOnly').checked=false;
  const scope=node.scope||[];
  for(const d of scope){
    const row=element('div',undefined,'scopeRow');
    const info=element('div');info.append(element('code',d.type));
    row.dataset.needed=String(d.neededForContext===true);
    const dependencies=(d.dependsOn||[]).map(index=>scope.find(x=>x.contextIndex===index)).filter(Boolean);
    if(dependencies.length||d.hiddenDependencies)info.append(element('small','Context dependencies: '+dependencies.map(x=>x.name+' (#'+x.contextIndex+')').join(', ')+(d.hiddenDependencies?' · '+d.hiddenDependencies+' internal declaration(s)':''),'dependencyUse'));
    const usage=[d.usedInTerm?'term':null,d.usedInType?'type':null].filter(Boolean);
    if(usage.length)info.append(element('small','Direct occurrence: '+usage.join(' + '),'dependencyUse'));
    else if(d.neededForContext)info.append(element('small','Indirect context dependency','dependencyUse'));
    if(scope.filter(x=>x.name===d.name).length>1)row.dataset.contextIndex=String(d.contextIndex);
    row.append(element('strong',d.name+(row.dataset.contextIndex?' (#'+d.contextIndex+')':'')),info);$('patchScope').append(row);
    // Only offer unambiguous simple names; the actual term must still pass Lean.
    if(d.matchesGoal&&/^[A-Za-z_][A-Za-z0-9_']*$/.test(d.name)&&scope.filter(x=>x.name===d.name).length===1){
      const button=element('button',(node.kind==='witness'?($('typedLanguage').value==='zh'?'选取对象 ':'Choose object '):($('typedLanguage').value==='zh'?'使用假设 ':'Use hypothesis '))+d.name,'suggestion');
      button.onclick=()=>{$('patchTerm').value=d.name;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
      $('patchChoices').append(button);
    }
  }
  for(const a of node.applications||[]){
    const safe=n=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)&&scope.filter(x=>x.name===n).length===1;
    if(!safe(a.function)||!safe(a.argument))continue;
    const term=a.function+' '+a.argument;
    const button=element('button',($('typedLanguage').value==='zh'?'应用 ':'Apply ')+a.function+($('typedLanguage').value==='zh'?' 于 ':' to ')+a.argument,'suggestion');
    button.onclick=()=>{$('patchTerm').value=term;$('patchTerm').dispatchEvent(new Event('input'));$('patchTerm').focus();};
    $('patchChoices').append(button);
  }
  $('patchSuggestions').hidden=!$('patchChoices').children.length;
  $('patchPreview').textContent='';$('patchStatus').textContent=node.kind==='witness'?'Choose a new witness. Lean will recheck all dependent proof obligations; the unchanged evidence may become invalid.':'Edit the local proof term. Lean will check its type and the entire exported theorem.';
  $('typedPatch').scrollIntoView({block:'nearest'});$('patchTerm').focus();
}
$('abstractProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('abstractProof').disabled=true;$('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Abstracting the dependency-closed proof…';
  try{
    const r=await api('abstract',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.exportNote+' · '+r.parameters.length+' context declarations.';$('factorProof').disabled=!r.exportShapePreserved;
    $('abstractOutput').textContent=r.source||('Closed judgment (not certified as standalone source):\n'+r.type+'\n\n'+r.term);
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{$('abstractProof').disabled=false;}
};
$('factorProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev;
  $('factorProof').disabled=true;$('abstractOutput').textContent='';$('abstractStatus').textContent='Checking the factored two-theorem source…';
  try{
    const r=await api('factor',{source:lean.value,path:node.path});
    if(revision!==rev||node!==patchNode)return;
    $('abstractStatus').textContent=r.note+' Preview only: copy the source into a separate Lean document.';
    $('abstractOutput').textContent=r.source;
  }catch(e){if(revision===rev&&node===patchNode)$('abstractStatus').textContent=e.message;}
  finally{if(revision===rev&&node===patchNode)$('factorProof').disabled=false;}
};
$('inspectIR').onclick=async()=>{
  if(!patchNode||!clean()||!local)return;
  const node=patchNode,revision=rev,input=$('formulaGoal').value,preimageNotation=$('setPreimageNotation').checked;
  $('inspectIR').disabled=true;$('irOutput').textContent='';$('irStatus').textContent='Reading structured Lean judgment…';
  try{
    const formula=node.kind!=='witness'&&input.trim()?compileFormula(input,{preimageNotation}).lean:'';
    const ir=validateJudgment(await api('ir',{source:lean.value,path:node.path,formula}));
    if(revision!==rev||node!==patchNode||input!==$('formulaGoal').value||preimageNotation!==$('setPreimageNotation').checked)return;
    $('irOutput').textContent=JSON.stringify(ir,null,2);
    const match=ir.judgment.formula;
    $('irStatus').textContent=(ir.judgment.roundTrip?.checked?'Lean round trip checked · fresh context · ':'Scope and structure validated · ')+ir.judgment.context.length+' local declarations'+(match?(match.matchesGoal?' · formula matches goal':' · formula does not match goal'):'');
    // Recover a proof citation through the actual declaration telescope.
    // Keep IR inspection usable even when the proof is outside this fragment.
    const source=lean.value;
    const current=()=>revision===rev&&node===patchNode&&source===lean.value&&input===$('formulaGoal').value&&preimageNotation===$('setPreimageNotation').checked;
    try{
      const rule=proofDeclarationName(ir);
      const inventory=await api('declaration-signatures',{source,names:[rule]});
      if(!current())return;
      const citation=recoverProofCitation(ir,inventory,document.documentElement.lang==='zh-CN'?'zh':'en');
      const results=await api('declaration-applications',{source,path:node.path,plans:citation.plan.plans});
      if(!current())return;
      const fidelity=checkProofCitation(ir,inventory,citation,results);
      $('irStatus').textContent+=' · '+fidelity.status;
      $('irOutput').textContent=JSON.stringify({citation:citation.text,fidelity:fidelity.status,original:ir},null,2);
    }catch(e){if(current())$('irStatus').textContent+=' · proof citation unavailable: '+e.message;}
  }catch(e){if(revision===rev&&node===patchNode)$('irStatus').textContent=e.message;}
  finally{$('inspectIR').disabled=false;}
};
$('inspectRecursiveProof').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&source===lean.value;
  $('inspectRecursiveProof').disabled=true;
  $('irOutput').textContent='';$('irStatus').textContent='Reading recursive native proof structure…';
  try{
    const ir=await api('recursive-proof-ir',{source,path:node.path});
    if(!current())return;
    const result=reconstructProofIR(ir);
    $('irStatus').textContent=result.nodes+' checked proof occurrences · '+result.opaque+' opaque · exact native reconstruction (not prose fidelity)';
    $('irOutput').textContent=JSON.stringify(result,null,2);
  }catch(e){if(current())$('irStatus').textContent=e.message;}
  finally{$('inspectRecursiveProof').disabled=false;}
};
$('recoverFormula').onclick=async()=>{
  if(!patchNode||!clean()||!local||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,source=lean.value;
  const current=()=>revision===rev&&node===patchNode&&lean.value===source;
  $('recoverFormula').disabled=true;$('formulaRecovery').textContent='Recovering notation from exact Lean declarations…';
  try{
    const ir=await api('ir',{source,path:node.path});
    if(!current())return;
    const result=await recoverExpressionFormulaFromEnvironment(ir,async names=>{
      if(!current())throw Error('Source revision changed.');
      return api('declaration-signatures',{source,names});
    });
    const checked=await api('ir',{source,path:node.path,formula:result.lean});
    if(!current())return;
    const fidelity=checkExpressionRealization(ir,checked);
    $('formulaRecovery').textContent=result.text+'\n\nLean candidate: '+result.lean+'\n\n'+fidelity.status+
      '\nThis is a bounded notation view of the goal; no source was changed.';
  }catch(e){if(current())$('formulaRecovery').textContent=e.message;}
  finally{$('recoverFormula').disabled=false;}
};
$('usedContextOnly').onchange=()=>{for(const row of $('patchScope').children)row.hidden=$('usedContextOnly').checked&&row.dataset.needed!=='true';};
$('ruleIntent').addEventListener('input',()=>{$('ruleResults').replaceChildren();$('ruleStatus').textContent='Query changed. Search again.';});
$('setPreimageNotation').onchange=()=>$('formulaGoal').dispatchEvent(new Event('input'));
$('formulaGoal').addEventListener('input',()=>{
  $('formulaRecovery').textContent='';$('irOutput').textContent='';$('irStatus').textContent='Formula changed. Inspect again.';
  $('ruleResults').replaceChildren();$('ruleStatus').textContent='Formula changed. Search again.';
  const s=$('formulaGoal').value.trim();
  try{$('formulaPreview').textContent=s?'Lean candidate: '+compileFormula(s,{preimageNotation:$('setPreimageNotation').checked}).lean:'';}
  catch(e){$('formulaPreview').textContent=e.message;}
});
$('findRules').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,snapshotRev=rev,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const target=$('ruleResults');target.replaceChildren();
  $('findRules').disabled=true;$('ruleStatus').textContent='Searching in the selected Lean context…';
  try{
    const intent=parseRuleIntent(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const r=await api('search',{source:lean.value,path:node.path,...intent,formula});
    if(snapshotRev!==rev||patchNode!==node||$('ruleIntent').value!==query||$('formulaGoal').value!==formulaInput||$('setPreimageNotation').checked!==notation)return;
    const candidates=r.candidates||[];
    $('ruleStatus').textContent=candidates.length?candidates.length+' locally closed candidate(s) · select one, then check replacement.':'No closed candidate found in the bounded search. This is not a proof of impossibility.';
    for(const c of candidates){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule),element('code',c.term));
      const use=element('button','Use this proof');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
    }
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('ruleStatus').textContent=e.message;}
  finally{$('findRules').disabled=false;}
};
$('inspectObjectConstruction').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('objectConstruction').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('objectConstruction').value===input;
  const target=$('ruleResults');target.replaceChildren();$('inspectObjectConstruction').disabled=true;
  try{
    const request=parseObjectConstructionRequest(input);
    const result=await api('object-obligations',{source,path:node.path,...request});
    if(!current())return;
    if(result?.schema!==1||result.format!=='leanduet.object-obligations')throw Error('Invalid object construction result.');
    $('ruleStatus').textContent=result.status==='locally-checked'?'Object locally checked; no source change.':'Object construction blocked; no object introduced.';
    target.append(element('strong',result.rule+' : '+result.expected));
    for(const o of result.obligations){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',o.display),element('small',o.choices.length?'Matching local proof slots: '+o.choices.map(c=>c.slot).join(', '):'No matching local proof identified.'));
      target.append(row);
    }
    if(result.judgment)target.append(element('code',result.judgment.termDisplay));
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('inspectObjectConstruction').disabled=false;}
};
$('checkWitnessDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('checkWitnessDiscourse').disabled=true;
  try{
    const intro=/^(任取|假设)/u.test(input.trim());
    const request=intro?parseIntroDiscourse(input):parseWitnessDiscourse(input);
    const output=await api(intro?'intro-discourse':'witness-discourse',{source,path:node.path,request});
    if(!current())return;
    if(output?.schema!==1||output.format!==(intro?'leanduet.intro-discourse':'leanduet.witness-discourse'))throw Error('Invalid scoped witness result.');
    $('ruleStatus').textContent=output.complete?output.candidates.length+' checked closed proof(s); no automatic selection.':'Witness branch unresolved; no proof exported.';
    for(const j of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('code',j.termDisplay));
      const use=element('button','Stage displayed text for replacement check');
      use.onclick=()=>{if(!current())return;$('patchTerm').value=j.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));};
      row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('checkWitnessDiscourse').disabled=false;}
};
$('discoverDiscourse').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,input=$('discourseInference').value;
  const current=()=>revision===rev&&patchNode===node&&lean.value===source&&$('discourseInference').value===input;
  const target=$('ruleResults');target.replaceChildren();$('discoverDiscourse').disabled=true;
  try{
    const passage=parseDiscoursePassage(input);
    $('ruleStatus').textContent='Resolving proposition references and retrieving direct native declarations…';
    const checked=await api('discourse-passage',{source,path:node.path,steps:passage.steps.map(frame=>({...(frame.rule?{rule:frame.rule,objects:frame.objects}:{}),premises:frame.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean}),conclusion:frame.conclusion.lean}))});
    if(!current())return;
    if(checked?.schema!==1||checked.format!=='leanduet.discourse-passage-results'||!checked.steps.length)throw Error('Invalid discourse result.');
    const output=checked.steps.at(-1),frame=passage.steps[checked.steps.length-1];
    for(let i=0;i<checked.steps.length;i++)target.append(element('small','Step '+(i+1)+': '+checked.steps[i].candidates.length+' checked candidate(s)'));
    if(!checked.complete){$('ruleStatus').textContent='Passage unresolved at step '+checked.steps.length+'; no final proof exported.';return;}
    $('ruleStatus').textContent=output.candidates.length+' checked direct applications; '+output.attempts+' attempts'+(output.truncated?' (bounded search incomplete)':'')+'. No automatic selection.';
    for(const [i,domain] of output.premiseDomains.entries()){
      target.append(element('small',frame.premises[i].source+' → '+(domain.length?domain.map(d=>d.kind==='proof'?'preceding proof '+(d.discourseStep+1):'slot '+d.slot).join(', '):'unresolved: no matching local fact')));
    }
    for(const c of output.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule),element('code',c.judgment.termDisplay),element('small','Premise order: '+c.premiseOrder.map(i=>i+1).join(', ')));
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current())return;$('patchTerm').value=c.judgment.termDisplay;$('patchTerm').dispatchEvent(new Event('input'));
      };row.append(use);target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('discoverDiscourse').disabled=false;}
};
$('resolveTypedConcept').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness'||!local)return;
  const node=patchNode,revision=rev,source=lean.value,query=$('ruleIntent').value,formulaInput=$('formulaGoal').value,notation=$('setPreimageNotation').checked;
  const mode=$('inferConceptConclusion').checked?'infer':'check';
  const current=()=>($('inferConceptConclusion').checked?'infer':'check')===mode&&revision===rev&&patchNode===node&&lean.value===source&&$('ruleIntent').value===query&&$('formulaGoal').value===formulaInput&&$('setPreimageNotation').checked===notation;
  const target=$('ruleResults');target.replaceChildren();
  $('resolveTypedConcept').disabled=true;$('findRules').disabled=true;
  $('ruleStatus').textContent='Checking lexical alternatives in the native context…';
  try{
    const intent=parseRuleIntentCandidates(query);
    const formula=formulaInput.trim()?compileFormula(formulaInput,{preimageNotation:notation}).lean:'';
    const ir=await api('ir',{source,path:node.path,formula});
    if(!current())return;
    const inventory=await api('declaration-signatures',{source,names:intent.rules});
    if(!current())return;
    const plan=planConceptCandidates(intent,inventory,ir,{mode});
    const results=plan.plans.length?await api('declaration-applications',{source,path:node.path,plans:plan.plans}):
      {schema:1,format:'leanduet.declaration-application-results',results:[]};
    if(!current())return;
    const resolved=resolveCheckedConcept(plan,inventory,results);
    $('ruleStatus').textContent=resolved.candidates.length+' locally checked application(s); '+resolved.unresolved.length+' unresolved. No automatic selection or source modification.';
    for(const c of resolved.candidates){
      const row=element('div',undefined,'ruleResult');
      row.append(element('strong',c.rule+' · native application'),element('code',c.term),element('small','Conclusion: '+c.ir.judgment.typeDisplay),
        element('small','Local slots: '+c.route.arguments.filter(a=>a.localSlot!==null).map(a=>a.index+' → '+a.localSlot).join(', ')));
      // Pretty-printed text may elaborate differently. Existing replacement
      // check is still required and the native route is retained separately.
      const use=element('button','Stage displayed text for replacement check');use.onclick=()=>{
        if(!current()||mode==='infer')return;
        $('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));
      };if(mode==='check')row.append(use);target.append(row);
    }
    for(const u of resolved.unresolved){
      const row=element('div',undefined,'ruleResult');row.append(element('strong',u.rule+' · unresolved'),element('small',u.reason));for(const o of u.obligations||[])row.append(element('code','Missing premise '+(o.index+1)+': '+o.display));target.append(row);
    }
  }catch(e){if(current())$('ruleStatus').textContent=e.message;}
  finally{$('resolveTypedConcept').disabled=false;$('findRules').disabled=false;}
};
$('wordingInput').oninput=()=>{if(!patchNode||!typedRoot||!clean())return;try{wording=putWording(wording,typedRoot,patchNode,$('wordingInput').value);showTypedNarrative();persist();$('wordingStatus').textContent='Author wording recorded; Lean unchanged.';}catch(e){$('wordingStatus').textContent=e.message;}};
$('saveInterpretDraft').onclick=()=>{if($('interpretText').value.trim())newObject({label:'Interpretation draft',expression:$('interpretText').value,comment:'Unverified alternatives'});};
function drawInterpretations(plan,checked=null){
  const target=$('interpretResults');target.replaceChildren();
  for(const a of plan.unresolved){const row=element('div',undefined,'ruleResult');row.append(element('strong','Unresolved · retained'),element('code',a.raw),element('small',a.reason));target.append(row);}
  if(!checked){for(const a of plan.alternatives){const row=element('div',undefined,'ruleResult');row.append(element('strong',a.origin+' · not checked'),element('code',a.term||[a.formula,a.rule,...a.required].filter(Boolean).join(' · ')));target.append(row);}return;}
  for(const row of checked.interpretations||[]){if(row.status==='locally-checked')continue;const a=plan.alternatives[row.index];const d=element('div',undefined,'ruleResult');d.append(element('strong',row.status+' · retained'),element('code',a.raw));target.append(d);}
  for(const c of rankInterpretations(plan,checked)){
    const row=element('div',undefined,'ruleResult');row.append(element('strong',c.rule+' · locally checked'),element('code',c.term),element('small','From: '+c.interpretation.raw));
    if(c.interpretation.modifiers.length)row.append(element('small','Discourse: '+c.interpretation.modifiers.join(' ')));
    const use=element('button','Use candidate');use.onclick=()=>{$('patchTerm').value=c.term;$('patchTerm').dispatchEvent(new Event('input'));};row.append(use);target.append(row);
  }
}
function planInterpretation(){const scope=(patchNode?.scope||[]).map(d=>d.name);const facts=factsFromScope(patchNode?.scope);const primary=interpretations($('interpretText').value,scope,facts);return $('includeAiInterpret').checked?mergeInterpretations(primary,interpretations($('aiInterpretText').value,scope,facts)):primary;}
async function checkInterpretations(){
  if(!patchNode||!clean()||!local||patchNode.kind==='witness'||interpretBusy)return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  const plan=planInterpretation();drawInterpretations(plan);
  if(!plan.alternatives.length){$('interpretStatus').textContent='No supported interpretation yet. Your text is retained.';return;}
  interpretBusy=true;$('interpretRun').disabled=true;$('interpretStatus').textContent='Checking bounded alternatives in Lean…';
  try{
    const r=await api('interpret',{source:lean.value,path:node.path,alternatives:plan.alternatives});
    if(revision!==rev||version!==interpretVersion||node!==patchNode)return;
    drawInterpretations(plan,r);$('interpretStatus').textContent=rankInterpretations(plan,r).length+' locally checked candidate(s). Select, then check the rebuilt proof.';
  }catch(e){if(revision===rev&&version===interpretVersion&&node===patchNode)$('interpretStatus').textContent=e.message;}
  finally{interpretBusy=false;$('interpretRun').disabled=false;if(version!==interpretVersion&&patchNode&&clean()&&$('liveInterpret').checked)scheduleInterpretation();}
}
function scheduleInterpretation(){clearTimeout(interpretTimer);if($('liveInterpret').checked&&local)interpretTimer=setTimeout(checkInterpretations,750);}
$('interpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;if($('aiInterpretText').value)$('aiInterpretStatus').textContent='Original wording changed; suggestions are retained but no longer included.';try{drawInterpretations(planInterpretation());$('interpretStatus').textContent='Draft interpretations · not yet checked';scheduleInterpretation();}catch(e){$('interpretStatus').textContent=e.message;}};
$('liveInterpret').onchange=scheduleInterpretation;
$('aiInterpretText').oninput=()=>{interpretVersion++;$('includeAiInterpret').checked=false;$('aiInterpretStatus').textContent='Review the modified alternatives before including them.';drawInterpretations(planInterpretation());};
$('includeAiInterpret').onchange=()=>{interpretVersion++;drawInterpretations(planInterpretation());scheduleInterpretation();};
$('interpretRun').onclick=checkInterpretations;
$('suggestInterpretations').onclick=async()=>{
  if(!local||!patchNode||!clean()||!$('interpretText').value.trim())return;
  if(!confirm('Send this mathematical wording, current Lean proof and selected context to your configured AI provider?'))return;
  const node=patchNode,revision=rev,version=interpretVersion,raw=$('interpretText').value;
  $('suggestInterpretations').disabled=true;$('aiInterpretStatus').textContent='Requesting unverified alternatives…';
  try{
    const r=await api('interpretations',{source:lean.value,prose:JSON.stringify({wording:raw,goal:node.type,scope:(node.scope||[]).map(x=>({name:x.name,type:x.type}))})});
    if(revision!==rev||node!==patchNode||version!==interpretVersion)return;
    if(!Array.isArray(r.lines))throw Error('Provider did not return alternatives.');
    $('aiInterpretText').value=r.lines.join('\n');$('includeAiInterpret').checked=false;
    $('aiInterpretStatus').textContent='Review or edit these unverified suggestions. Include them explicitly to check.';
    interpretVersion++;drawInterpretations(planInterpretation());
  }catch(e){if(revision===rev&&node===patchNode&&version===interpretVersion)$('aiInterpretStatus').textContent=e.message;}
  finally{$('suggestInterpretations').disabled=false;}
};
function parseChainInput(text,scope){const mode=$('chainFormat').value;return mode==='formula'?compileFormulaSequence(text,scope):mode==='natural'?draftSession.compile(text,scope,factsFromScope(patchNode?.scope),{choices:draftChoices,goal:patchNode?.type}):compileChain(text,scope);}
$('chainFormat').onchange=()=>{$('chainText').placeholder=$('chainFormat').value==='formula'?'$Q$\n$R$':$('chainFormat').value==='natural'?'建立 hq : $Q$，由 f，使用 p\n因此 $R$，由 g，使用 hq\n\n分情况讨论 h，建立 hR : $R$\n  左支 hp\n    $R$ | f hp\n  右支 hq\n    $R$ | g hq\n$R$ | hR':'Establish hq | f using p\nConclude | g using hq';$('chainText').dispatchEvent(new Event('input'));};
$('chainText').addEventListener('input',()=>{draftChoiceVersion++;if($('chainFormat').value!=='natural')clearDraftChoices();$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('chainStatus').textContent='Narrative changed. Stage the new candidate.';previewDraft({edited:true});});
function previewDraft({edited=false,choices=draftChoices}={}){
 const target=$('draftTranslation');target.replaceChildren();
 if($('chainFormat').value!=='natural'||!patchNode)return;
 try{
   const input=$('chainText').value,scope=(patchNode.scope||[]).map(d=>d.name),facts=factsFromScope(patchNode.scope);
    if(edited&&choices.size){
     // Earlier restored choices can reveal later candidate domains. Replay
     // until the choice map stabilizes; abandon migration on nonconvergence.
     const original=new Map(choices);let migrated=new Map(),stable=false;
     for(let pass=0;pass<=original.size+1;pass++){
      const probe=draftSession.evaluate(input,scope,facts,{goal:patchNode.type,choices:migrated});
      const correspondence=reconcileDraftIdentity(draftIdentity,probe.graph);
      const next=migrateDraftChoices(draftIdentity,correspondence,original);
      if(JSON.stringify([...next])===JSON.stringify([...migrated])){stable=true;break;}
      migrated=next;
     }
     choices.clear();if(stable)for(const [line,term] of migrated)choices.set(line,term);
    }
    const r=draftSession.evaluate(input,scope,facts,{choices,goal:patchNode.type});
    draftIdentity=reconcileDraftIdentity(draftIdentity,r.graph);
   const shownGroups=new Set();
   function refreshChoice(line=null,key=null){draftChoiceVersion++;$('chainBindings').replaceChildren();$('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));if(line!==null){if(key===null)draftChoices.delete(line);else draftChoices.set(line,key);} $('chainStatus').textContent='Candidate choice changed. Stage and check again.';previewDraft({choices:new Map(draftChoices)});}
   for(const x of r.rows){
     const d=element('div',undefined,'ruleResult');
     d.dataset.objectId=draftIdentity.ids.get(x.graphId||'line:'+x.line)||'';
     d.append(element('small','Line '+x.line+' · '+x.status+(x.proofStatus?' · '+x.proofStatus:'')),element('span',x.raw));
     appendResolutionStatus(d,x);
     if(x.step)d.append(element('code',['introduce','assume'].includes(x.step.kind)?'intro '+x.step.name:x.step.kind==='obtain'?'obtain ⟨'+x.step.name+', '+x.step.evidenceName+'⟩ from '+x.step.source+' : '+x.step.type+'; '+x.step.evidenceType:x.step.kind==='define'?'let '+x.step.name+' : '+x.step.type+' := '+x.step.value:x.step.kind==='establish'?'have '+x.step.name+' : '+x.step.type+' := '+x.step.application:x.step.kind==='local-lemma'?'have '+x.step.name+' : '+x.step.type+' by a scoped subproof':x.step.kind==='cases'?'cases '+x.step.source+' into '+x.step.branches.map(b=>b.constructor+' '+b.name+': '+b.type).join(' / ')+'; establish '+x.step.name+' : '+x.step.type:x.step.kind==='nat-induction'?'induction on '+x.step.inductionVariable+' with base and successor cases':x.step.kind==='and-intro'?'split conjunction into '+x.step.subgoals.map(g=>g.id+': '+g.goal).join(' and '):x.step.kind==='iff-intro'?'prove both directions of '+x.type:x.step.kind==='exists-intro'?'construct witness '+x.step.witness+' for '+x.type:x.step.kind==='classical-reductio'?'classical reductio for '+x.type+' with '+x.step.assumptionName+': '+x.step.assumptionType:'show '+x.step.type+'; '+x.step.application));
     if((x.step?.kind==='cases'||x.kind==='cases')&&x.branches?.length){
      const branches=element('details');branches.append(element('summary','Branch-local assumptions · common result '+(x.step?.name||x.name)+' : '+x.type));
      for(const branch of x.branches)branches.append(element('small',branch.constructor+' '+branch.name+' : '+branch.type+' ⊢ '+(branch.goal||x.type)+' · '+(branch.status||'open')));
      d.append(branches);
     }
     if((['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.step?.kind)||['and-intro','iff-intro','exists-intro','classical-reductio','local-lemma','nat-induction'].includes(x.kind))&&x.subgoals?.length){
      const subgoals=element('details');subgoals.append(element('summary','Child goals · '+x.type));
      for(const subgoal of x.subgoals)subgoals.append(element('small',(subgoal.key||subgoal.id)+' · '+subgoal.goal+' · '+(subgoal.status||'open')));
      d.append(subgoals);
     }
     if(x.reason)d.append(element('small',x.reason));
     if(x.rejectedCandidates?.length){
      const rejected=element('details');rejected.append(element('summary','Other operation readings ruled out by the explicit goal'));
      for(const candidate of x.rejectedCandidates){
       const line=candidate.rejectedBy?.line;
       rejected.append(element('small',candidate.term+' · '+candidate.schema+(line?' · conflicts with line '+line+' goal '+candidate.rejectedBy.goal:'')));
      }
      d.append(rejected);
     }
     if(x.constraints?.length)d.append(element('small','Later structural constraints: '+x.constraints.map(c=>'line '+c.line+' ('+c.status+')').join(', ')));
     if(x.constraintGroup?.variables.length>1){
      const group=x.constraintGroup;
      if(!shownGroups.has(group.id)){
       shownGroups.add(group.id);
       const details=element('details');
       details.append(element('summary','Joint constraints · '+group.variables.map(v=>v.name).join(', ')+' · '+(group.status==='overflow'?'search incomplete':group.assignments.length+' compatible assignments')));
       for(const assignment of group.assignments.slice(0,8)){
        const item=element('div',undefined,'ruleResult');
        item.append(element('code',assignment.map((key,i)=>{const v=group.variables[i],candidate=v.domain?.find(c=>c.key===key);return v.name+' : '+(candidate?.type||'?')+' := '+(candidate?.term||key);}).join(' · ')));
        const use=element('button','Use this assignment');use.type='button';
        use.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach((v,i)=>draftChoices.set(v.line,assignment[i]));refreshChoice();};
        item.append(use);details.append(item);
       }
       if(group.assignments.length>8)details.append(element('small','Showing the first 8 assignments. Individual candidate choices can narrow the remaining possibilities.'));
       if(group.variables.some(v=>draftChoices.has(v.line))){
        const clear=element('button','Clear joint choices');clear.type='button';
        clear.onclick=()=>{if(!patchNode||!clean())return;group.variables.forEach(v=>draftChoices.delete(v.line));refreshChoice();};
        details.append(clear);
       }
       d.append(details);
      }
     }
     if(x.dependencies?.length)d.append(element('small','Depends on open obligations: '+x.dependencies.join(', ')));
     for(const c of x.candidates||[]){
      d.append(element('code',(c.type?c.type+' ← ':'')+c.term+' · '+c.schema));
      if(c.requiredCondition)d.append(element('small','After introduction, establish '+c.requiredCondition));
      if(c.evidenceType)d.append(element('small',c.evidenceName+' : '+c.evidenceType));
      if(c.constraints?.length)d.append(element('small','Compatible with the remaining goal at line '+c.constraints.at(-1).line));
      if(c.premiseFacts?.length)d.append(element('small',c.premiseFacts.map(p=>p.type+' ['+p.name+']').join(' · ')));
      const key=c.choice??c.term,selected=choices.get(x.line)===key;
      const b=element('button',selected?'Clear choice':'Use this candidate');b.type='button';
      b.onclick=()=>{
       if(!patchNode||!clean())return;
       refreshChoice(x.line,selected?null:key);
      };
      d.append(b);
     }
     target.append(d);
   }
   if(r.term)target.append(element('pre',r.term));
 }catch(e){target.append(element('p',e.message));}
}
$('compileChain').onclick=()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  try{
    const r=parseChainInput($('chainText').value,(patchNode.scope||[]).map(d=>d.name));
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    $('chainStatus').textContent=r.steps.length+' steps compiled to a candidate. Check replacement to validate with Lean.';
  }catch(e){$('chainStatus').textContent=e.message;}
};
$('inferChain').onclick=async()=>{
  if(!patchNode||!clean()||patchNode.kind==='witness')return;
  const node=patchNode,revision=rev,query=$('chainText').value,format=$('chainFormat').value,choiceVersion=draftChoiceVersion;
  $('chainBindings').replaceChildren();$('inferChain').disabled=true;
  $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));
  $('chainStatus').textContent='Inferring intermediate propositions in Lean…';
  try{
    const {steps}=parseChainInput(query,(node.scope||[]).map(d=>d.name));
    const r=await api('chain',{source:lean.value,path:node.path,steps});
    if(revision!==rev||node!==patchNode||query!==$('chainText').value||format!==$('chainFormat').value||choiceVersion!==draftChoiceVersion)return;
    if(r.status!=='inferred')throw Error('Lean did not confirm inference.');
    $('patchTerm').value=r.term;$('patchTerm').dispatchEvent(new Event('input'));
    for(const b of r.bindings){const row=element('div',undefined,'scopeRow');row.append(element('strong',b.name),element('code',b.type));$('chainBindings').append(row);}
    const goal=element('div',undefined,'scopeRow');goal.append(element('strong','Conclusion'),element('code',r.goal));$('chainBindings').append(goal);
    $('chainStatus').textContent='Intermediate propositions inferred by Lean. Check replacement before applying.';
  }catch(e){if(revision===rev&&node===patchNode&&query===$('chainText').value&&format===$('chainFormat').value&&choiceVersion===draftChoiceVersion)$('chainStatus').textContent=e.message;}
  finally{$('inferChain').disabled=false;}
};
function stageWitness(){
  if(!patchNode||$('witnessPair').hidden)return;
  try{
    $('patchTerm').value=witnessTerm($('witnessValue').value,$('witnessEvidence').value);
    $('patchTerm').dispatchEvent(new Event('input'));
    $('patchStatus').textContent='Witness and evidence staged together. Check the entire replacement.';
  }catch(e){
    $('patchTerm').value='';$('patchTerm').dispatchEvent(new Event('input'));$('patchStatus').textContent=e.message;
  }
}
$('buildWitness').onclick=stageWitness;
for(const id of ['witnessValue','witnessEvidence'])$(id).addEventListener('input',stageWitness);
$('cancelPatch').onclick=()=>{patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;};
$('patchTerm').addEventListener('input',()=>{patchCandidate=null;$('applyPatch').disabled=true;$('patchPreview').textContent='';$('patchStatus').textContent='Replacement changed. Check it again.';});
$('checkPatch').onclick=async()=>{
  if(!patchNode||!clean())return;
  const snapshotRev=rev,node=patchNode,term=$('patchTerm').value;
  patchCandidate=null;$('applyPatch').disabled=true;$('checkPatch').disabled=true;$('patchStatus').textContent='Checking local term, rebuilt proof and exported declaration…';
  try{const r=await api('patch',{source:lean.value,path:node.path,replacement:term});
    if(snapshotRev!==rev||patchNode!==node||$('patchTerm').value!==term)return;
    if(r.status!=='checked'||!r.statementDefEq||!r.proofShapePreserved)throw Error('The server did not confirm type preservation.');
    if(r.unchanged){$('patchStatus').textContent='No structural change · original source preserved exactly.';return;}
    patchCandidate=parseLean(r.source);$('patchPreview').textContent=r.source;
    $('patchStatus').textContent='Checked by Lean · same statement type · proof structure preserved after re-elaboration.';
    $('applyPatch').disabled=false;
  }catch(e){if(snapshotRev===rev&&patchNode===node)$('patchStatus').textContent=e.message;}
  finally{$('checkPatch').disabled=false;}
};
$('applyPatch').onclick=()=>{
  if(!patchCandidate||!clean())return;
  if(!confirm('Replace the current source with the checked term-style theorem? Export the original workspace first if you want to retain the tactic layout.'))return;
  install(patchCandidate);setView('reading');notice('Checked typed export applied. The local checker can recheck this revision.');
};
function scheduleTypedReading(){clearTimeout(liveTimer);if($('liveNarrative').checked)liveTimer=setTimeout(()=>{if(local&&clean())typedRequest('structure','reading');},400);}
$('liveNarrative').onchange=scheduleTypedReading;
async function typedRequest(mode,profile='full'){
  if(typedBusy)return;
  if(!clean()){notice('Synchronize first.',true);return;}
  const snapshotRev=rev;typedBusy=true;
  $('extractTerm').disabled=$('informath').disabled=true;
  $('typedStatus').textContent=mode==='structure'?'Elaborating trusted proof locally…':'Running separately installed Informath…';
  try{const source=lean.value;
    const reusable=mode==='structure'&&profile==='reading'&&source===lastTypedSource&&lastTypedTree;
    const r=reusable?{tree:lastTypedTree}:await api(mode,{source,profile});if(snapshotRev!==rev)return;
    if(mode==='structure'){$('typedTree').replaceChildren();patchNode=null;patchCandidate=null;$('typedPatch').hidden=true;$('applyPatch').disabled=true;foldedPaths.clear();typedRoot=r.tree;proofIndex=indexProof(typedRoot);if(!reusable){lastTypedSource=source;lastTypedProfile=profile;lastTypedTree=r.tree;}$('typedNarrative').classList.remove('staleReading');$('typedTree').classList.remove('staleReading');showTypedNarrative();renderTyped(r.tree,$('typedTree'));$('typedStatus').textContent='Extracted from Lean elaboration. Tree is depth-limited; inspect the original proof separately.'+(profile==='reading'?' Live reading: alternative search deferred.':'');}
    else{$('informathOutput').textContent=r.narrative;$('typedStatus').textContent='Informath output · alignment not certified.';}
  }catch(e){if(snapshotRev===rev)$('typedStatus').textContent=e.message;}
  finally{typedBusy=false;$('extractTerm').disabled=$('informath').disabled=false;if(snapshotRev!==rev&&$('liveNarrative').checked)scheduleTypedReading();}
}
$('extractTerm').onclick=()=>typedRequest('structure');$('informath').onclick=()=>typedRequest('informath');
async function ai(mode){if(!clean()){notice('Synchronize first.',true);return;}if(mode==='propose'&&!notes.value.trim()){notice('Enter a mathematical argument first.',true);return;}if(!confirm('Send the current Lean proof and notes to your configured AI provider?'))return;const snapshotRev=rev,snapshotNotes=notesRev;candidate=null;narrative=null;$('accept').disabled=$('useNarrative').disabled=true;$('propose').disabled=$('explain').disabled=true;$('proposal').textContent='Requesting unverified output…';try{const r=await api(mode,{source:lean.value,prose:notes.value});if(snapshotRev!==rev||snapshotNotes!==notesRev)return;if(mode==='explain'){narrative=r.narrative;$('proposal').textContent=narrative;$('useNarrative').disabled=false;notice('AI explanation · unverified.');return;}const next=parseLean(r.source);if(!sameStatement(ir,next))throw Error('Theorem header or environment changed.');candidate=next;$('proposal').textContent=r.source;$('accept').disabled=false;notice('Unverified proposal · review before applying and checking.');}catch(e){if(snapshotRev===rev&&snapshotNotes===notesRev){$('proposal').textContent=e.message;notice('AI unavailable or rejected.',true);}}finally{$('propose').disabled=$('explain').disabled=false;}}
$('propose').onclick=()=>ai('propose');$('explain').onclick=()=>ai('explain');$('accept').onclick=()=>{if(candidate&&clean()&&confirm('Apply the proposed Lean source? Review before running Lean.'))install(candidate);};
$('useNarrative').onclick=()=>{if(narrative)appendNotes('### AI explanation — unverified\n\n'+narrative);};
function theme(t){document.documentElement.dataset.theme=t;$('theme').textContent=t==='dark'?'Light mode':'Dark mode';try{localStorage.setItem(THEME,t);}catch{}}
$('theme').onclick=()=>theme(document.documentElement.dataset.theme==='dark'?'light':'dark');
try{theme(localStorage.getItem(THEME)||'light');}catch{theme('light');}
initMathDocument();
try{const saved=localStorage.getItem(KEY);if(saved)loadWorkspace(JSON.parse(saved));else{name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source));}}catch(e){name=EXAMPLES[0].name;install(parseLean(EXAMPLES[0].source),{save:false});notice('Saved workspace could not be restored: '+e.message+'. Original storage retained until the next edit.',true);}

if(local){
  fileWorkspace=connectFileWorkspace({
    api,element,
    editor:leanFile=>leanFile?lean:$('mathDocument'),
    activate(path,source,pair){
      if(!fileWorkspace.activePath()&&!projectActive&&!mayReplace())return false;
      openEditableFile(path,source,{mounted:true,pair});
      return true;
    },
    showReading(content){
      $('mathDocument').value=content;
      refreshMathDocument();
      setView('document');
      setMathDocumentMode('preview');
    },
    async markdownCandidate(source,{signal}={}){
      const plan=nativeDraftPlan(source);
      if(!plan)return deterministicExport(source);
      const checked=await api('draft-discourse',{plan},{signal});
      const result=nativeDraftResult(source,plan,checked);
      return result.readyToLoad?result.candidateSource:null;
    },
    captureDocument(){
      if(!mathFormalizationResult||mathFormalizationSourceSnapshot!==$('mathDocument').value)return null;
      const loaded=mathFormalizationResult===mathFormalizationLoadedResult;
      return {result:mathFormalizationResult,loaded,leanSource:loaded?lean.value:null};
    },
    restoreDocument({result,loaded,leanSource}){
      mathFormalizationSourceSnapshot=$('mathDocument').value;
      if(loaded){
        mathFormalizationLoadedResult=result;
        lean.value=leanSource;
        lean.readOnly=false;
        $('codeFilename').textContent=fileWorkspace.activePath().replace(/\.[^.]+$/u,'.lean')+' (candidate)';
        const verification=result.verification;
        const passed=['passed','passed_with_axioms'].includes(verification?.status);
        state('verifyState',passed?'Lean passed · previous check':verification?.status==='not_checked'?'Not checked':verification?.status||'Not checked',passed?'pass':'');
        $('output').textContent=verification?.output||'Run the Lean checker for this revision.';
        dirty();
      }
      renderMathFormalization(result);
    },
    showState(leanFile,unsaved){
      state('saveState',unsaved?'Unsaved file':'Saved to disk',unsaved?'dirty':'pass');
      state(leanFile?'leanDirty':'proseDirty',unsaved?'Edited':'Saved',unsaved?'dirty':'pass');
    },
    download,
    jumpTo(leanFile,line){
      const field=leanFile?lean:$('mathDocument');
      if(!leanFile)setMathDocumentMode('split');
      const lines=field.value.split('\n');
      const index=Math.min(line,lines.length)-1;
      const start=lines.slice(0,index).reduce((sum,text)=>sum+text.length+1,0);
      field.focus();
      field.setSelectionRange(start,start+lines[index].length);
      if(leanFile){field.scrollTop=Math.max(0,(index-2)*23);gutter();}
    },
    language:()=>$('typedLanguage').value,
  });
}else $('fileWorkspace').hidden=true;

$('envState').textContent=local?'Local workspace':'Static demo · checker and AI require local server';
ui.refresh();
if(!local){$('collapseProof').disabled=true;$('expandProof').disabled=true;$('narrativeStyle').disabled=true;showStaticNarrative();$('liveNarrative').disabled=true;$('liveInterpret').disabled=true;for(const id of ['check','propose','explain','extractTerm','informath','inferChain','findRules','checkPatch','completeLean','formalizeMathDocument']){$(id).disabled=true;$(id).title='Start the local Python server to use this feature.';}$('output').textContent='Browser-only demo. To verify in Lean or use AI, clone the repository and run python server.py.';state('verifyState','Local server required');}
// Same-origin data generated by the Pages build. No user source is sent to a server.
if(!local)fetch(new URL('./demo-proof-trees.json',import.meta.url)).then(async response=>{
  if(!response.ok)return;
  const data=await response.json();
  if(data.schema!==1||!Array.isArray(data.entries)||typeof data.toolchain!=='string')return;
  staticToolchain=data.toolchain;
  for(const entry of data.entries)if(EXAMPLES.some(e=>e.source===entry.source)&&entry.tree&&typeof entry.tree.kind==='string')staticProofs.set(entry.source,entry.tree);
  showStaticNarrative();
}).catch(()=>{/* Authored, explicitly uncertified fallback remains available. */});
document.addEventListener('keydown',e=>{if((e.ctrlKey||e.metaKey)&&e.key.toLowerCase()==='s'){e.preventDefault();persist();notice('Workspace saved locally. Export for a portable backup.');}});
