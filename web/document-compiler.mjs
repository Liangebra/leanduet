import {mathGloss} from './mathgloss.mjs';
import {analyzeMathDocument,parseDiscoursePassage,parseWitnessDiscourse,parseIntroDiscourse,parseObjectConstructionRequest} from './math-discourse.mjs';
import {compileFormula,sameScopedFormula} from './math-formula.mjs';
import {compileNaturalDraft,createDraftSession} from './natural-draft.mjs';
import {candidateChoice} from './proposition-constraints.mjs';
import {reconstructProofIR} from './recursive-proof-ir.mjs';
import {proofDependencies} from './proof-context-transport.mjs';
import {validateOpenObligations,validateOpenApplication} from './contextual-obligations.mjs';
import {validateJudgment} from './semantic-ir.mjs';
import {recoverNativeExpressionFromEnvironment} from './expression-realizations.mjs';
import {projectDraftReadiness} from './proof-readiness.mjs';

// Partial concrete syntax of the existing scope-aware proof graph.
// No model, network access, or arbitrary goal search.
const math='(?:\\\\\\([^\\n]*?\\\\\\)|\\$[^$\\n]+\\$)';
const mark=word=>'(?:\\*\\*'+word+'\\*\\*|'+word+')\\s*[:：]?\\s*';
const rx=pattern=>new RegExp(pattern,'u');
const utf8=text=>new TextEncoder().encode(text).length;
const unquote=text=>text.startsWith('$')?text.slice(1,-1):text.slice(2,-2);
const equal=(a,b)=>sameScopedFormula(a,b,{syntax:'lean'});
const same=(a,b)=>equal(a.lean,b.lean);
const qualified='[A-Za-z][A-Za-z0-9_]*(?:\\.[A-Za-z][A-Za-z0-9_]*)*';
const scopedTheoremHeading='(?:\\*\\*定理\\*\\*|定理)[ \\t]*(?:[:：][ \\t]*)?';

function unique(items,message){
 if(items.length!==1)throw Error(message);
 return items[0];
}
function checkedFormula(text,variables){
 const result=compileFormula(text);
 function check(node){
  if(node.kind==='id'&&variables.includes(node.value))return;
  if(node.kind==='binary'&&['→','∨','∧'].includes(node.op)){check(node.left);check(node.right);return;}
  throw Error('当前确定性文档语法仅支持显式声明的命题及 →、∨、∧。');
 }
 check(result.ast);return result;
}
function splitPremises(text){
 const token=rx('^'+math),parts=[];let tail=text.trim();
 while(tail){
  const match=token.exec(tail);
  if(!match)throw Error('假设列表含未识别的数学内容。');
  parts.push(match[0]);tail=tail.slice(match[0].length).trim();
  if(!tail)break;
  const separator=/^(?:、|，|,|以及|和|及)\s*/u.exec(tail);
  if(!separator)throw Error('假设列表分隔符不明确。');
  tail=tail.slice(separator[0].length);
  if(!tail)throw Error('假设列表未结束。');
 }
 if(!parts.length||parts.length>12)throw Error('当前支持 1–12 个显式假设。');
 return parts;
}
// Document syntax for an explicit telescope. The proof lines belong to the
// same scoped draft language used by the interactive proof editor.
// Explicit gloss syntax nominates a declaration. The normal document
// elaborator checks the resulting type in the current environment.
function documentFormula(text){
 if(/^\$for (?:every natural number|all natural numbers) /u.test(text)&&text.endsWith('$'))
  return compileFormula(meanFormula(text.slice(1,-1)),{syntax:'lean'});
 const resolved=text.replace(/《([^《》]+)》/gu,(_,key)=>{
  const entries=mathGloss.entries.filter(e=>[e.zh,e.qid,e.en].includes(key));
  if(entries.length!==1)throw Error('概念缺失或有歧义，请指定声明。');
  return '_root_.'+entries[0].declaration;
 });
 return compileFormula(resolved,{syntax:'lean'});
}

// Mean syntax is isolated in the exporter. Parse only leading Nat binders,
// then delegate the formula and the entire declaration to existing paths.
export function meanFormula(text){
 const names=[];
 for(;;){
  const match=/^for (?:every natural number|all natural numbers) ([A-Za-z][A-Za-z0-9_]*)\s*:\s*/u.exec(text);
  if(!match)break;
  if(names.includes(match[1])||names.length>=16)throw Error('Unsupported Mean binder.');
  names.push(match[1]);text=text.slice(match[0].length);
 }
 return documentFormula(names.map(n=>'∀ ('+n+' : Nat), ').join('')+text).lean;
}

export function meanDocument(records){
 const sections=records.map(r=>{
  if(r.status!=='expression-defeq'||!new RegExp('^'+qualified+'$','u').test(r.name)||
     !['definition','statement'].includes(r.kind))throw Error('Unsupported Mean record.');
  const value=meanFormula(r.text);
  if(r.kind==='statement')return '**定理** '+r.name+'\n证明目标：$'+value+'$。\n\n**证明**\n';
  return '**定义** '+r.name+'\n定义类型：$'+documentFormula(r.type).lean+'$。\n定义值：$'+value+'$。\n';
 });
 return sections.map((source,i)=>records[i].kind==='statement'?
  {source,goal:scopedDocument(source).goal.lean,obligation:records[i].name}:
  {source,document:nativeDocumentPlan(source)});
}

function scopedDocument(source,globalDefinition=false){
 const dependency='依赖[ \\t]+'+qualified+'[。][ \\t]*\\r?\\n';
 const universes='宇宙[ \\t]+([A-Za-z][A-Za-z0-9_]*(?:[ \\t]+[A-Za-z][A-Za-z0-9_]*)*)[。][ \\t]*\\r?\\n';
 const header=rx('^\\s*(?:#[ \\t]+[^\\r\\n]+\\r?\\n\\s*)?((?:'+dependency+'\\s*)*)(?:'+universes+'\\s*)?'+
  (globalDefinition?'(?:\\*\\*定义\\*\\*|定义)[ \\t]*(?:[:：][ \\t]*)?':scopedTheoremHeading)+'('+qualified+')?[ \\t]*\\r?\\n').exec(source);
 if(!header)return null;
 const imports=[...new Set([...header[1].matchAll(new RegExp('依赖[ \\t]+('+qualified+')[。]','gu'))].map(match=>match[1]))];
 const levels=header[2]?.split(/\s+/u)||[];
 if(new Set(levels).size!==levels.length)throw Error('宇宙层级名称须互异。');
 const lines=source.slice(header[0].length).split(/\r?\n/u);
 const binding=rx('^(给定|假设|实例)\\s+([a-zA-Z][a-zA-Z0-9_]{0,31})\\s*[:：]\\s*('+math+')[。]$');
 const definition=rx('^定义\\s+([a-zA-Z][a-zA-Z0-9_]{0,31})\\s*[:：]\\s*('+math+')\\s*(?::=|为)\\s*('+math+')[。]$');
 const conclusion=rx('^证明目标[：:]\\s*('+math+')[。]$');
 const context=new Map(),telescope=[],bindings=[];
 while(lines.length){
  const text=lines[0].trim(),defined=definition.exec(text),match=binding.exec(text);
  if(defined){
   const [,name,type,value]=defined;
   if(context.has(name))throw Error('定理陈述中的局部名称重复：'+name);
   const leanType=documentFormula(type).lean,leanValue=documentFormula(value).lean;
   context.set(name,leanType);bindings.push({name,type:leanType,kind:'define',value:leanValue});
   lines.shift();continue;
  }
  if(!match)break;
  const [,kind,name,type]=match;
  if(context.has(name))throw Error('定理陈述中的局部名称重复：'+name);
  const leanType=documentFormula(type).lean;
  context.set(name,leanType);
  bindings.push({name,type:leanType,kind:({给定:'given',假设:'assume',实例:'instance'})[kind]});
  const binder=name+' : '+leanType;
  telescope.push(kind==='实例'?'['+binder+']':'('+binder+')');
  lines.shift();
 }
 if(globalDefinition){
  const type=rx('^定义类型[：:]\\s*('+math+')[。]$').exec(lines.shift()?.trim()||'');
  const value=rx('^定义值[：:]\\s*('+math+')[。]$').exec(lines.shift()?.trim()||'');
  if(!header[3]||!type||!value||lines.some(l=>l.trim()))throw Error('全局定义需要名称、显式类型和值。');
  return {name:header[3],bindings,imports,levels,telescope:telescope.join(' '),
   type:documentFormula(type[1]).lean,value:documentFormula(value[1]).lean};
 }
 const target=conclusion.exec(lines.shift()?.trim()||'');
 while(lines[0]?.trim()==='')lines.shift();
 if(!target||!rx('^'+mark('证明')+'$').test(lines.shift()?.trim()||''))throw Error('请给出证明目标，并在独立的证明标题下填写推理。');
 return {name:header[3],context,bindings,imports,levels,goal:documentFormula(target[1]),proof:lines.join('\n').trimEnd(),
  prefix:(imports.length?imports.map(module=>'import '+module).join('\n')+'\n\n':'')+(levels.length?'universe '+levels.join(' ')+'\n\n':''),
  telescope:telescope.join(' ')};
}
function compileSingleDocument(source,choices){
 const nodes=analyzeMathDocument(source).nodes.map(node=>({...node,id:'source:'+node.sourceRange.start+':'+node.sourceRange.end}));
 const base={schema:1,title:'数学语义转译',origin:'deterministic',sourceNodes:nodes,steps:[],declarations:[],
  unresolved:[],candidateSource:'',allSourceSpansAccounted:true,completeSourceCoverage:false,
  readyToLoad:false,screening:{status:'no_candidate'},verification:{status:'not_checked',axioms:[],axiomsByDeclaration:{}},
  fidelityStatus:'unreviewed'};
 let draftEvidence={};
 try{
  if(typeof source!=='string'||source.length>12000)throw Error('文档超出当前确定性语法的长度范围。');
  const scoped=scopedDocument(source);
  let found,context,goal,draftText,telescope,prefix='';
  if(scoped){
   if(scoped.bindings.some(b=>b.kind==='define'))throw Error('局部定义需要 Lean 原生上下文检查；不会转换成假设。');
   ({context,goal,telescope,prefix,proof:draftText}=scoped);
  }else{
   const header=rx('^\\s*'+mark('定理')+'设\\s*('+math+')\\s*为命题[，,]\\s*已知\\s*(.+?)[。]\\s*则\\s*('+math+')\\s*成立[。]\\s*'+mark('证明'));
   found=header.exec(source);
   if(!found)throw Error('尚未识别完整的定理陈述；保留原文，不生成猜测的命题。');
   const variables=unquote(found[1]).split(/\s*[,，、]\s*/u).map(x=>x.trim());
   if(!variables.length||variables.length>12||new Set(variables).size!==variables.length||
    variables.some(x=>!/^[A-Z][A-Za-z0-9_]{0,31}$/.test(x)||['True','False','Prop','Type'].includes(x)))throw Error('命题对象名称须明确、互异。');
   const assumptions=splitPremises(found[2]).map((text,i)=>({...checkedFormula(text,variables),name:'duet_h'+(i+1)}));
   goal=checkedFormula(found[3],variables);
   const proof=source.slice(found[0].length).trim();
   context=new Map([...variables.map(n=>[n,'Prop']),...assumptions.map(h=>[h.name,h.lean])]);
   const asFormula=text=>checkedFormula(text,variables);
   const findFact=f=>unique(assumptions.filter(h=>same(h,f)),'引用假设不存在或存在多个同类型对象；需要消解歧义。');
   const cases=rx('^由析取命题分两种(?:情形|情况)[。]\\s*若\\s*('+math+')\\s*成立[，,]\\s*由\\s*('+math+')\\s*(?:同样)?得\\s*('+math+')[。]\\s*若\\s*('+math+')\\s*成立[，,]\\s*由\\s*('+math+')\\s*(?:同样)?得\\s*('+math+')[。]\\s*故无论哪种(?:情形|情况)[，,]\\s*('+math+')\\s*均成立[。]$').exec(proof);
   const direct=rx('^由\\s*('+math+')\\s*(?:与|和|及|、)\\s*('+math+')\\s*(?:可)?得\\s*('+math+')[。]$').exec(proof);
   if(cases){
    const [p,f,r,q,g,t,end]=cases.slice(1).map(asFormula);
    if(!same(r,goal)||!same(t,goal)||!same(end,goal))throw Error('两支结论必须与原定理目标一致。');
    const disj=unique(assumptions.filter(h=>h.ast.kind==='binary'&&h.ast.op==='∨'&&
       equal('('+p.lean+') ∨ ('+q.lean+')',h.lean)),'析取对象缺失或不唯一。');
    const fn=findFact(f),gn=findFact(g);
    if(!equal(fn.lean,'('+p.lean+') → ('+goal.lean+')')||!equal(gn.lean,'('+q.lean+') → ('+goal.lean+')'))throw Error('分支引用的蕴含类型与局部假设或目标不符。');
    draftText=['分情况讨论 '+disj.name+'，建立 duet_result : $'+goal.lean+'$',
     '  左支 duet_left','    $'+goal.lean+'$ | '+fn.name+' duet_left',
     '  右支 duet_right','    $'+goal.lean+'$ | '+gn.name+' duet_right',
     '$'+goal.lean+'$ | duet_result'].join('\n');
   }else if(direct){
    const [a,b,c]=direct.slice(1).map(asFormula);
    if(!same(c,goal))throw Error('推理结论与原定理目标不一致。');
    const x=findFact(a),y=findFact(b);
    draftText='由 '+x.name+' 与 '+y.name+' 得到 $'+goal.lean+'$';
   }else throw Error('正文超出当前确定性语法；不跳过未识别的数学步骤。');
   telescope='('+variables.join(' ')+' : Prop) '+assumptions.map(h=>'('+h.name+' : '+h.lean+')').join(' ');
  }
  const options={goal:goal.lean,choices};
  const names=[...context.keys()];
  const compiled=scoped
   ?createDraftSession().evaluate(draftText,names,context,options)
   :compileNaturalDraft(draftText,names,context,options);
  draftEvidence={...projectDraftReadiness(compiled),semanticGraph:compiled.graph};
  if(scoped){
   const alternatives=compiled.rows.filter(row=>row.candidates?.length>1||
    (row.resolutionStatus==='needs-choice'&&row.candidates?.length)).map(row=>({
    line:row.line,wording:row.raw,selected:choices.get(row.line),
    candidates:row.candidates.map(candidate=>({id:candidateChoice(candidate),term:candidate.term,type:candidate.type}))
   }));
   draftEvidence={...draftEvidence,choices:new Map(choices),alternatives};
  }
  if(!compiled.complete||!compiled.term||compiled.openBindings?.length||
    compiled.rows.some(row=>['open','open-obligation','depends-on-open'].includes(row.proofStatus))||
    /\b(?:sorry|admit)\b/u.test(compiled.term)||compiled.term.includes('exact?'))throw Error(compiled.rows.find(row=>row.status==='unresolved')?.reason||'存在未关闭或未确定的推理义务。');
  const name=scoped?.name||'duet_document_theorem';
  const statement=prefix+'theorem '+name+(telescope?' '+telescope:'')+' : '+goal.lean+' := ';
  const candidate=statement+compiled.term+'\n';
  // The accepted grammar consumes the whole document. Use its own exact
  // statement/proof boundary, not the independent heuristic discourse index
  // (Markdown may group both parts into one paragraph).
  const marker=scoped?source.search(/^\s*(?:\*\*证明\*\*|证明)[:：]?[ \t]*$/mu):found[0].lastIndexOf('证明');
  const boundary=!scoped&&source.slice(marker-2,marker)==='**'?marker-2:marker;
  const span=(start,end,label)=>{
    while(start<end&&/\s/u.test(source[start]))start++;
    while(end>start&&/\s/u.test(source[end-1]))end--;
    if(start>=end)throw Error('原文陈述与证明边界未能可靠分离。');
    return {id:'source:'+start+':'+end,kind:'prose',label,text:source.slice(start,end),sourceRange:{start,end}};
  };
  const statementNodes=[span(0,boundary,'定理陈述')];
  const proofNodes=[span(boundary,source.length,'证明')];
  const linked=(id,role,group,excerpt,start)=>({id,role,sourceNodeIds:group.map(n=>n.id),leanExcerpt:excerpt,
   leanRange:{startByte:start,endByte:start+utf8(excerpt)},mathematicalExplanation:role==='statement'?'由显式对象、假设和目标构成定理类型。':'由已有作用域证明图及其确定性渲染生成；此映射仅到证明块。'});
  return {...base,...draftEvidence,sourceNodes:[...statementNodes,...proofNodes],candidateSource:candidate,steps:[linked('statement','statement',statementNodes,statement,0),
   linked('proof','proof',proofNodes,compiled.term,utf8(statement))],
   declarations:[{name,sourceNodeIds:[...statementNodes,...proofNodes].map(n=>n.id)}],
   semanticGraph:compiled.graph,readyToLoad:true,completeSourceCoverage:true,
   screening:{status:'not_checked',reason:'确定性语义图候选；未执行 Lean，也未声称原文与代码的数学忠实度已验证。'}};
 }catch(error){return {...base,...draftEvidence,unresolved:nodes.filter(n=>n.kind!=='heading').map(n=>({sourceNodeId:n.id,reason:error.message})),screening:{status:'no_candidate',reason:error.message}};}
}

function documentSections(source){
 // Each named heading opens a scoped proof. The shared Lean prelude stays
 // attached to the first section.
 const headings=new RegExp('^[ \\t]*'+scopedTheoremHeading+'('+qualified+')[ \\t]*\\r?$', 'gmu');
 const matches=[...source.matchAll(headings)];
 return matches.map((match,index)=>{
  const start=index===0?0:match.index;
  const end=matches[index+1]?.index??source.length;
  const text=source.slice(start,end);
  const marker=/^[ \t]*(?:\*\*证明\*\*|证明)[ \t]*[:：]?[ \t]*(?:\r?\n|$)/mu.exec(text);
  const bodyStart=start+(marker?marker.index+marker[0].length:0);
  const proofLineOffset=source.slice(0,bodyStart).split('\n').length-1;
  const endLine=source.slice(0,end).split('\n').length;
  return {name:match[1],start,end,text,proofLineOffset,endLine};
 });
}

export function compileMathDocument(source,choices=new Map()){
 if(typeof source!=='string'||source.length>12000)return compileSingleDocument(source,choices);
 const sections=documentSections(source);
 if(sections.length<2)return compileSingleDocument(source,choices);
 const drafts=sections.map(section=>{
  const localChoices=new Map([...choices].filter(([line])=>line>section.proofLineOffset&&line<=section.endLine)
   .map(([line,id])=>[line-section.proofLineOffset,id]));
  return {...section,result:compileSingleDocument(section.text,localChoices)};
 });
 const base=drafts[0].result;
 const sourceNodes=[],unresolved=[],alternatives=[],declarations=[],steps=[],semanticGraphs=[];
 let candidateSource='',candidateBytes=0;
 const seen=new Set();
 for(const {name,start,end,text,proofLineOffset,result} of drafts){
  const sectionId='section:'+start;
  const ids=new Map(result.sourceNodes.map(node=>[node.id,sectionId+'/'+node.id]));
  sourceNodes.push(...result.sourceNodes.map(node=>({...node,id:ids.get(node.id),
   sourceRange:{start:node.sourceRange.start+start,end:node.sourceRange.end+start}})));
  unresolved.push(...result.unresolved.map(item=>({...item,sourceNodeId:ids.get(item.sourceNodeId)})));
  alternatives.push(...(result.alternatives||[]).map(row=>({...row,line:row.line+proofLineOffset})));
  const duplicate=seen.has(name);
  if(duplicate||(!result.readyToLoad&&!result.unresolved.length)){
   sourceNodes.push({id:sectionId,kind:'prose',label:name,text,sourceRange:{start,end}});
   unresolved.push({sourceNodeId:sectionId,reason:duplicate?'重复的 Lean 定理名称：'+name:result.screening.reason});
  }
  seen.add(name);
  if(result.semanticGraph)semanticGraphs.push({declaration:name,graph:result.semanticGraph,readiness:result.readiness,targetContract:result.targetContract});
  if(!result.readyToLoad)continue;
  declarations.push(...result.declarations.map(item=>({...item,sourceNodeIds:item.sourceNodeIds.map(id=>ids.get(id))})));
  for(const step of result.steps){
   const {startByte,endByte}=step.leanRange;
   steps.push({...step,id:sectionId+'/'+step.id,sourceNodeIds:step.sourceNodeIds.map(id=>ids.get(id)),
    leanRange:{startByte:startByte+candidateBytes,endByte:endByte+candidateBytes}});
  }
  candidateSource+=result.candidateSource+'\n';
  candidateBytes+=utf8(result.candidateSource)+1;
 }
 const readyToLoad=unresolved.length===0;
 return {
  ...base,choices:new Map(choices),sourceNodes,unresolved,alternatives,semanticGraph:null,semanticGraphs,readiness:null,targetContract:null,
  absoluteProofLines:true,candidateSource:readyToLoad?candidateSource:'',readyToLoad,completeSourceCoverage:readyToLoad,
  declarations:readyToLoad?declarations:[],steps:readyToLoad?steps:[],
  screening:readyToLoad?{status:'not_checked',reason:'各定理均有确定性证明候选，等待 Lean 检查。'}:
   {status:'no_candidate',reason:unresolved[0].reason},
 };
}

// Native draft admission is syntactic only. Once admitted, a failed native
// check must not silently fall back to the browser proof-rule engine.
export function nativeDraftPlan(source){
 if(typeof source!=='string'||source.length>12000||documentSections(source).length>1)return null;
 try{
  const d=scopedDocument(source);
  if(!d||d.levels.length||d.bindings.length>32)return null;
  const proof=d.proof.trim();
  let mode,request;
  if(proof.startsWith('应用 ')){
   const fields=proof.slice(3).split('|').map(s=>s.trim());
   if(fields.length!==3||!fields[0])throw Error('Expected 应用 declaration | objects | proofs');
   const {rule,objects,proofs}=parseObjectConstructionRequest([fields[0],d.goal.lean,fields[1],fields[2]].join(' | '));
   mode='application';request={rule,objects,proofs};
  }else if(/^由\s*[A-Za-z_][A-Za-z0-9_']*\s*[,，]\s*取/u.test(proof)){
   mode='witness';request=parseWitnessDiscourse(proof);
  }else if(/^(任取|假设)\s*\$/u.test(proof)){
   mode='intro';request=parseIntroDiscourse(proof);
  }else{
   mode='passage';
   // Proof formulas use the same syntax as the native telescope and goal.
   const passage=parseDiscoursePassage(proof,{syntax:'lean'});
   request={steps:passage.steps.map(s=>({...(s.rule?{rule:s.rule,objects:s.objects}:{}),
    conclusion:s.conclusion.lean,premises:s.premises.map(p=>p.kind==='previous-conclusion'?{kind:p.kind}:{kind:'formula',text:p.lean})}))};
  }
  const name=d.name||'duet_document_theorem';
  const defines=d.bindings.some(b=>b.kind==='define');
  // A local definition is a let in both the dependent statement and the
  // proof term, never an optional argument or a new theorem assumption.
  let statement=d.prefix+'theorem '+name+(d.telescope?' '+d.telescope:'')+' : '+d.goal.lean+' := ';
  if(defines){
   if(d.bindings.some(b=>b.kind==='instance'))return null;
   const quant=d.bindings.reduceRight((tail,b)=>b.kind==='define'?
    'let '+b.name+' : '+b.type+' := '+b.value+'; '+tail:
    '∀ ('+b.name+' : '+b.type+'), '+tail,d.goal.lean);
   const body=d.bindings.map(b=>b.kind==='define'?'let '+b.name+' : '+b.type+' := '+b.value+'; ':
    'fun ('+b.name+' : '+b.type+') => ').join('');
   statement=d.prefix+'theorem '+name+' : '+quant+' := '+body;
  }
  return {name,bindings:d.bindings,imports:d.imports,goal:d.goal.lean,mode,request,statement};
 }catch{return null;}
}

export function nativeDraftResult(source,plan,checked,selected=null){
 if(checked?.schema!==1||checked.format!=='leanduet.draft-discourse'||!Array.isArray(checked.candidates))throw Error('Invalid native draft result.');
 const obligations=validateOpenObligations(checked.obligations??[]);
 const openApplication=validateOpenApplication(checked.branch?.openApplication,obligations);
 if(checked.candidates.length&&obligations.length)throw Error('Checked proof cannot have open obligations.');
 const valid=checked.candidates.filter(j=>j.kind==='proof'&&j.roundTrip?.freshContextChecked===true&&typeof j.termDisplay==='string'&&Array.isArray(j.context));
 if(valid.length!==checked.candidates.length)throw Error('Unchecked native candidate.');
 // The backend emits a common occurrence IR alongside the checked judgment.
 // Validate structural correspondence, not mathematical types in JavaScript.
 const projections=checked.projections??valid.map(()=>({status:'unavailable',ir:null}));
 if(!Array.isArray(projections)||projections.length!==valid.length)throw Error('Invalid native proof projections.');
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const occurrenceViews=projections.map((projection,index)=>{
  if(projection?.status==='unavailable'&&projection.ir===null)return {status:'unavailable',ir:null};
  if(projection?.status!=='projected'||projection.ir?.selectedPath!=='draft')throw Error('Invalid draft proof projection.');
  const ir=projection.ir,root=ir.root?.judgment;
  const reconstructed=reconstructProofIR(ir);
  if(!equal(root.context,valid[index].context)||!equal(reconstructed.term,valid[index].term))
   throw Error('Native draft and occurrence graph disagree.');
  return {status:'projected',ir,steps:reconstructed.steps,nodes:reconstructed.nodes,opaque:reconstructed.opaque,
   dependencies:proofDependencies(ir).map(d=>({slot:d.slot,display:d.display}))};
 });
 const boundary=source.search(/^[ \t]*(?:\*\*证明\*\*|证明)[:：]?[ \t]*$/mu);
 if(boundary<0)throw Error('Missing proof heading.');
 const span=(start,end,label)=>({id:'source:'+start+':'+end,kind:'prose',label,text:source.slice(start,end),sourceRange:{start,end}});
 const nodes=[span(0,boundary,'定理陈述'),span(boundary,source.length,'证明')];
 const truncated=checked.branch?.steps?.some(s=>s.truncated)===true;
 const candidate=selected===null?(valid.length===1&&!truncated?valid[0]:null):valid[selected];
 if(selected!==null&&!candidate)throw Error('Invalid native proof choice.');
 const term=candidate?'\n  '+candidate.termDisplay.trim().replaceAll('\n','\n  ')+'\n':'';
 const reason=candidate?'原生上下文中已检查证明项；导出的 Lean 文本仍需独立编译与公理审计。':
   valid.length?'存在多个候选或搜索达到预算，请显式选择证明。':'原生求解未获得完整证明；保留原文及未解决论述。';
 const link=(id,role,node,excerpt,start)=>({id,role,sourceNodeIds:[node.id],leanExcerpt:excerpt,
   leanRange:{startByte:start,endByte:start+utf8(excerpt)},mathematicalExplanation:reason});
 return {schema:1,title:'Native mathematical draft',origin:'deterministic',nativeDraft:true,
  nativeEvidence:checked,nativePlan:plan,nativeSelected:selected,nativeObligations:obligations,nativeOpenApplication:openApplication,
  nativeOccurrences:candidate?occurrenceViews[valid.indexOf(candidate)]:null,
  nativeAlternatives:valid.map((j,index)=>({index,term:j.termDisplay,type:j.typeDisplay})),
  sourceNodes:nodes,steps:candidate?[link('statement','statement',nodes[0],plan.statement,0),link('proof','proof',nodes[1],term,utf8(plan.statement))]:[],
  declarations:candidate?[{name:plan.name,sourceNodeIds:nodes.map(n=>n.id)}]:[],
  unresolved:candidate?[]:[{sourceNodeId:nodes[1].id,reason}],
  candidateSource:candidate?plan.statement+term:'',readyToLoad:!!candidate,completeSourceCoverage:!!candidate,
  allSourceSpansAccounted:true,screening:{status:candidate?'not_checked':'no_candidate',reason},
  verification:{status:'not_checked',axioms:[],axiomsByDeclaration:{}},fidelityStatus:'unreviewed'};
}

/** Ordered named declarations sharing one native environment. A syntactic
 * miss stays outside this migration slice; native failure never falls back. */
function nativeDefinitionPlan(source){
 try{
  const d=scopedDocument(source,true);
  if(!d||d.levels.length||d.bindings.length>32)return null;
  const hasLets=d.bindings.some(b=>b.kind==='define');
  if(hasLets&&d.bindings.some(b=>b.kind==='instance'))return null;
  let type=d.type,body=d.value,binders=d.telescope?' '+d.telescope:'';
  if(hasLets){
   binders='';
   type=d.bindings.reduceRight((tail,b)=>b.kind==='define'?
    'let '+b.name+' : '+b.type+' := '+b.value+'; '+tail:
    '∀ ('+b.name+' : '+b.type+'), '+tail,type);
   body=d.bindings.map(b=>b.kind==='define'?'let '+b.name+' : '+b.type+' := '+b.value+'; ':
    'fun ('+b.name+' : '+b.type+') => ').join('')+body;
  }
  return {kind:'definition',name:d.name,bindings:d.bindings,imports:d.imports,type:d.type,value:d.value,
   statement:(d.imports.length?d.imports.map(m=>'import '+m).join('\n')+'\n\n':'')+
    'noncomputable def '+d.name+binders+' : '+type+' := '+body+'\n'};
 }catch{return null;}
}

// Only whole-line definition headings are global declarations; the existing
// inline local definition syntax remains a telescope binding.
function nativeSections(source){
 const heading=new RegExp('^[ \\t]*(?:'+scopedTheoremHeading+'|(?:\\*\\*定义\\*\\*|定义)[ \\t]*(?:[:：][ \\t]*)?)('+qualified+')[ \\t]*\\r?$','gmu');
 const matches=[...source.matchAll(heading)];
 return matches.map((m,i)=>{
  const start=i===0?0:m.index,end=matches[i+1]?.index??source.length;
  return {name:m[1],start,end,text:source.slice(start,end),kind:/定义/u.test(m[0])?'definition':'theorem'};
 });
}

export function nativeDocumentPlan(source){
 if(typeof source!=='string'||source.length>12000)return null;
 const sections=nativeSections(source);
 if(!sections.length||(sections.length===1&&sections[0].kind!=='definition'))return null;
 const plans=sections.map(s=>s.kind==='definition'?nativeDefinitionPlan(s.text):nativeDraftPlan(s.text));
 if(plans.some(p=>!p)){
  if(sections.some(s=>s.kind==='definition'))throw Error('含全局定义的文档超出当前原生声明语法；保留原文，不退回独立证明转换。');
  return null;
 }
 if(sections.length>8||new Set(plans.map(p=>p.name)).size!==plans.length)
  throw Error('Expected one to eight distinct native declaration names.');
 return {sections,plans};
}

export function nativeDocumentResult(source,document,checked){
 const {sections,plans}=document;
 if(checked?.schema!==1||checked.format!=='leanduet.native-document'||
    !Array.isArray(checked.sections)||checked.sections.length!==sections.length)
  throw Error('Invalid native document response.');
 const nodes=[],unresolved=[],steps=[],declarations=[],environment=[];
 let candidateSource='',blocked=false,obligations=[],openApplication=null;
 const prefix=[];
 for(let i=0;i<sections.length;i++){
  const s=sections[i],row=checked.sections[i],plan=plans[i],id='declaration:'+s.name;
  if(row.name!==s.name||plan.name!==s.name)throw Error('Native declaration identity mismatch.');
  nodes.push({id,kind:'prose',label:s.name,text:source.slice(s.start,s.end),sourceRange:{start:s.start,end:s.end}});
  if(blocked){
   if(row.status!=='not-elaborated'||row.result!==null)throw Error('Native result crossed an open declaration.');
   unresolved.push({sourceNodeId:id,reason:'前序声明尚未完成，本声明未进行原生检查。'});
   environment.push({name:s.name,status:row.status,dependencies:[],visiblePrefix:[...prefix]});
   continue;
  }
  let result;
  if(plan.kind==='definition'){
   const j=row.result?.judgment;
   if(row.status!=='kernel-admitted'||row.result?.format!=='leanduet.draft-definition'||
      row.result.schema!==1||row.result.complete!==true||j?.roundTrip?.freshContextChecked!==true)
    throw Error('Invalid native definition result.');
   validateJudgment({schema:1,format:'leanduet.kernel-judgment',declaration:[],universes:[],
    path:'definition',judgment:j});
   result={readyToLoad:true,candidateSource:plan.statement};
  }else result=nativeDraftResult(s.text,plan,row.result);
  if(row.status==='blocked'){
   if(row.result.publication!==null)throw Error('Blocked declaration was published.');
   blocked=true;obligations=result.nativeObligations;openApplication=result.nativeOpenApplication;
   unresolved.push({sourceNodeId:id,reason:result.screening.reason});
   environment.push({name:s.name,status:row.status,dependencies:[],visiblePrefix:[...prefix]});
   continue;
  }
  const publication=row.result.publication;
  if(row.status!=='kernel-admitted'||publication?.status!=='kernel-admitted'||!result.readyToLoad||
   JSON.stringify(publication.visiblePrefix)!==JSON.stringify(prefix)||
   !Array.isArray(publication.dependencies)||new Set(publication.dependencies).size!==publication.dependencies.length||
   publication.dependencies.some(n=>!prefix.includes(n)))
   throw Error('Invalid native declaration admission or dependency.');
  const startByte=utf8(candidateSource);
  candidateSource+=result.candidateSource+'\n';
  steps.push({id,role:'declaration',sourceNodeIds:[id],
   leanExcerpt:result.candidateSource,leanRange:{startByte,endByte:startByte+utf8(result.candidateSource)},
   mathematicalExplanation:'Native kernel admitted; document dependencies: '+(publication.dependencies.join(', ')||'—')});
  declarations.push({name:s.name,sourceNodeIds:[id]});
  environment.push({name:s.name,kind:plan.kind||'theorem',status:row.status,dependencies:publication.dependencies,visiblePrefix:[...prefix],
   ...(plan.kind==='definition'?{judgment:row.result.judgment}:{})});
  prefix.push(s.name);
 }
 if(checked.complete!==!blocked)throw Error('Native document completion mismatch.');
 return {schema:1,title:'Native mathematical document',origin:'deterministic',nativeDraft:true,nativeDocument:true,
  nativeDocumentSections:environment,nativeObligations:obligations,nativeOpenApplication:openApplication,
  sourceNodes:nodes,steps:blocked?[]:steps,declarations:blocked?[]:declarations,unresolved,
  candidateSource:blocked?'':candidateSource,readyToLoad:!blocked,completeSourceCoverage:!blocked,
  allSourceSpansAccounted:true,screening:{status:blocked?'no_candidate':'not_checked',
   reason:blocked?unresolved[0].reason:'所有声明已在同一个原生环境中通过内核接纳；导出文本仍需独立编译。'},
  verification:{status:'not_checked',axioms:[],axiomsByDeclaration:{}},fidelityStatus:'unreviewed'};
}

/** Project checked definition parameters and the native pretty-printed
 * expressions into the existing mathematical document grammar. The formula
 * parser is a presentation boundary, not a mathematical equivalence test. */
export function projectNativeDefinitions(reading,realizations=null){
 if(reading?.schema!==1||reading.format!=='leanduet.definition-reading'||
   !Array.isArray(reading.entries)||!reading.entries.length||reading.entries.length>8||
   !Array.isArray(reading.imports)||reading.imports.some(m=>!new RegExp('^'+qualified+'$','u').test(m)))
  throw Error('Invalid native definition reading.');
 const formula=text=>{
  if(typeof text!=='string'||/[$\r\n]/u.test(text))throw Error('Definition expression requires an unsupported realization.');
  const parsed=compileFormula(text,{syntax:'lean'});
  return '$'+parsed.lean+'$';
 };
 const sections=reading.entries.map(entry=>{
  const j=entry.judgment;
  validateJudgment({schema:1,format:'leanduet.kernel-judgment',declaration:[],universes:[],path:'definition',judgment:j});
  if(!j.roundTrip?.freshContextChecked||!new RegExp('^'+qualified+'$','u').test(entry.name)||
    !Array.isArray(entry.bindings)||entry.bindings.length!==j.context.length)
   throw Error('Unsupported native definition context.');
  const realized=realizations?.get(entry.name);
  if(realizations&&!realized)throw Error('Missing compositional definition realization.');
  const lines=['**定义** '+entry.name];
  for(const [i,b] of entry.bindings.entries()){
   const d=j.context[i];
   if(b.kind!=='given'||d.display!==b.name||d.binder!=='explicit'||d.internal||d.value!==null||
     !/^[A-Za-z][A-Za-z0-9_]{0,31}$/u.test(b.name))throw Error('Unsupported definition parameter.');
   lines.push('给定 '+b.name+'：'+formula(realized?realized.bindings[i].lean:b.type)+'。');
  }
  lines.push('定义类型：'+formula(realized?realized.type.lean:j.typeDisplay)+'。',
   '定义值：'+formula(realized?realized.value.lean:j.termDisplay)+'。');
  return lines.join('\n');
 });
 const source=(reading.imports.length?reading.imports.map(m=>'依赖 '+m+'。').join('\n')+'\n':'')+sections.join('\n\n')+'\n';
 const document=nativeDocumentPlan(source);
 if(!document||document.plans.length!==reading.entries.length)throw Error('Recovered definition has no supported document representation.');
 return {source,document,...(realizations?{realizationMode:'compositional-native'}:{})};
}

/** All fields are projections of a single checked judgment. Share one
 * bounded signature inventory across the selected definitions, instead of
 * inspecting each expression in a different mathematical environment.
 * Never silently fall back to printed text on a structural projection miss. */
export async function projectNativeDefinitionsFromEnvironment(reading,fetchSignatures){
 if(reading?.schema!==1||reading.format!=='leanduet.definition-reading'||
    !Array.isArray(reading.entries)||!reading.entries.length||reading.entries.length>8)
  throw Error('Invalid native definition reading.');
 const cache=new Map(),realizations=new Map();
 const fetch=async names=>{
  const needed=names.filter(name=>!cache.has(name));
  if(cache.size+needed.length>16)throw Error('Definition signature budget exhausted.');
  if(needed.length){
   const result=await fetchSignatures(needed);
   if(result?.schema!==1||result.format!=='leanduet.declaration-signatures'||
      !Array.isArray(result.entries)||result.entries.length!==needed.length||
      needed.some((name,i)=>result.entries[i]?.name!==name))
    throw Error('Unexpected definition signature response.');
   for(const entry of result.entries)cache.set(entry.name,entry);
  }
  return {schema:1,format:'leanduet.declaration-signatures',entries:names.map(name=>cache.get(name))};
 };
 for(const entry of reading.entries){
  const ir={schema:1,format:'leanduet.kernel-judgment',declaration:[],universes:[],
   path:'definition',judgment:entry.judgment};
  validateJudgment(ir);
  const recover=selection=>recoverNativeExpressionFromEnvironment(ir,selection,fetch);
  const bindings=[];
  for(const d of ir.judgment.context)bindings.push(await recover({kind:'binding-type',slot:d.slot}));
  const type=await recover({kind:'type'}),value=await recover({kind:'term'});
  realizations.set(entry.name,{bindings,type,value});
 }
 return projectNativeDefinitions(reading,realizations);
}

/** Compare the closed native syntax, not pretty text or mere definitional
 * equality. The new result must come from a fresh document environment. */
export function checkNativeDefinitionRoundTrip(reading,projection,checked){
 const result=nativeDocumentResult(projection.source,projection.document,checked);
 if(!result.readyToLoad)throw Error('Recovered definitions did not elaborate independently.');
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [i,original] of reading.entries.entries()){
  const row=checked.sections[i];
  if(row.name!==original.name||!Array.isArray(original.closedType)||!Array.isArray(original.closedValue)||
    !eq(original.closedType,row.result.closedType)||!eq(original.closedValue,row.result.closedValue))
   throw Error('Native closed definition structure changed: '+original.name);
 }
 return {source:projection.source,result,status:'exact-closed-structure'};
}
