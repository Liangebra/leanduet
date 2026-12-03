import {analyzeMathDocument} from './math-discourse.mjs';
import {compileFormula,sameScopedFormula} from './math-formula.mjs';
import {compileNaturalDraft,createDraftSession} from './natural-draft.mjs';
import {candidateChoice} from './proposition-constraints.mjs';

// Partial concrete syntax of the existing scope-aware proof graph.
// No model, network access, or arbitrary goal search.
const math='(?:\\\\\\([^\\n]*?\\\\\\)|\\$[^$\\n]+\\$)';
const mark=word=>'(?:\\*\\*'+word+'\\*\\*|'+word+')\\s*[:：]?\\s*';
const rx=pattern=>new RegExp(pattern,'u');
const utf8=text=>new TextEncoder().encode(text).length;
const unquote=text=>text.startsWith('$')?text.slice(1,-1):text.slice(2,-2);
const equal=(a,b)=>sameScopedFormula(a,b,{syntax:'lean'});
const same=(a,b)=>equal(a.lean,b.lean);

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
function scopedDocument(source){
 const qualified='[A-Za-z][A-Za-z0-9_]*(?:\\.[A-Za-z][A-Za-z0-9_]*)*';
 const dependency='依赖[ \\t]+'+qualified+'[。][ \\t]*\\r?\\n';
 const universes='宇宙[ \\t]+([A-Za-z][A-Za-z0-9_]*(?:[ \\t]+[A-Za-z][A-Za-z0-9_]*)*)[。][ \\t]*\\r?\\n';
 const header=rx('^\\s*(?:#[ \\t]+[^\\r\\n]+\\r?\\n\\s*)?((?:'+dependency+'\\s*)*)(?:'+universes+'\\s*)?'+
  '(?:\\*\\*定理\\*\\*|定理)[ \\t]*(?:[:：][ \\t]*)?('+qualified+')?[ \\t]*\\r?\\n').exec(source);
 if(!header)return null;
 const imports=[...new Set([...header[1].matchAll(new RegExp('依赖[ \\t]+('+qualified+')[。]','gu'))].map(match=>match[1]))];
 const levels=header[2]?.split(/\s+/u)||[];
 if(new Set(levels).size!==levels.length)throw Error('宇宙层级名称须互异。');
 const lines=source.slice(header[0].length).split(/\r?\n/u);
 const binding=rx('^(给定|假设|实例)\\s+([a-zA-Z][a-zA-Z0-9_]{0,31})\\s*[:：]\\s*('+math+')[。]$');
 const conclusion=rx('^证明目标[：:]\\s*('+math+')[。]$');
 const context=new Map(),telescope=[];
 while(lines.length){
  const match=binding.exec(lines[0].trim());
  if(!match)break;
  const [,kind,name,type]=match;
  if(context.has(name))throw Error('定理陈述中的局部名称重复：'+name);
  const leanType=compileFormula(type,{syntax:'lean'}).lean;
  context.set(name,leanType);
  const binder=name+' : '+leanType;
  telescope.push(kind==='实例'?'['+binder+']':'('+binder+')');
  lines.shift();
 }
 const target=conclusion.exec(lines.shift()?.trim()||'');
 while(lines[0]?.trim()==='')lines.shift();
 if(!target||!rx('^'+mark('证明')+'$').test(lines.shift()?.trim()||''))throw Error('请给出证明目标，并在独立的证明标题下填写推理。');
 return {name:header[3],context,goal:compileFormula(target[1],{syntax:'lean'}),proof:lines.join('\n').trimEnd(),
  prefix:(imports.length?imports.map(module=>'import '+module).join('\n')+'\n\n':'')+(levels.length?'universe '+levels.join(' ')+'\n\n':''),
  telescope:telescope.join(' ')};
}
export function compileMathDocument(source,choices=new Map()){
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
  if(scoped){
   const alternatives=compiled.rows.filter(row=>row.candidates?.length>1||
    (row.resolutionStatus==='needs-choice'&&row.candidates?.length)).map(row=>({
    line:row.line,wording:row.raw,selected:choices.get(row.line),
    candidates:row.candidates.map(candidate=>({id:candidateChoice(candidate),term:candidate.term,type:candidate.type}))
   }));
   draftEvidence={choices:new Map(choices),alternatives,semanticGraph:compiled.graph};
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
