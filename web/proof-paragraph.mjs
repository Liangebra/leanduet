import {proofDependencies,alpha} from './proof-context-transport.mjs';
import {proofDeclarationName} from './proof-route-realizations.mjs';
import {describeClaim} from './expression-realizations.mjs';
import {concreteRuleCitation} from './shared-rule-citation.mjs';
import {parseRuleIntentCandidates} from './rule-intent.mjs';
import {readCitation,renderGFCitation} from './gf-citations.mjs';
import {rulePhrase} from './languages.mjs';

const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const identifier=/^[A-Za-z][A-Za-z0-9_']{0,63}$/;
const require=(ok,msg)=>{if(!ok)throw Error(msg);};
function local(context,slot){
 const d=context.find(x=>x.slot===slot);
 require(d&&!d.internal&&identifier.test(d.display)&&context.filter(x=>x.display===d.display).length===1,
  '局部名称不唯一或无法引用，保留原项。');
 return d.display;
}
function citation(rule,names,lang,grammar){
 if(grammar)try{return renderGFCitation(grammar,lang,{rule,premises:names.map(label=>({label}))});}catch{}
 if(names.length)try{return concreteRuleCitation(rule,names,lang);}catch{}
 return rule+(names.length?(lang==='zh'?'，使用 ':' using ')+names.join(', '):'');
}

// One projection per application occurrence. Paths stay internal and cannot
// be changed by editing a label. Keep every inserted argument in the snapshot.
export function proofParagraph(ir,{lang='zh',grammar=null}={}){
 const dependencies=proofDependencies(ir).map(x=>x.slot);
 const rows=[],context=ir.root.judgment.context;
 const occupied=new Set(context.map(x=>x.display));let serial=0;
 function visit(n){
  const j=n.judgment;
  if(n.kind==='hypothesis')return {label:local(context,j.term[1]),claim:describeClaim(j)};
  require(n.kind==='application'&&n.applicationInfo,'此处含有未展开的作用域或证明，保留原结构。');
  const rule=proofDeclarationName({...ir,format:'leanduet.kernel-judgment',path:n.path,judgment:j});
  const args=[];let head=j.term;
  while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
  const inputs=[],refs=[];
  for(const r of n.applicationInfo.roles){
   if(r.visibility!=='explicit'){
    require(!r.isProof||r.visibility==='instance','隐式证明需要单独核验。');
    continue;
   }
   if(r.isProof){
    const edge=n.edges.find(e=>e.role==='argument'&&e.index===r.index);
    const ref=visit(edge.node);
    inputs.push({index:r.index,proof:refs.length,path:ref.path});refs.push(ref);
   }else{
    const a=args[r.index],value=a[0]==='local'?local(context,a[1]):r.operand;
    require(typeof value==='string'&&value.trim()&&!/[\r\n]/.test(value),'显式参数无法可靠显示。');
    inputs.push({index:r.index,value,editable:a[0]==='local'});
   }
  }
  let label;do{label='step'+(++serial);}while(occupied.has(label));
  const claim=describeClaim(j),names=refs.map(x=>x.label);
  const reasons=refs.map(x=>x.path?'（'+x.number+'）':x.claim);
  const number=rows.length+1;
  const source=refs.some(x=>x.path)?'由'+reasons.join('和')+'，得 ':
   '由于 '+reasons.join('，且 ')+'，故 ';
  const prose=lang==='zh'?(reasons.length?source:'根据 '+(rulePhrase(lang,rule)||rule)+'，可得 ')+claim+'。':
   (names.length?'From '+names.join(', ')+', ':'By '+rule+', ')+j.typeDisplay+'.';
  const text=citation(rule,names,lang,grammar);
  rows.push({label,number,rule,path:n.path,inputs,names,text,claim,prose,head,args});
  return {label,path:n.path,claim,number};
 }
 visit(ir.root);
 require(rows.length,'当前选区只有一个引用。');
 return {rows,dependencies,ir,grammar,lang};
}

// The controlled editor permits local substitutions at named argument
// positions. Changing a step into a different proof requires a new selection.
export function stageParagraph(view,lines,objects=new Map()){
 const {rows,ir,lang,grammar}=view,context=ir.root.judgment.context;
 require(lines.length===rows.length,'步骤数改变，请补齐推理。');
 const built=new Map(),affected=[],unused=new Set(objects.keys());
 for(const [i,row] of rows.entries()){
  const intent=readCitation(grammar,lang,lines[i],parseRuleIntentCandidates);
  require(intent.rules.length===1,'多个可能的推理，请在概念检查中选择。');
  require(intent.rules[0]===row.rule&&intent.required.length===row.names.length,'推理规则或论元数发生变化。');
  const args=row.args.slice(),visible=[];
  for(const input of row.inputs){
   if(input.value!==undefined){
    const key=row.path+'/arg'+input.index;
    if(objects.has(key)){
     const name=objects.get(key),d=context.find(x=>x.display===name);
     require(input.editable&&d&&local(context,d.slot)===name,'请选择可见的局部对象。');
     args[input.index]=['local',d.slot];visible.push(name);unused.delete(key);
    }else visible.push('('+input.value+')');
    continue;
   }
   const name=intent.required[input.proof];
   if(input.path){
    const prior=built.get(input.path);
    require(prior&&prior.label===name,'中间步骤的引用关系发生变化。');
    args[input.index]=prior.expected;visible.push(prior.term);
   }else{
    const d=context.find(x=>x.display===name);
    require(d&&local(context,d.slot)===name,'缺少可见依据 '+name+'。');
    args[input.index]=['local',d.slot];visible.push(name);
   }
  }
  if(!same(args,row.args))affected.push(row.path);
  const expected=args.reduce((f,x)=>['app',f,x],row.head);
  built.set(row.path,{expected,label:row.label,term:'(_root_.'+row.rule+' '+visible.join(' ')+')'});
 }
 require(!unused.size,'对象位置已失效。');
 return {...built.get('proof'),affected};
}

export function verifyParagraph(view,candidate,checked){
 proofDependencies(checked);
 const old=view.ir,j=checked.root.judgment;
 require(['declaration','universes','selectedPath'].every(k=>same(old[k],checked[k]))&&
  same(old.root.judgment.context,j.context)&&same(old.root.judgment.type,j.type)&&same(alpha(candidate.expected),alpha(j.term)),
  'Lean 重新展开后的上下文、命题或证明路径与预期不符。');
 return {exact:same(candidate.expected,j.term),routePreserved:!candidate.affected.length,affected:candidate.affected};
}

// Preserve only author spellings that parse to the same ordered citation.
// Cache no choices or Lean validation results. Identical conclusions alone
// cannot transfer wording. Include the entire subtree and local context.
export function reconcileCitations(previous,view){
 const fresh=view.rows.map(row=>row.text);
 const a=previous?.view,b=view;
 if(!a||a.lang!==b.lang||a.grammar!==b.grammar||
    !['declaration','universes','selectedPath'].every(k=>same(a.ir[k],b.ir[k]))||
    !same(a.ir.root.judgment.context,b.ir.root.judgment.context)||
    !same(a.ir.root.judgment.type,b.ir.root.judgment.type))
  return {lines:fresh,retained:[],detached:[]};
 const retained=[],detached=[];
 for(const [i,prior] of a.rows.entries()){
  const text=previous.lines[i];
  if(text===prior.text)continue;
  const j=b.rows.findIndex(row=>row.path===prior.path),row=b.rows[j];
  if(row&&same(prior.head,row.head)&&same(prior.args,row.args)&&same(prior.names,row.names)){
   try{
    const parsed=readCitation(b.grammar,b.lang,text,parseRuleIntentCandidates);
    if(same(parsed.rules,[row.rule])&&same(parsed.required,row.names)){
     fresh[j]=text;retained.push(row.number);continue;
    }
   }catch{}
  }
  detached.push({path:prior.path,text});
 }
 return {lines:fresh,retained,detached};
}
