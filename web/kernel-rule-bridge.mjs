import {validateJudgment} from './semantic-ir.mjs';
import {reconstructProofIR} from './recursive-proof-ir.mjs';
import {matchInferenceSchema} from './inference-schemas.mjs';
import {concreteRuleCitation} from './shared-rule-citation.mjs';
import {parseRuleIntent} from './rule-intent.mjs';
import {rulePhrase} from './languages.mjs';
import {recoverDeclarationApplication} from './declaration-application.mjs';
import {proofDeclarationName,recoverProofCitation} from './proof-route-realizations.mjs';

// Exact name components, not the pretty-printer's potentially ambiguous name.
// Do not conflate a name component containing '.' with nested namespaces.
function exactName(name,parts){
 if(!parts.length)return Array.isArray(name)&&name.length===0;
 return Array.isArray(name)&&name.length===3&&name[1]==='str'&&
  name[2]===parts.at(-1)&&exactName(name[0],parts.slice(0,-1));
}
const constant=(e,name)=>e?.[0]==='const'&&exactName(e[1],name.split('.'));
function application(e){
 const args=[];let head=e;
 while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
 return {head,args};
}
const shape=(op,left,right)=>({kind:'binary',op,left,right});
// The equality carrier and universe are part of each operand. Thus two
// equal-looking terms at different types cannot match by spelling.
// Preserve all non-decomposed expressions, including binder slots, verbatim.
function formula(expr){
 const {head,args}=application(expr);
 if(constant(head,'And')&&args.length===2)return shape('∧',formula(args[0]),formula(args[1]));
 if(constant(head,'Eq')&&args.length===3){
  const operand=e=>({kind:'native-operand',carrier:args[0],levels:head[2],expression:e});
  return shape('=',operand(args[1]),operand(args[2]));
 }
 return {kind:'native-expression',expression:expr};
}
const ruleArity=new Map([['And.left',[3,1]],['And.right',[3,1]],['And.intro',[4,2]],['Eq.symm',[4,1]],['Eq.trans',[6,2]]]);
function checked(ir){
 validateJudgment(ir);
 const j=ir.judgment,r=j.roundTrip;
 if(j.kind!=='proof'||!r||r.mode!=='same-environment-fresh-context'||
  !['checked','shapePreserved','encodingPreserved','typeDefEq','freshContextChecked'].every(k=>r[k]===true))
  throw Error('Expected a round-tripped native Lean proof judgment.');
 return j;
}
const simple=/^[A-Za-z_][A-Za-z0-9_']{0,63}$/;
function findName(j,name){
 const matches=j.context.filter(d=>d.display===name);
 if(matches.length!==1||matches[0].internal||matches[0].value!==null||!simple.test(name))
  throw Error('Premise identity is unavailable or ambiguous.');
 return matches[0];
}
function candidate(j,rule,required){
 const locals=required.map(name=>findName(j,name));
 const match=matchInferenceSchema(rule,locals.map(d=>formula(d.type)),formula(j.type));
 if(!match)throw Error('Native structural inference does not match the selected goal.');
 return {rule,term:[rule,...required].join(' '),premiseSlots:locals.map(d=>d.slot),
  premises:locals.map(d=>({slot:d.slot,type:d.type})),goal:j.type,
  status:'native-structural-candidate'};
}
// An original application carries all implicit arguments and exact proof
// argument identities. The supported recovery fragment requires local
// hypothesis arguments; nested/opaque proofs remain unprojected.
export function kernelRuleOccurrence(ir){
 const j=checked(ir),{head,args}=application(j.term);
 const rule=[...ruleArity.keys()].find(name=>constant(head,name));
 if(!rule)return null;
 const [arity,proofCount]=ruleArity.get(rule);
 if(args.length!==arity)return null;
 const evidence=args.slice(-proofCount);
 if(evidence.some(e=>e[0]!=='local'))return null;
 const locals=evidence.map(e=>j.context.find(d=>d.slot===e[1]));
 if(locals.some(d=>!d))return null;
 let result;
 try{result=candidate(j,rule,locals.map(d=>d.display));}catch{return null;}
 if(!result.premiseSlots.every((slot,i)=>slot===evidence[i][1]))return null;
 return {...result,origin:{declaration:ir.declaration,path:ir.path},
  originalTerm:j.term,implicitArguments:args.slice(0,-proofCount)};
}
export function parseKernelRuleCitation(text,ir){
 const j=checked(ir),{rule,required}=parseRuleIntent(text,{ordered:true});
 return candidate(j,rule,required);
}
export function renderKernelRuleCitation(ir,language){
 const occurrence=kernelRuleOccurrence(ir);
 if(!occurrence)return null;
 const j=ir.judgment;
 const names=occurrence.premiseSlots.map(slot=>j.context.find(d=>d.slot===slot).display);
 const text=concreteRuleCitation(occurrence.rule,names,language);
 const recovered=parseKernelRuleCitation(text,ir);
 if(recovered.rule!==occurrence.rule||JSON.stringify(recovered.premiseSlots)!==JSON.stringify(occurrence.premiseSlots))
  throw Error('Round trip changed the proof occurrence.');
 return {text,language,occurrence,recovered,roundTrip:'native-structural-candidate'};
}


// A compositional projection of the existing native recursive proof IR.
// All steps belong to one selected local context. No new theorem search,
// normalization, proof sharing inference or source alignment is performed.

// Instantiate one Pi binder in the native encoding. Bound indices under
// inner binders must be shifted; local slots are not de Bruijn indices.
function mapBound(e,fn,depth=0){
 switch(e[0]){
 case 'bound':return fn(e[1],depth);
 case 'app':return ['app',mapBound(e[1],fn,depth),mapBound(e[2],fn,depth)];
 case 'lambda':case 'pi':return [e[0],e[1],e[2],mapBound(e[3],fn,depth),mapBound(e[4],fn,depth+1)];
 case 'let':return ['let',e[1],mapBound(e[2],fn,depth),mapBound(e[3],fn,depth),mapBound(e[4],fn,depth+1),e[5]];
 case 'projection':return ['projection',e[1],e[2],mapBound(e[3],fn,depth)];
 default:return e;
 }
}
function instantiate(body,arg){
 return mapBound(body,(i,d)=>i===d?mapBound(arg,(k,n)=>['bound',k>=n?k+d:k]):['bound',i>d?i-1:i]);
}
// Only syntactically evidenced roles. A proposition parameter P : Prop
// is not a proof of P. Unknown sort information stays unknown.
export function localApplicationRoles(signature,args,premises,context,resultType){
 let type=signature;
 const roles=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(let i=0;i<args.length;i++){
  if(type?.[0]!=='pi')return null;
  const domain=type[3],p=premises[i];
  if(!p||!eq(domain,p.type))return null;
  const local=domain[0]==='local'?context.find(d=>d.slot===domain[1]):null;
  const role=type[2]==='instance'?'instance':
   domain[0]==='sort'?'type-or-proposition':
   local&&eq(local.type,['sort',['zero']])?'proof':'unknown';
  roles.push({index:i,binder:type[1],visibility:type[2],role,domain,argument:args[i]});
  type=instantiate(type[4],args[i]);
 }
 return eq(type,resultType)?{status:'exact-local-signature',roles,resultType:type}:null;
}

export function recoverKernelArgument(ir){
 reconstructProofIR(ir);
 const steps=[],occupied=new Set(),bindings=new Map();
 function reserve(n){for(const d of n.judgment.context)occupied.add(d.display);for(const e of n.edges)reserve(e.node);}
 reserve(ir.root);
 let serial=0;
 function nextLabel(){
  let label;
  do{label='duet_step'+(++serial);}while(occupied.has(label));
  occupied.add(label);return label;
 }
 function visit(node){
  const j=node.judgment;
  if(node.kind==='hypothesis'){
   const d=j.context.find(x=>x.slot===j.term[1]);
   try{
    if(!d||(!bindings.has(d.slot)&&findName(j,d.display).slot!==d.slot)||
       JSON.stringify(d.type)!==JSON.stringify(j.type))return null;
   }catch{return null;}
   return {kind:'local',path:node.path,slot:d.slot,label:bindings.get(d.slot)??d.display,type:j.type};
  }
  if(node.kind==='lambda'||node.kind==='let'){
   const isLet=node.kind==='let',body=node.edges.find(e=>e.role==='body');
   const d=body.node.judgment.context.at(-1);
   if(d.internal||(!isLet&&d.binder!=='explicit'))return null;
   const valueEdge=node.edges.find(e=>e.role==='value');
   const value=isLet&&valueEdge?visit(valueEdge.node):null;
   if(isLet&&!value)return null;
   const binder=nextLabel(),start=steps.length;
   const previous=bindings.get(d.slot);
   bindings.set(d.slot,binder);
   const result=visit(body.node);
   if(previous===undefined)bindings.delete(d.slot);else bindings.set(d.slot,previous);
   if(!result)return null;
   const children=steps.splice(start),label=nextLabel();
   steps.push({kind:node.kind,path:node.path,label,binder,binderSlot:d.slot,
    binderType:d.type,binderDisplay:d.display,type:j.type,originalTerm:j.term,
    value,children,result});
   return {kind:'step',path:node.path,label,type:j.type};
  }
  if(node.kind!=='application')return null;
  const {head,args}=application(j.term);
  const rule=[...ruleArity.keys()].find(n=>constant(head,n));
  if(!rule){
   // Generic native application: only replay fully accounted-for arguments.
   // Explicit @ application retains argument order, including implicit slots.
   // No guessed signature or inferred omission is allowed.
   function components(n){
    if(Array.isArray(n)&&n.length===0)return [];
    if(!Array.isArray(n)||n.length!==3||n[1]!=='str'||!simple.test(n[2]))return null;
    const prefix=components(n[0]);return prefix?[...prefix,n[2]]:null;
   }
   let target;
   if(head[0]==='const'){
    const parts=components(head[1]);
    if(!parts?.length)return null;
    target={kind:'constant',name:parts.join('.'),expression:head};
   }else if(head[0]==='local'){
    const d=j.context.find(x=>x.slot===head[1]);
    if(!d)return null;
    try{if(!bindings.has(d.slot)&&findName(j,d.display).slot!==d.slot)return null;}catch{return null;}
    target={kind:'local',slot:d.slot,name:bindings.get(d.slot)??d.display,expression:head};
   }else return null;
   const premises=[];
   for(let i=0;i<args.length;i++){
    const edge=node.edges.find(e=>e.role==='argument'&&e.index===i);
    let ref;
    if(edge)ref=visit(edge.node);
    else if(args[i][0]==='local'){
     const d=j.context.find(x=>x.slot===args[i][1]);
     if(!d)return null;
     try{if(!bindings.has(d.slot)&&findName(j,d.display).slot!==d.slot)return null;}catch{return null;}
     ref={kind:'local',slot:d.slot,label:bindings.get(d.slot)??d.display,type:d.type};
    }
    if(!ref)return null;
    premises.push({...ref,argumentIndex:i});
   }
   const label=nextLabel();
   const signature=target.kind==='local'?j.context.find(d=>d.slot===target.slot)?.type:null;
   // Missing field denotes a legacy/offline snapshot. Explicit null
   // means Lean declined enrichment; never override that decision.
   const signatureEvidence=Object.hasOwn(node,'applicationInfo')?node.applicationInfo:
    signature?localApplicationRoles(signature,args,premises,j.context,j.type):null;
   if(signatureEvidence?.roles.some(r=>r.role==='proof'&&!premises[r.index].path))return null;
   steps.push({kind:'native-application',path:node.path,label,target,premises,signatureEvidence,type:j.type,
    typeDisplay:j.typeDisplay??null,originalTerm:j.term});
   return {kind:'step',path:node.path,label,type:j.type};
  }
  const [arity,count]=ruleArity.get(rule);
  // Theorem constants can themselves be proofs. The separate head
  // edge was checked by reconstructProofIR and is not a premise.
  if(args.length!==arity||node.edges.filter(e=>e.role==='argument').length!==count)return null;
  const premises=[];
  for(let i=arity-count;i<arity;i++){
   const edge=node.edges.find(e=>e.role==='argument'&&e.index===i);
   if(!edge)return null;
   const ref=visit(edge.node);
   if(!ref)return null;
   premises.push({...ref,argumentIndex:i});
  }
  if(!matchInferenceSchema(rule,premises.map(p=>formula(p.type)),formula(j.type)))return null;
  const label=nextLabel();
  steps.push({path:node.path,label,rule,premises,type:j.type,
   typeDisplay:j.typeDisplay??null,originalTerm:j.term,
   signatureEvidence:node.applicationInfo??null,implicitArguments:args.slice(0,arity-count)});
  return {kind:'step',path:node.path,label,type:j.type};
 }
 const result=visit(ir.root);
 if(!result)return {schema:1,status:'unresolved',reason:'unsupported-proof-region',steps:[]};
 return {schema:1,status:'native-structural-argument',origin:{
  declaration:ir.declaration,selectedPath:ir.selectedPath},steps,result};
}

// The same shared lexical grammar used for single citations is composed
// across the recovered argument. The labels are presentation-local; paths
// and slots, not those labels or proposition equality, identify evidence.
export function renderKernelArgument(ir,language='zh'){
 const argument=recoverKernelArgument(ir);
 if(argument.status==='unresolved')return argument;
 const render=step=>{
  if(step.kind==='lambda'||step.kind==='let')return {path:step.path,label:step.label,kind:step.kind,binder:step.binder,binderSlot:step.binderSlot,children:step.children.map(render),narrative:language==='zh'?(step.kind==='lambda'?'引入 ':'令 ')+step.binder:null};
  if(step.kind==='native-application')return {kind:step.kind,path:step.path,label:step.label,target:step.target,arguments:step.premises.map(p=>p.label),narrative:language==='zh'?'应用 '+step.target.name+' 于 '+step.premises.map(p=>p.label).join('、')+'，得到 '+(step.typeDisplay??step.label):null};
  const names=step.premises.map(p=>p.label);
  // Display-only mathematical sentence, paired with the editable controlled
  // citation. Pretty-printed types never participate in identity checks.
  const wording=rulePhrase(language,step.rule);
  const narrative=language==='zh'&&wording&&step.typeDisplay
   ?'由 '+names.join('、')+'，'+wording+'，得到 '+step.typeDisplay+'（记为 '+step.label+'）。'
   :null;
  return {path:step.path,label:step.label,text:concreteRuleCitation(step.rule,names,language),narrative};
 };
 return {...argument,language,citations:argument.steps.map(render)};
}

// Parse the ordered citations back into the same recovered argument.
// This is a wording-edit/no-route-change contract, not arbitrary proof
// editing. Recompute the native argument from the trusted snapshot, reject
// any changed path, rule, order or premise, and emit a Lean candidate.
// The caller must independently elaborate/check that candidate in Lean.
export function replayKernelArgument(ir,citations){
 const a=recoverKernelArgument(ir);
 if(a.status==='unresolved'||!Array.isArray(citations)||citations.length!==a.steps.length)
  throw Error('Expected complete citations for a supported native argument.');
 const terms=new Map();
 const read=p=>{
  if(p.kind==='local')return p.label;
  if(p.kind==='step'&&terms.has(p.path))return terms.get(p.path);
  throw Error('Missing earlier proof step.');
 };
 function replay(steps,rows){
 if(!Array.isArray(rows)||rows.length!==steps.length)throw Error('Expected complete scoped citations.');
 for(const [i,step] of steps.entries()){
  const row=rows[i];
  if(row?.path!==step.path||row.label!==step.label)throw Error('Citation occurrence changed.');
  if(step.kind==='lambda'||step.kind==='let'){
   if(row.kind!==step.kind||row.binder!==step.binder||row.binderSlot!==step.binderSlot)throw Error('Binder identity changed.');
   replay(step.children,row.children);
   const body=read(step.result);
   terms.set(step.path,step.kind==='lambda'?'(fun '+step.binder+' => '+body+')':'(let '+step.binder+' := '+read(step.value)+'; '+body+')');
   for(const child of step.children)terms.delete(child.path);
   continue;
  }
  if(step.kind==='native-application'){
   if(row.kind!==step.kind||JSON.stringify(row.target)!==JSON.stringify(step.target)||
    JSON.stringify(row.arguments)!==JSON.stringify(step.premises.map(p=>p.label)))throw Error('Native application changed.');
   const target=step.target.kind==='constant'?'_root_.'+step.target.name:step.target.name;
   terms.set(step.path,'(@'+target+' '+step.premises.map(read).join(' ')+')');
   continue;
  }
  if(row.kind!==undefined||typeof row.text!=='string')throw Error('Expected a rule citation.');
  const parsed=parseRuleIntent(row.text,{ordered:true});
  if(parsed.rule!==step.rule||JSON.stringify(parsed.required)!==JSON.stringify(step.premises.map(p=>p.label)))
   throw Error('Citation changed the proof route.');
  terms.set(step.path,'(_root_.'+step.rule+' '+step.premises.map(read).join(' ')+')');
 }
 }
 replay(a.steps,citations);
 return {status:'requires-native-reelaboration',term:read(a.result),argument:a};
}


// Connect the recursive proof projection to Lean's existing declaration
// telescope service. This is evidence enrichment, not another type checker.
// A readable application may be recovered even when textual replay cannot
// represent a hidden nonlocal argument.
function declarationOccurrences(ir){
 reconstructProofIR(ir);
 const result=[];
 function visit(n){
  if(n.kind==='application'){
   const snapshot={schema:1,format:'leanduet.kernel-judgment',declaration:ir.declaration,
    universes:ir.universes,path:ir.selectedPath+n.path.slice('proof'.length),judgment:n.judgment};
   let rule=null;
   try{rule=proofDeclarationName(snapshot);}catch{}
   if(rule)result.push({occurrence:n.path,rule,snapshot,edges:n.edges});
  }
  for(const e of n.edges)visit(e.node);
 }
 visit(ir.root);
 return result;
}
export async function recoverArgumentRolesFromEnvironment(ir,fetchSignatures,{language='zh',maxDeclarations=16}={}){
 if(!Number.isSafeInteger(maxDeclarations)||maxDeclarations<1||maxDeclarations>16)
  throw Error('Invalid declaration budget.');
 const occurrences=declarationOccurrences(ir);
 const names=[...new Set(occurrences.map(o=>o.rule))];
 const requested=names.slice(0,maxDeclarations),entries=new Map();
 if(requested.length){
  const inventory=await fetchSignatures(requested);
  if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
   !Array.isArray(inventory.entries)||inventory.entries.length!==requested.length||
   requested.some((name,i)=>inventory.entries[i]?.name!==name))
   throw Error('Unexpected declaration inventory response.');
  for(const e of inventory.entries)entries.set(e.name,e);
 }
 const applications=occurrences.map(o=>{
  const base={occurrence:o.occurrence,path:o.snapshot.path,rule:o.rule};
  const entry=entries.get(o.rule);
  if(!entry)return {...base,status:'unresolved',reason:'declaration-budget'};
  if(entry.status!=='checked-signature'||!entry.resultIsProp)
   return {...base,status:'unresolved',reason:'signature-unavailable'};
  const route=recoverDeclarationApplication(entry,o.snapshot);
  if(!route)return {...base,status:'unresolved',reason:'application-telescope-mismatch'};
  const args=route.arguments.map(a=>{
   const d=o.snapshot.judgment.context.find(d=>d.slot===a.localSlot);
   const edge=o.edges.find(e=>e.role==='argument'&&e.index===a.index);
   const display=d&&!d.internal&&typeof d.display==='string'&&simple.test(d.display)&&
    o.snapshot.judgment.context.filter(x=>x.display===d.display).length===1?d.display:null;
   return {...a,visibility:entry.binders[a.index].binder,display,
    occurrence:edge?.node.path??null};
  });
  // Preserve proof edges even when a readable local name is unavailable.
  // A missing edge is explicit, never interpreted as absent evidence.
  const proofArguments=args.filter(a=>a.role==='proof');
  let citation=null;
  try{
   citation=recoverProofCitation(o.snapshot,{schema:1,format:'leanduet.declaration-signatures',entries:[entry]},language);
  }catch{}
  const names=proofArguments.map(a=>a.display??(a.occurrence?'子证明 '+a.occurrence:'未展开的证明参数 '+a.index));
  const result=o.snapshot.judgment.typeDisplay;
  const label=rulePhrase(language,o.rule)??o.rule;
  const narrative=language==='zh'&&typeof result==='string'&&result.length?
   (names.length?'根据 '+names.join('、')+'，':'')+'利用 '+label+'，得到 '+result+'。':null;
  return {...base,status:'signature-linked',arguments:args,route,narrative,citation,
   proofEvidenceComplete:proofArguments.every(a=>a.occurrence!==null),
   replayStatus:citation?'requires-native-replay':'retained-native-evidence'};
 });
 return {schema:1,status:'native-signature-evidence',requested,applications,
  truncated:names.length>requested.length};
}

// A deliberately narrow comparison with Informath 0.5's natural deduction
// table. Keep its entire output separate. Only a single linear table with
// the same ordered dependencies can supply Chinese line references.
export function compareInformathArgument(ir,report){
 const unknown={status:'unresolved',verifiedAlignment:false};
 const a=recoverKernelArgument(ir);
 if(a.status==='unresolved'||!a.steps.length||report?.provider!=='Informath'||
    ir.selectedPath.split('/').some(part=>!['root','body'].includes(part))||
    report.declarations?.length!==1||typeof report.narrative!=='string')return unknown;
 const name=report.declarations[0]?.lean;
 if(typeof name!=='string'||!exactName(ir.declaration,name.split('.')))return unknown;
 const tables=[...report.narrative.matchAll(/\\begin\{tabular\}\{[^\n]+\n([\s\S]*?)\\end\{tabular\}/g)];
 if(tables.length!==1)return unknown;
 const rows=tables[0][1].trim().split(/\r?\n/);
 const tags=new Map([['andEl','And.left'],['andEr','And.right'],['andI','And.intro']]);
 const lines=[],refs=new Map();
 let assumption;
 for(const [i,row] of rows.entries()){
  const m=/^(\d+)\.\s*&\s*(.*?)\s*&\s*(?:\\texttt\{(\w+)\}\s+([\d, ]+?))?\s*\\\\\s*$/.exec(row);
  if(!m||Number(m[1])!==i+1)return unknown;
  if(i===0){
   if(m[3]||!m[2].startsWith('Assume that '))return unknown;
   continue;
  }
  const step=a.steps[i-1];
  if(!step?.rule||tags.get(m[3])!==step.rule)return unknown;
  const used=step.premises.map(p=>{
   if(p.kind!=='local')return refs.get(p.path);
   assumption??=p.slot;
   return p.slot===assumption?1:null;
  });
  if(!used.every(Boolean)||JSON.stringify(used)!==JSON.stringify(m[4].split(',').map(Number)))return unknown;
  refs.set(step.path,i+1);
  lines.push({line:i+1,path:step.path,rule:step.rule,premises:used,
   narrative:'由第 '+used.join('、')+' 行，'+rulePhrase('zh',step.rule)+'，得到 '+step.typeDisplay+'。'});
 }
 return lines.length===a.steps.length?{status:'matching-rule-dependencies',verifiedAlignment:false,
  assumptionSlot:assumption,lines}:unknown;
}
