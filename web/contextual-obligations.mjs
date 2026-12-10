import {validateJudgment,validateOpenExpression} from './semantic-ir.mjs';
import {planContextSubstitution} from './proof-context-transport.mjs';

// JSON object field order is not mathematical identity; array order is.
const eq=(a,b)=>{
 if(a===b)return true;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>eq(x,b[i]));
 if(a&&b&&typeof a==='object'&&typeof b==='object'){
  const keys=Object.keys(a);
  return keys.length===Object.keys(b).length&&keys.every(k=>Object.hasOwn(b,k)&&eq(a[k],b[k]));
 }
 return false;
};
const fail=message=>{throw Error('Invalid contextual obligation: '+message);};
const natural=n=>Number.isSafeInteger(n)&&n>=0;

// An expected type is not a proof term. Reuse the exact same scope/shape
// validator as checked judgments, without the roundTrip certification.
function validateScope(context,expression){
 const placeholder=['sort',['zero']];
 validateJudgment({schema:1,format:'leanduet.kernel-judgment',path:'obligation',
  declaration:[],universes:[],judgment:{context,kind:'expression',
   term:expression??placeholder,type:placeholder,formula:null}});
}

/** Native contextual obligations, local to a single solver result.
 * No JavaScript type inference, proof search or cross-revision identity.
 * 'requires' is an obligation dependency graph, not checked proof edges. */
export function validateOpenObligations(records){
 if(!Array.isArray(records)||records.length>128)fail('record count');
 const map=new Map();
 for(const o of records){
  if(o?.schema!==1||o.format!=='leanduet.contextual-obligation'||o.status!=='open'||
   typeof o.id!=='string'||!o.id||o.id.length>160||map.has(o.id)||
   !['application-premise','discourse-premise','discourse-conclusion','draft-goal'].includes(o.origin)||
   !natural(o.index)||!(o.proofIndex===null||natural(o.proofIndex))||
   typeof o.display!=='string'||!['determined','unresolved'].includes(o.typeStatus)||
   (o.typeStatus==='determined')!==(o.type!==null)||
   !Array.isArray(o.context)||!Array.isArray(o.choices)||!Array.isArray(o.requires)||
   o.requires.some(d=>typeof d!=='string')||new Set(o.requires).size!==o.requires.length)fail('record shape');
  validateScope(o.context,o.type);
  const identity=o.context.map(d=>({from:d.slot,term:['local',d.slot]}));
  if(!eq(o.substitution,identity))fail('nonidentity or stale occurrence substitution');
  const slots=new Map(o.context.map(d=>[d.slot,d])),seen=new Set();
  for(const choice of o.choices){
   const d=slots.get(choice?.slot);
   if(!d||seen.has(choice.slot)||choice.kind!=='local'||d.internal||d.value!==null||
    !eq(choice.name,d.name)||!eq(choice.type,d.type))fail('stale local evidence');
   seen.add(choice.slot);
  }
  if(o.type===null&&o.choices.length)fail('undetermined expected type has checked choices');
  map.set(o.id,o);
 }
 for(const o of records){
  validateOpenExpression(o.context,o.partialType,map.keys());
  if(o.typeStatus==='unresolved'&&!containsOpenSyntax(o.partialType))fail('unresolved type contains no open syntax');
  if(o.typeStatus==='determined'&&!eq(o.partialType,o.type))fail('determined type differs from partial type');
  const refs=holeRefs(o.partialType);
  for(const id of refs){
   if(!eq(map.get(id)?.context,o.context))fail('hole occurrence context mismatch');
   if(!o.requires.includes(id))fail('unrecorded type dependency');
  }
  if(o.origin==='application-premise'&&o.requires.some(id=>!refs.has(id)))fail('missing dependent hole occurrence');
 }
 const done=new Set(),active=new Set();
 function visit(id){
  if(done.has(id))return;
  const o=map.get(id);if(!o||active.has(id))fail('unknown or cyclic dependency');
  active.add(id);for(const d of o.requires)visit(d);active.delete(id);done.add(id);
 }
 for(const id of map.keys())visit(id);
 return records;
}

// A user may choose a *visible, native-matched* local proof. The complete
// application is re-elaborated in a fresh native session; this does not
// certify the result or mutate the mathematical source.
export function resolveDraftObligation(plan,records,id,slot){
 const o=validateOpenObligations(records).find(x=>x.id===id);
 if(plan?.mode!=='application'||o?.origin!=='application-premise'||!natural(o.proofIndex)||
   !o.choices.some(c=>c.slot===slot))fail('choice not available for this application');
 const d=o.context.find(d=>d.slot===slot);
 if(typeof d?.display!=='string'||!d.display||o.context.filter(x=>x.display===d.display).length!==1)fail('local proof name unavailable or ambiguous');
 const proofs=[...plan.request.proofs];
 while(proofs.length<=o.proofIndex)proofs.push('?');
 if(proofs[o.proofIndex]!=='?')fail('obligation is no longer open');
 proofs[o.proofIndex]=d.display;
 return {...plan,request:{...plan.request,proofs}};
}

function containsOpenSyntax(e){
 if(!Array.isArray(e))return false;
 if(e[0]==='hole'||e[0]==='unresolved')return true;
 return e.some(containsOpenSyntax);
}
function holeRefs(e,out=new Set()){
 if(Array.isArray(e)){
  if(e[0]==='hole')out.add(e[1]);
  else for(const child of e)holeRefs(child,out);
 }
 return out;
}
export function validateOpenApplication(application,records){
 if(application==null)return null;
 const map=new Map(validateOpenObligations(records).map(o=>[o.id,o]));
 if(application.schema!==1||application.format!=='leanduet.open-application'||application.status!=='open'||
  !Array.isArray(application.holes)||new Set(application.holes).size!==application.holes.length||
  !Array.isArray(application.context)||application.holes.some(id=>map.get(id)?.origin!=='application-premise'||
   !eq(map.get(id).context,application.context)))fail('partial application context');
 validateScope(application.context,null);
 const applicationRecords=records.filter(o=>o.origin==='application-premise');
 if(applicationRecords.some(o=>!application.holes.includes(o.id)))fail('missing application obligation');
 const termHoles=holeRefs(application.term);
 if(application.holes.some(id=>!termHoles.has(id)))fail('declared hole has no term occurrence');
 if(!containsOpenSyntax(application.term)&&!containsOpenSyntax(application.type))fail('open application has no open syntax');
 for(const expr of [application.term,application.type]){
  validateOpenExpression(application.context,expr,application.holes);
  for(const ref of holeRefs(expr))if(!application.holes.includes(ref))fail('unknown partial application hole');
 }
 return application;
}

// A single-context open application may be reindexed along an explicit
// context morphism. Its holes retain their creation telescope and identity;
// occurrences carry the morphism instead of creating fresh unrelated holes.
// Anonymous unresolved expressions/universes have no stable identity and
// cannot yet be transported. No checked proof or executable Lean is emitted.
function planOpenContext(application,records,targetContext,targetPath,assignments){
 validateOpenApplication(application,records);
 if(!application||records.some(o=>o.origin!=='application-premise'||
   !eq(o.context,application.context)))fail('only a single application creation context is supported');
 const anonymous=e=>Array.isArray(e)&&(e[0]==='unresolved'||e.some(anonymous));
 if([application.term,application.type,...records.map(o=>o.partialType)].some(anonymous))
  fail('anonymous unresolved expressions cannot be transported');
 const morphism=planContextSubstitution(application.context,targetContext,assignments);
 const transport=e=>validateOpenExpression(targetContext,morphism.apply(e),application.holes);
 const occurrences=records.map(o=>({
  id:o.id,creationContext:o.context,creationType:o.partialType,
  substitution:morphism.assignments,expectedType:transport(o.partialType),requires:[...o.requires]
 }));
 return {schema:1,format:'leanduet.open-context-substitution',status:'requires-native-check',
  sourceContext:application.context,targetContext:targetContext,targetPath,
  assignments:morphism.assignments,rule:application.rule,
  sourceTerm:application.term,sourceType:application.type,
  term:transport(application.term),type:transport(application.type),occurrences};
}


export function planOpenApplicationSubstitution(application,records,target,assignments){
 const t=validateJudgment(target).judgment;
 if(!t.roundTrip)fail('target requires native round-trip evidence');
 return planOpenContext(application,records,t.context,target.path,assignments);
}
// The application already carries a native creation telescope. An identity
// occurrence needs no invented checked proof judgment or round-trip flag.
export function planOpenCreationOccurrence(application,records){
 validateOpenApplication(application,records);
 return planOpenContext(application,records,application.context,'creation',
  application.context.map(d=>({from:d.slot,term:['local',d.slot]})));
}
