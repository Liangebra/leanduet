import {validateJudgment} from './semantic-ir.mjs';

const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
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
 if(typeof d?.display!=='string'||!d.display)fail('local proof name unavailable');
 const proofs=[...plan.request.proofs];
 while(proofs.length<=o.proofIndex)proofs.push('?');
 if(proofs[o.proofIndex]!=='?')fail('obligation is no longer open');
 proofs[o.proofIndex]=d.display;
 return {...plan,request:{...plan.request,proofs}};
}
