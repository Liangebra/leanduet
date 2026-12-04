import {parseRuleIntentCandidates} from './rule-intent.mjs';
import {planDeclarationApplication,recoverDeclarationApplication} from './declaration-application.mjs';
import {validateJudgment} from './semantic-ir.mjs';

export {parseRuleIntentCandidates};
// Ordered proof arguments only. No arbitrary enumeration of local proofs.
export function planConceptCandidates(intent,inventory,ir,{mode='check'}={}){
 validateJudgment(ir);
 if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
    !Array.isArray(inventory.entries)||JSON.stringify(inventory.entries.map(e=>e.name))!==JSON.stringify(intent.rules))
  throw Error('Declaration inventory does not match the lexical candidates.');
 if(mode==='check'&&ir.judgment.formula&&!ir.judgment.formula.matchesGoal)throw Error('Formula does not match the selected goal.');
 const locals=intent.required.map(name=>{
  if(name==='?')return null;
  const ds=ir.judgment.context.filter(d=>d.display===name);
  if(ds.length!==1||ds[0].internal||ds[0].value!==null)throw Error('Unknown or ambiguous local premise: '+name);
  return ds[0];
 });
 const plans=[],unresolved=[];
 for(const entry of inventory.entries){
  if(entry.status!=='checked-signature'){unresolved.push({rule:entry.name,reason:'declaration unavailable'});continue;}
  const proofs=entry.binders.filter(b=>b.role==='proof');
  if(proofs.length!==locals.length){unresolved.push({rule:entry.name,reason:'ordered proof argument count differs'});continue;}
  try{
   plans.push(planDeclarationApplication(entry,ir,proofs.flatMap((b,i)=>locals[i]?[{index:b.index,slot:locals[i].slot}]:[]),{mode,allowHoles:locals.some(x=>x===null)}));
  }catch(error){unresolved.push({rule:entry.name,reason:error.message});}
 }
 return {plans,unresolved};
}
// Recovered proof syntax, not just matching result propositions.
export function resolveCheckedConcept(plan,inventory,results){
 if(results?.schema!==1||results.format!=='leanduet.declaration-application-results'||
    !Array.isArray(results.results)||results.results.length!==plan.plans.length)throw Error('Invalid native results.');
 const candidates=[],unresolved=[...plan.unresolved];
 for(const [i,row] of results.results.entries()){
  const p=plan.plans[i];
  if(row.index!==i||row.rule!==p.rule)throw Error('Native result identity mismatch.');
  if(row.status!=='locally-checked'){unresolved.push({rule:p.rule,reason:row.status==='blocked'?'unresolved native constraints; no proof exported':'native application not validated',...(row.status==='blocked'?{obligations:row.obligations}: {})});continue;}
  const entry=inventory.entries.find(e=>e.name===p.rule);
  const route=recoverDeclarationApplication(entry,row.ir);
  if(!route||route.path!==p.path||(p.mode!=='infer'&&JSON.stringify(route.goal)!==JSON.stringify(p.goal))||
     !p.arguments.filter(a=>a.kind==='local').every(a=>route.arguments[a.index].localSlot===a.slot))
   throw Error('Native result changed the selected proof route.');
  candidates.push({rule:p.rule,route,term:row.ir.judgment.termDisplay,ir:row.ir});
 }
 return {candidates,unresolved,status:candidates.length>1?'ambiguous':candidates.length===1?'one-validated-candidate':'unresolved'};
}
