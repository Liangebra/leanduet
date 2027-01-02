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

// Bounded structural reuse: named premises are a pool, not a positional
// telescope. Lean checks every candidate; this layer never infers a proof
// from display strings or declares an untested mapping impossible.
export function planDeclarationReuse(intent,inventory,ir,{budget=8,allowHoles=true}={}){
 validateJudgment(ir);
 if(!Number.isSafeInteger(budget)||budget<1||budget>8||typeof allowHoles!=='boolean')
  throw Error('Invalid declaration reuse budget.');
 if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
    !Array.isArray(inventory.entries)||JSON.stringify(inventory.entries.map(e=>e.name))!==JSON.stringify(intent.rules))
  throw Error('Declaration inventory does not match the reuse candidates.');
 if(ir.judgment.formula&&!ir.judgment.formula.matchesGoal)throw Error('Formula does not match the selected goal.');
 if(!Array.isArray(intent.required)||intent.required.length>8||intent.required.includes('?')||
    new Set(intent.required).size!==intent.required.length)throw Error('Select up to eight distinct premise names; missing arguments are derived automatically.');
 const slots=intent.required.map(name=>{
  const found=ir.judgment.context.filter(d=>d.display===name);
  if(found.length!==1||found[0].internal||found[0].value!==null)
   throw Error('Unknown or ambiguous local premise: '+name);
  return found[0].slot;
 });
 const plans=[],unresolved=[],streams=[];
 // Enumerate lazily by the exact number of missing arguments, preferring
 // closed assignments. Repeated use of the same evidence is legitimate.
 function* assignments(arity,holes){
  const chosen=[];
  function* walk(i,remaining){
   if(i===arity){if(!remaining)yield chosen.slice();return;}
   if(arity-i>remaining)for(const slot of slots){
    chosen.push(slot);yield* walk(i+1,remaining);chosen.pop();
   }
   if(remaining){chosen.push(null);yield* walk(i+1,remaining-1);chosen.pop();}
  }
  yield* walk(0,holes);
 }
 for(const entry of inventory.entries){
  if(entry.status!=='checked-signature'||!entry.resultIsProp){unresolved.push({rule:entry.name,reason:'declaration unavailable or not proposition-valued'});continue;}
  const proofs=entry.binders.filter(b=>b.role==='proof');
  if(proofs.length>8){unresolved.push({rule:entry.name,reason:'proof telescope exceeds reuse budget'});continue;}
  // Validate the inventory even if no assignment will be generated.
  try{planDeclarationApplication(entry,ir,[],{allowHoles:true});}
  catch(error){unresolved.push({rule:entry.name,reason:error.message});continue;}
  streams.push({entry,proofs});
 }
 // Round-robin across declarations at each missing-count level. A budget
 // cutoff is explicit and cannot imply uniqueness or impossibility.
 let truncated=false;
 outer:for(let holes=0;holes<=(allowHoles?8:0);holes++){
  const iterators=streams.filter(s=>s.proofs.length>=holes).map(s=>({...s,iterator:assignments(s.proofs.length,holes)}));
  while(iterators.length){
   for(let i=0;i<iterators.length;){
    const s=iterators[i],next=s.iterator.next();
    if(next.done){iterators.splice(i,1);continue;}
    if(plans.length===budget){truncated=true;break outer;}
    const bindings=s.proofs.flatMap((b,j)=>next.value[j]===null?[]:[{index:b.index,slot:next.value[j]}]);
    plans.push(planDeclarationApplication(s.entry,ir,bindings,{mode:'check',allowHoles:holes>0}));
    i++;
   }
  }
 }
 return {plans,unresolved,truncated,budget,mode:'bounded-reuse'};
}

export function resolveDeclarationReuse(plan,inventory,results){
 const resolved=resolveCheckedConcept(plan,inventory,results);
 // Add the specific tried assignment to every native outcome (same rule may
 // appear multiple times), keeping independent proof routes distinguishable.
 const attempts=results.results.map((row,i)=>({rule:row.rule,status:row.status,
  arguments:plan.plans[i].arguments.map(a=>({index:a.index,kind:a.kind,...(a.kind==='local'?{slot:a.slot}: {})})),
  obligations:row.obligations||[]}));
 return {...resolved,attempts,truncated:plan.truncated,
  status:plan.truncated?'budget-limited':resolved.status,
  exhaustiveWithinPool:!plan.truncated};
}

// Imported names nominate declarations. A signature links the exact
// constant in the selected environment, never the truth of a lexical gloss.
export async function lookupConceptResources(resource,query,fetchSignatures){
 if(typeof query!=='string'||!query.trim()||!Array.isArray(resource?.entries)||
    !/^[0-9a-f]{40}$/.test(resource.revision))throw Error('Invalid concept query or resource.');
 const key=query.trim();
 const matches=resource.entries.filter(e=>[e.qid,e.declaration,e.zh,e.en,e.symbol].includes(key));
 const names=[...new Set(matches.map(e=>e.declaration))];
 if(names.length>16)throw Error('Refine the concept query.');
 if(!names.length)return [];
 const inventory=await fetchSignatures(names);
 if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
    !Array.isArray(inventory.entries)||inventory.entries.length!==names.length||
    names.some((n,i)=>n!==inventory.entries[i]?.name))throw Error('Concept inventory mismatch.');
 return matches.map(entry=>{
  const signature=inventory.entries[names.indexOf(entry.declaration)];
  const found=signature.status==='checked-signature';
  if(found){
   const ir=validateJudgment(signature.signature),j=ir.judgment;
   const name=entry.declaration.split('.').reduce((n,x)=>[n,'str',x],[]);
   if(!j.roundTrip||ir.path!=='signature'||j.context.length||j.term[0]!=='const'||
      [j.term[1],ir.declaration].some(n=>JSON.stringify(n)!==JSON.stringify(name)))
    throw Error('Native concept identity mismatch.');
  }
  return {entry,source:resource.source,revision:resource.revision,license:resource.license,
   status:found?'signature-linked-candidate':'unresolved',signature:found?signature:null};
 });
}
