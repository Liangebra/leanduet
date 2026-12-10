import {nativeDocumentSession} from './native-document-session.mjs';
import {sharedObligationSession} from './shared-obligation-session.mjs';
import {resolveDraftObligation,validateOpenObligations} from './contextual-obligations.mjs';
const clone=x=>structuredClone(x);
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==='object'?
 Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const key=x=>JSON.stringify(canon(x));
const anchor=p=>key([p.name,p.mode,p.goal,p.imports,p.request]);
const nativePlan=p=>{const {bindings,statement,...rest}=p;return rest;};
const ledgerEntry=(plan,record,slot)=>{
 const local=record.context.find(d=>d.slot===slot);
 const binding=plan.bindings.find(b=>b.name===local?.display);
 return binding?{proofIndex:record.proofIndex,binding:clone(binding)}:null;
};
export function createNativeEditorSession({readEnvironment,solve}){
 let ticket=0,next=0,nonce=0,documents=new Map(),currentEnvironment=null;
 let session=makeSession();
 function makeSession(){
  return nativeDocumentSession({environment:'uninitialized',solve:async(plan,epoch)=>{
   const result=await solve(plan,epoch);
   const actual=result?.environment;
   const uncached=epoch.includes(':uncached:');
   // A reusable cache entry requires a reusable response for exactly the
   // requested environment. A downgrade is not a successful warm result.
   if(typeof actual?.epoch!=='string'||typeof actual.reusable!=='boolean'||
      (uncached?actual.reusable:(!actual.reusable||actual.epoch!==epoch)))
    throw Error('Native environment changed.');
   return {...result.result,execution:result.execution};
  }});
 }
 function reset(){
  ticket++;next=0;documents=new Map();session=makeSession();currentEnvironment=null;
 }
 async function prepare(document,plan){
  const id=++ticket;
  const env=await readEnvironment(plan.imports??[]);
  if(id!==ticket)throw Error('Stale document revision.');
  if(typeof env?.epoch!=='string')throw Error('Missing native environment revision.');
  const epoch=env.reusable?env.epoch:env.epoch+':uncached:'+(++nonce);
  if(currentEnvironment!==epoch){session.setEnvironment(epoch);currentEnvironment=epoch;}
  const docKey=key([document,plan.name]);
  if(documents.size>=32&&!documents.has(docKey)){documents.clear();session=makeSession();session.setEnvironment(epoch);}
  let state=documents.get(docKey);
  if(!state){state={id:'document:'+(++next),anchor:null,choices:[]};documents.set(docKey,state);}
  session.setScope(state.id,{bindings:plan.bindings});
  if(state.anchor!==anchor(plan)){state.anchor=anchor(plan);state.choices=[];}
  return {id,state,epoch};
 }
 async function query(run,plan,stage){
  const q=run.state.id+':'+stage;
  session.setQuery(q,run.state.id,nativePlan(plan));
  const checked=await session.read(q);
  if(run.id!==ticket)throw Error('Stale document revision.');
  validateOpenObligations(checked.obligations??[]);
  return checked;
 }
 function propagation(checked,id,slot){
  if(!checked.branch?.openApplication)return null;
  try{
   const rows=checked.obligations.filter(o=>o.origin==='application-premise');
   const shared=sharedObligationSession(checked.branch.openApplication,rows);
   shared.setCreationOccurrence('current');
   shared.read('current');
   shared.setAssignment(id,['local',slot]);
   return shared.read('current');
  }catch{
   // Anonymous unresolved universes are outside the shared transport slice.
   // Native replay still checks the explicit selected evidence.
   return null;
  }
 }
 async function check(document,plan){
  const run=await prepare(document,plan);
  let checked=await query(run,plan,0),resolved=plan,preview=null;
  const kept=[],dropped=[];
  for(const choice of run.state.choices){
   const record=checked.obligations?.find(o=>o.origin==='application-premise'&&o.proofIndex===choice.proofIndex);
   const binding=resolved.bindings.find(b=>b.name===choice.binding.name);
   const matches=record?.choices.filter(c=>record.context.find(d=>d.slot===c.slot)?.display===choice.binding.name)??[];
   if(!record||key(binding)!==key(choice.binding)||matches.length!==1){dropped.push(choice);continue;}
   const slot=matches[0].slot;
   const next=resolveDraftObligation(resolved,checked.obligations,record.id,slot);
   preview=propagation(checked,record.id,slot);
   checked=await query(run,next,kept.length+1);resolved=next;kept.push(choice);
  }
  if(run.id!==ticket)throw Error('Stale document revision.');
  run.state.choices=kept;
  return {plan:resolved,checked,propagation:preview,dropped:dropped.length,stats:session.stats()};
 }
 async function choose(document,base,plan,checked,id,slot){
  const run=await prepare(document,base);
  // Reacquire the exact current evidence after an environment change. The
  // old choice is only a request, never authority for the new context.
  const fresh=await query(run,plan,run.state.choices.length);
  const old=checked.obligations.find(o=>o.id===id);
  const oldBinding=old&&ledgerEntry(plan,old,slot);
  const record=fresh.obligations.find(o=>o.origin==='application-premise'&&o.proofIndex===old?.proofIndex);
  const candidates=record?.choices.filter(c=>record.context.find(d=>d.slot===c.slot)?.display===oldBinding?.binding.name)??[];
  if(!oldBinding||!record||candidates.length!==1)throw Error('The chosen evidence is no longer available.');
  const freshSlot=candidates[0].slot;
  const next=resolveDraftObligation(plan,fresh.obligations,record.id,freshSlot);
  const preview=propagation(fresh,record.id,freshSlot);
  const result=await query(run,next,run.state.choices.length+1);
  if(run.id!==ticket)throw Error('Stale document revision.');
  run.state.choices=[...run.state.choices.filter(c=>c.proofIndex!==oldBinding.proofIndex),oldBinding];
  return {plan:next,checked:result,propagation:preview,dropped:0,stats:session.stats()};
 }
 return {check,choose,reset,invalidate:()=>{ticket++;}};
}
