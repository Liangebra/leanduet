import {validateJudgment} from './semantic-ir.mjs';
import {reconstructProofIR} from './recursive-proof-ir.mjs';
import {transportProof,planProofSubstitution} from './proof-context-transport.mjs';
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const exactName=(name,parts)=>parts.length===0?Array.isArray(name)&&name.length===0:
 Array.isArray(name)&&name.length===3&&name[1]==='str'&&name[2]===parts.at(-1)&&exactName(name[0],parts.slice(0,-1));
const namePattern=/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
function checked(ir){
 validateJudgment(ir);
 if(!ir.judgment.roundTrip)throw Error('Native round-trip evidence required.');
 return ir.judgment;
}
function signature(entry){
 if(entry?.status!=='checked-signature'||!entry.resultIsProp||typeof entry.name!=='string'||!namePattern.test(entry.name))
  throw Error('Expected an exact proposition-valued declaration signature.');
 const j=checked(entry.signature);
 if(entry.signature.path!=='signature'||j.context.length||j.term[0]!=='const'||
    !exactName(j.term[1],entry.name.split('.'))||!equal(j.term[1],entry.signature.declaration))
  throw Error('Signature identity mismatch.');
 let type=j.type,index=0;
 if(!Array.isArray(entry.binders))throw Error('Missing declaration telescope.');
 for(const b of entry.binders){
  if(type[0]!=='pi'||b.index!==index++||b.binder!==type[2]||
    !['proof','type','object','instance'].includes(b.role)||
    (b.role==='instance')!==(type[2]==='instance'))
   throw Error('Malformed declaration telescope.');
  type=type[4];
 }
 if(type[0]==='pi')throw Error('Incomplete declaration telescope.');
 return entry.binders;
}
function context(ir){
 const j=checked(ir);
 if(j.kind!=='proof')throw Error('Expected a selected native proof goal.');
 return j;
}
// Plan only: Lean must check every dependent constraint.
export function planDeclarationApplication(entry,ir,bindings,{mode='check',allowHoles=false}={}){
 if(!['check','infer'].includes(mode)||typeof allowHoles!=='boolean')throw Error('Invalid declaration application mode.');
 const binders=signature(entry),j=context(ir);
 if(!Array.isArray(bindings))throw Error('Expected binder assignments.');
 const selected=new Map();
 for(const b of bindings){
  if(!Number.isSafeInteger(b?.index)||b.index<0||b.index>=binders.length||selected.has(b.index)||
     (b.proof===undefined&&(!Number.isSafeInteger(b.slot)||b.slot<0)))
   throw Error('Unknown or duplicate binder assignment.');
  if(b.proof!==undefined){
   if(b.slot!==undefined||binders[b.index].role!=='proof')throw Error('Subproof requires a proof binder.');
   let term,substitution;
   if(b.substitution!==undefined){
    if(b.renaming!==undefined)throw Error('Choose either renaming or substitution.');
    substitution=planProofSubstitution(b.proof,ir,b.substitution);
    term=substitution.term;
   }else if(b.renaming!==undefined)term=transportProof(b.proof,ir,b.renaming).term;
   else{
    term=reconstructProofIR(b.proof).term;
    if(!equal(b.proof.declaration,ir.declaration)||!equal(b.proof.universes,ir.universes)||
       !equal(b.proof.root.judgment.context,j.context))throw Error('Subproof context mismatch.');
   }
   selected.set(b.index,{subproof:term,substitution});
   continue;
  }
  const d=j.context.find(x=>x.slot===b.slot);
  if(!d||d.internal||d.value!==null)throw Error('Local slot unavailable.');
  selected.set(b.index,d);
 }
 const args=binders.map(b=>{
  const d=selected.get(b.index);
  if(d?.subproof)return {index:b.index,kind:'proof',term:d.subproof,context:j.context,...(d.substitution?{substitution:d.substitution}:{})};
  if(d)return {index:b.index,kind:'local',slot:d.slot,name:d.name,type:d.type};
  if(b.role==='proof'){
   if(allowHoles)return {index:b.index,kind:'hole'};
   throw Error('An explicit proof argument is missing.');
  }
  return {index:b.index,kind:b.role==='instance'?'instance':'infer'};
 });
 return {schema:1,format:'leanduet.declaration-application-plan',rule:entry.name,path:ir.path,
  goal:j.type,arguments:args,mode,allowHoles,status:'requires-native-check'};
}
// Preserve original arguments, including implicit nonlocal ones.
export function recoverDeclarationApplication(entry,ir){
 const binders=signature(entry),j=context(ir);
 let head=j.term;const args=[];
 while(head[0]==='app'){args.unshift(head[2]);head=head[1];}
 if(head[0]!=='const'||!exactName(head[1],entry.name.split('.'))||
    head[2].length!==entry.signature.universes.length||args.length!==binders.length)return null;
 return {rule:entry.name,path:ir.path,originalTerm:j.term,universes:head[2],
  arguments:args.map((expression,index)=>({index,role:binders[index].role,expression,
   localSlot:expression[0]==='local'?expression[1]:null})),goal:j.type};
}
