import {recoverDeclarationApplication} from './declaration-application.mjs';
import {parseRuleIntentCandidates,planConceptCandidates,resolveCheckedConcept} from './typed-concept.mjs';
import {languagePack,ruleRealizations} from './languages.mjs';
import {validateJudgment} from './semantic-ir.mjs';

const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const simple=/^[A-Za-z_][A-Za-z0-9_']{0,63}$/;
const qualified=/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
function name(n){
 if(!Array.isArray(n))throw Error('Invalid native name.');
 if(!n.length)return '';
 if(n.length!==3||n[1]!=='str'||typeof n[2]!=='string'||!simple.test(n[2]))throw Error('Unsupported native name.');
 const prefix=name(n[0]);return prefix?prefix+'.'+n[2]:n[2];
}
export function proofDeclarationName(ir){
 validateJudgment(ir);
 const j=ir.judgment;
 if(j.kind!=='proof'||!j.roundTrip)throw Error('Checked native proof required.');
 let head=j.term;while(head[0]==='app')head=head[1];
 if(head[0]!=='const')throw Error('Proof is not a constant application.');
 const rule=name(head[1]);
 if(!qualified.test(rule)||rule.length>159)throw Error('Unsupported declaration name.');
 return rule;
}
// Only recover a citation when every proof argument is an identifiable local.
// The declaration telescope, not a fixed rule table, selects argument roles.
export function recoverProofCitation(ir,inventory,language='en'){
 const rule=proofDeclarationName(ir);
 if(inventory?.schema!==1||inventory.format!=='leanduet.declaration-signatures'||
    inventory.entries?.length!==1||inventory.entries[0].name!==rule)throw Error('Declaration inventory mismatch.');
 const entry=inventory.entries[0],route=recoverDeclarationApplication(entry,ir);
 if(!route)throw Error('Original application does not match the declaration telescope.');
 const premises=route.arguments.filter(a=>a.role==='proof').map(a=>{
  const d=ir.judgment.context.find(x=>x.slot===a.localSlot);
  if(!d||d.internal||d.value!==null||!simple.test(d.display)||
     ir.judgment.context.filter(x=>x.display===d.display).length!==1)throw Error('Proof argument has no unique local citation.');
  return d.display;
 });
 const pack=languagePack(language);
 const labels=[...ruleRealizations({language:pack.id,rule}).filter(x=>x.role==='parse').map(x=>x.label),rule];
 for(const label of labels){
  const using=pack.grammar.using[0],join=pack.grammar.join[0];
  if(premises.length&&(!using||(premises.length>1&&!join)))continue;
  const text=[pack.grammar.prefix[0],label,premises.length?using:null,premises.length?premises.join(' '+join+' '):null].filter(Boolean).join(' ');
  try{
   const intent=parseRuleIntentCandidates(text);
   if(!equal(intent.rules,[rule])||!equal(intent.required,premises))continue;
   const plan=planConceptCandidates(intent,inventory,ir);
   if(plan.plans.length!==1)continue;
   return {text,language:pack.id,route,plan,status:'requires-native-replay'};
  }catch{}
 }
 throw Error('No unambiguous citation for this declaration.');
}
// Verify the full original application, not merely proposition equality or
// equality of selected proof slots. Inferred objects and universes matter.
export function checkProofCitation(original,inventory,citation,results){
 const resolved=resolveCheckedConcept(citation.plan,inventory,results);
 const c=resolved.candidates[0];
 if(resolved.candidates.length!==1||!c)return {status:'unresolved'};
 const a=original.judgment,b=c.ir.judgment;
 const preserved=equal(original.declaration,c.ir.declaration)&&original.path===c.ir.path&&
   equal(original.universes,c.ir.universes)&&equal(a.context,b.context)&&
   equal(a.type,b.type)&&equal(a.term,b.term);
 return {status:preserved?'exact-proof-route':'different-proof-route',candidate:c};
}
