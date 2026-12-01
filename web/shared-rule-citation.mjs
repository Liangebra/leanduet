import {contextCandidates} from './context-grammar.mjs';
import {hasInferenceSchema} from './inference-schemas.mjs';
import {languagePack,ruleRealizations} from './languages.mjs';
import {parseRuleIntent} from './rule-intent.mjs';

// These are controlled rule citations, not unrestricted proof prose. Their
// abstract structure is independent of language; both directions go through
// the same contextual schema matcher. Require explicit premise identities.
function resolve(rule,premises,goal,facts){
 if(!hasInferenceSchema(rule)||!Array.isArray(premises)||!premises.length||
    premises.some(name=>!facts.has(name)))return null;
 const expected=[rule,...premises].join(' ');
 return contextCandidates(goal,premises,facts).find(c=>c.rule===rule&&c.term===expected)||null;
}
export function parseSharedRuleCitation(text,{goal,facts}){
 const {rule,required}=parseRuleIntent(text,{ordered:true});
 const candidate=resolve(rule,required,goal,facts);
 if(!candidate)throw Error('No matching shared inference schema in this context.');
 return candidate;
}
export function renderSharedRuleCitation({rule,premises,goal,facts,language}){
 const candidate=resolve(rule,premises,goal,facts);
 if(!candidate)throw Error('Cannot render an unsupported or mismatched inference.');
 const pack=languagePack(language);
 if(pack.id!==language)throw Error('Unknown concrete language.');
 const lexical=ruleRealizations({language,rule}).filter(entry=>entry.role==='parse');
 const using=pack.grammar.using[0],join=pack.grammar.join[0];
 if(!using||(!join&&premises.length>1))throw Error('Language has no compatible citation grammar.');
 // Prefer a reviewed parse alias; a render-only phrase is not presumed to
 // have a valid inverse. Global alias collisions must not choose a rule.
 for(const entry of lexical){
  const text=[pack.grammar.prefix[0],entry.label,using,premises.join(' '+join+' ')].filter(Boolean).join(' ');
  try{
   const recovered=parseSharedRuleCitation(text,{goal,facts});
   if(recovered.term===candidate.term)return {text,candidate,language,roundTrip:'structural-candidate'};
  }catch{}
 }
 throw Error('No unambiguous reviewed concrete citation for this inference.');
}
