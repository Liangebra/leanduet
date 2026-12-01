import {sameScopedFormula} from './math-formula.mjs';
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
 const text=concreteRuleCitation(rule,premises,language);
 const recovered=parseSharedRuleCitation(text,{goal,facts});
 if(recovered.term!==candidate.term)throw Error('Citation changed its structural interpretation.');
 return {text,candidate,language,roundTrip:'structural-candidate'};
}

// Shared concrete syntax. The caller supplies a mathematical matcher; this
// function guarantees only that the rule and ordered names parse back.
export function concreteRuleCitation(rule,premises,language){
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
   const recovered=parseRuleIntent(text,{ordered:true});
   if(recovered.rule===rule&&JSON.stringify(recovered.required)===JSON.stringify(premises))return text;
  }catch{}
 }
 throw Error('No unambiguous reviewed concrete citation for this inference.');
}


// Recover a citation only from an actual supported application whose proof
// arguments are visible local hypotheses, with matching node-local identities.
// This deliberately does not reverse-engineer opaque terms or complex proofs.
export function citationFromOccurrence(node,language){
 if(node?.kind!=='apply'||node.truncated||node.omittedProofArguments||
    !hasInferenceSchema(node.reference)||!Array.isArray(node.scope)||!Array.isArray(node.children))return null;
 const premises=[],facts=new Map();
 for(const child of node.children){
  if(child.kind!=='hypothesis'||child.truncated||typeof child.term!=='string'||!Array.isArray(child.scope))return null;
  const inParent=node.scope.filter(local=>local.name===child.term);
  const inChild=child.scope.filter(local=>local.name===child.term);
  if(inParent.length!==1||inChild.length!==1)return null;
  const p=inParent[0],c=inChild[0];
  if(!Number.isInteger(p.contextIndex)||p.contextIndex!==c.contextIndex||
    p.usedInTerm!==true||c.usedInTerm!==true||
    !sameScopedFormula(p.type,c.type)||!sameScopedFormula(c.type,child.type))return null;
  premises.push(child.term);facts.set(child.term,p.type);
 }
 try{
  const result=renderSharedRuleCitation({rule:node.reference,premises,goal:node.type,facts,language});
  return {...result,occurrencePath:node.path,premiseContextIndices:premises.map(name=>node.scope.find(local=>local.name===name).contextIndex)};
 }catch{return null;}
}
