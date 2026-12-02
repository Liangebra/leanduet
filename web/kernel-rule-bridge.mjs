import {validateJudgment} from './semantic-ir.mjs';
import {matchInferenceSchema} from './inference-schemas.mjs';
import {concreteRuleCitation} from './shared-rule-citation.mjs';
import {parseRuleIntent} from './rule-intent.mjs';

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
