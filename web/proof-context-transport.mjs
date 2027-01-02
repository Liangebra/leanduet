import {validateJudgment} from './semantic-ir.mjs';
import {reconstructProofIR} from './recursive-proof-ir.mjs';

const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const fail=message=>{throw Error(message);};
// Compare local declaration types modulo names of bound variables only.
// Free local slots, constants, universe levels, binder modes and all
// constructors still participate in equality. Never use proof irrelevance
// to equate two proof occurrences.
export function alpha(e){
 if(e===null)return null;
 switch(e[0]){
  case 'pi':case 'lambda':return [e[0],[],e[2],alpha(e[3]),alpha(e[4])];
  case 'let':return ['let',[],alpha(e[2]),alpha(e[3]),alpha(e[4]),e[5]];
  case 'app':return ['app',alpha(e[1]),alpha(e[2])];
  case 'projection':return ['projection',e[1],e[2],alpha(e[3])];
  default:return e;
 }
}
const sameTypeShape=(a,b)=>equal(alpha(a),alpha(b));
const checked=ir=>{
 const j=validateJudgment(ir).judgment;
 if(j.kind!=='proof'||!j.roundTrip)fail('Expected checked native proof judgment.');
 return j;
};
// Structural operations use free local slots, not names. Bound variables
// remain untouched, including those inside dependent binders.
function visit(e,local){
 switch(e[0]){
  case 'local':return local(e[1]);
  case 'app':return ['app',visit(e[1],local),visit(e[2],local)];
  case 'pi':case 'lambda':return [e[0],e[1],e[2],visit(e[3],local),visit(e[4],local)];
  case 'let':return ['let',e[1],visit(e[2],local),visit(e[3],local),visit(e[4],local),e[5]];
  case 'projection':return ['projection',e[1],e[2],visit(e[3],local)];
  default:return e;
 }
}
function dependencies(j,term){
 const declarations=new Map(j.context.map(d=>[d.slot,d])),needed=new Set();
 function add(slot){
  if(needed.has(slot))return ['local',slot];
  const d=declarations.get(slot);
  if(!d)fail('Unknown source local slot.');
  needed.add(slot);visit(d.type,add);
  if(d.value!==null)visit(d.value,add);
  return ['local',slot];
 }
 visit(term,add);visit(j.type,add);
 return j.context.filter(d=>needed.has(d.slot));
}
export function proofDependencies(proof){
 const term=reconstructProofIR(proof).term;
 return dependencies(proof.root.judgment,term);
}
// A typed injective renaming of the dependency-closed fragment of Gamma
// into Delta. This is deliberately narrower than arbitrary substitution.
// No matching by label, proof irrelevance, or guessed type equivalence.
export function transportProof(proof,target,assignments){
 const term=reconstructProofIR(proof).term;
 const j=proof.root.judgment,t=checked(target);
 if(!equal(proof.declaration,target.declaration)||!equal(proof.universes,target.universes))
  fail('Different declaration or universe context.');
 const needed=dependencies(j,term),source=new Map(needed.map(d=>[d.slot,d]));
 const dest=new Map(t.context.map(d=>[d.slot,d]));
 if(!Array.isArray(assignments)||assignments.length!==needed.length)fail('Map every dependency exactly once.');
 const map=new Map(),used=new Set();
 for(const a of assignments){
  if(!source.has(a?.from)||!dest.has(a.to)||map.has(a.from)||used.has(a.to))
   fail('Unknown or non-injective context assignment.');
  map.set(a.from,a.to);used.add(a.to);
 }
 const rename=e=>visit(e,slot=>{
  if(!map.has(slot))fail('Missing dependent slot.');
  return ['local',map.get(slot)];
 });
 for(const s of needed){
  const d=dest.get(map.get(s.slot));
  if(s.internal||d.internal||s.binder!==d.binder||
     !sameTypeShape(rename(s.type),d.type)||!sameTypeShape(s.value===null?null:rename(s.value),d.value))
   fail('Dependent declaration is not preserved at slot '+s.slot+' ('+s.display+' → '+d.display+').');
 }
 return {schema:1,format:'leanduet.transported-proof',term:rename(term),type:rename(j.type),
  assignments:needed.map(d=>({from:d.slot,to:map.get(d.slot)})),
  sourceOccurrence:proof.originOccurrence??proof.selectedPath,targetPath:target.path,
  status:'requires-native-check'};
}
// Composition is a partial operation: the second map must cover the image
// of the first. Validate the composite against the real target separately.
export function composeProofRenamings(first,second){
 if(!Array.isArray(first)||!Array.isArray(second))fail('Expected renaming arrays.');
 const middle=new Map(),used=new Set();
 for(const a of second){
  if(!Number.isSafeInteger(a?.from)||a.from<0||!Number.isSafeInteger(a.to)||a.to<0||middle.has(a.from)||used.has(a.to))fail('Invalid second renaming.');
  middle.set(a.from,a.to);used.add(a.to);
 }
 const sources=new Set(),targets=new Set();
 return first.map(a=>{
  if(!Number.isSafeInteger(a?.from)||a.from<0||sources.has(a.from)||!middle.has(a.to)||targets.has(a.to))fail('Renamings do not compose.');
  sources.add(a.from);targets.add(a.to);
  return {from:a.from,to:middle.get(a.to)};
 });
}


// General simultaneous substitution: each source slot maps to a closed-in-
// Delta expression, possibly a nonlocal object, proof, lambda, or constant.
// The input terms have no loose bound indices (validated as native judgments
// in the target scope); inserting them under binders cannot capture locals.
export function planProofSubstitution(proof,target,assignments){
 const term=reconstructProofIR(proof).term,j=proof.root.judgment,t=checked(target);
 if(!equal(proof.declaration,target.declaration)||!equal(proof.universes,target.universes))
  fail('Different declaration or universe context.');
 const needed=dependencies(j,term);
 const contextPlan=planContextSubstitution(needed,t.context,assignments);
 return {schema:1,format:'leanduet.dependent-proof-substitution',
  source:{context:needed,term,type:j.type},assignments:contextPlan.assignments,
  targetContext:t.context,term:contextPlan.apply(term),type:contextPlan.apply(j.type),status:'requires-native-check'};
}

// Composition is simultaneous, not sequential within an assignment list.
// The caller must validate the resulting context morphism in Lean.
export function composeProofSubstitutions(first,second){
 if(!Array.isArray(first)||!Array.isArray(second))fail('Expected substitution arrays.');
 const map=new Map();
 for(const a of second){
  if(!Number.isSafeInteger(a?.from)||a.from<0||map.has(a.from)||!Array.isArray(a.term))fail('Invalid second substitution.');
  map.set(a.from,a.term);
 }
 const seen=new Set();
 return first.map(a=>{
  if(!Number.isSafeInteger(a?.from)||a.from<0||seen.has(a.from)||!Array.isArray(a.term))fail('Invalid first substitution.');
  seen.add(a.from);
  return {from:a.from,term:visit(a.term,slot=>{
   if(!map.has(slot))fail('Missing intermediate slot.');
   return map.get(slot);
  })};
 });
}

// Shared simultaneous substitution on a fully specified source telescope.
// The result is a structural plan only; native Lean checks dependent types
// and let values in telescope order. Images contain no open syntax or loose
// indices, so insertion under a binder is capture avoiding.
export function planContextSubstitution(sourceContext,targetContext,assignments){
 const placeholder=['sort',['zero']];
 function scope(context,term=placeholder){
  validateJudgment({schema:1,format:'leanduet.kernel-judgment',path:'context-substitution',
   declaration:[],universes:[],judgment:{context,kind:'expression',term,type:placeholder,formula:null}});
 }
 scope(sourceContext);scope(targetContext);
 const source=new Set(sourceContext.map(d=>d.slot));
 if(!Array.isArray(assignments)||assignments.length!==source.size)fail('Map every dependency exactly once.');
 const map=new Map();
 for(const a of assignments){
  if(!source.has(a?.from)||map.has(a.from)||!Array.isArray(a.term))fail('Invalid substitution assignment.');
  scope(targetContext,a.term);
  map.set(a.from,a.term);
 }
 const apply=e=>visit(e,slot=>{
  if(!map.has(slot))fail('Missing dependent slot.');
  return map.get(slot);
 });
 return {assignments:sourceContext.map(d=>({from:d.slot,term:map.get(d.slot)})),apply};
}
