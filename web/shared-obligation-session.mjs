import {validateJudgment,validateOpenExpression} from './semantic-ir.mjs';
import {validateOpenApplication,planOpenApplicationSubstitution} from './contextual-obligations.mjs';
import {planContextSubstitution} from './proof-context-transport.mjs';

const clone=x=>structuredClone(x);
const fail=m=>{throw Error(m);};
const refs=(e,out=new Set())=>{
 if(Array.isArray(e)){if(e[0]==='hole')out.add(e[1]);else for(const x of e)refs(x,out);}
 return out;
};
// Replace only hole occurrences, not native names, and do not recursively
// rewrite a supplied image. Solutions are closed in the creation context.
function resolve(e,solutions){
 if(!Array.isArray(e))return e;
 if(e[0]==='hole')return solutions.get(e[1])??e;
 switch(e[0]){
  case'app':return ['app',resolve(e[1],solutions),resolve(e[2],solutions)];
  case'pi':case'lambda':return [e[0],e[1],e[2],resolve(e[3],solutions),resolve(e[4],solutions)];
  case'let':return ['let',e[1],resolve(e[2],solutions),resolve(e[3],solutions),resolve(e[4],solutions),e[5]];
  case'projection':return ['projection',e[1],e[2],resolve(e[3],solutions)];
  default:return e;
 }
}
function scope(context,term){
 const sort=['sort',['zero']];
 validateJudgment({schema:1,format:'leanduet.kernel-judgment',declaration:[],universes:[],path:'solution',
  judgment:{context,term,type:sort,kind:'expression',formula:null}});
}
// This session owns one explicit creation telescope and its result-local
// identities. No inferred cross-revision identity, no proof certification.
export function sharedObligationSession(application,records){
 application=clone(application);records=clone(records);
 validateOpenApplication(application,records);
 if(records.some(r=>r.origin!=='application-premise'))fail('Only application obligations supported.');
 const byId=new Map(records.map(r=>[r.id,r])),dependents=new Map(records.map(r=>[r.id,new Set()]));
 for(const r of records)for(const dep of r.requires)dependents.get(dep).add(r.id);
 const assignments=new Map(),cache=new Map(),occurrences=new Map(),views=new Map();
 const counts={obligations:0,occurrences:0};let revision=0;
 function invalidate(id){
  const todo=[id],seen=new Set();
  while(todo.length){const k=todo.pop();if(seen.has(k))continue;seen.add(k);
   cache.delete(k);for(const next of dependents.get(k))todo.push(next);
  }
  // An occurrence can depend on fewer holes than the whole document.
  for(const [key,o] of occurrences)if([...o.dependencies].some(k=>seen.has(k)))views.delete(key);
  return [...seen];
 }
 function evaluate(id){
  if(cache.has(id))return cache.get(id);
  const r=byId.get(id);if(!r)fail('Unknown obligation '+id);
  const deps=new Map();
  for(const k of r.requires){const d=evaluate(k);if(d.term!==null)deps.set(k,d.term);}
  const expected=resolve(r.partialType,deps);
  const term=refs(expected).size===0?(assignments.get(id)??null):null;
  const value={id,expected,term,status:term?'requires-native-check':refs(expected).size?'dependent-open':'open'};
  counts.obligations++;cache.set(id,value);return value;
 }
 function setAssignment(id,term){
  if(!byId.has(id))fail('Unknown obligation '+id);
  if(term!==null)scope(application.context,term);
  if(JSON.stringify(assignments.get(id)??null)===JSON.stringify(term))return [];
  if(term===null)assignments.delete(id);else assignments.set(id,clone(term));
  revision++;return invalidate(id);
 }
 // Each target has its own explicit context substitution. Replacing one
 // occurrence (e.g. a locally edited definition) invalidates only that view.
 function setOccurrence(key,target,images,projection=application){
  if(typeof key!=='string'||!key)fail('Expected occurrence ID.');
  projection=clone(projection);
  if(JSON.stringify(projection.context)!==JSON.stringify(application.context))fail('Different creation context.');
  const subset=records.filter(r=>projection.holes.includes(r.id));
  const plan=planOpenApplicationSubstitution(projection,subset,clone(target),clone(images));
  occurrences.set(key,{plan,dependencies:new Set(projection.holes),ids:[...projection.holes]});views.delete(key);revision++;
 }
 function read(key){
  if(!occurrences.has(key))fail('Unknown occurrence '+key);
  if(views.has(key))return clone(views.get(key));
  const {plan,ids}=occurrences.get(key);
  const morphism=planContextSubstitution(plan.sourceContext,plan.targetContext,plan.assignments);
  const solved=new Map(),rows=[];
  for(const id of ids){
   const v=evaluate(id);if(v.term!==null)solved.set(id,morphism.apply(v.term));
   rows.push({...v,expected:morphism.apply(v.expected),term:v.term===null?null:morphism.apply(v.term)});
  }
  const term=resolve(plan.term,solved),type=resolve(plan.type,solved);
  validateOpenExpression(plan.targetContext,term,ids);
  validateOpenExpression(plan.targetContext,type,ids);
  const value={key,revision,status:'requires-native-check',term,type,obligations:rows,
   plan:{...plan,solutions:ids.filter(id=>evaluate(id).term!==null).map(id=>({
    id,sourceTerm:evaluate(id).term,targetTerm:solved.get(id)})),resolvedTerm:term,resolvedType:type}};
  counts.occurrences++;views.set(key,value);return clone(value);
 }
 return {setAssignment,setOccurrence,read,stats:()=>({...counts,revision}),obligation:id=>clone(evaluate(id))};
}
