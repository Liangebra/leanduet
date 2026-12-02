// A bounded, declarative structural fragment shared by inference and concrete
// language realizations. Patterns describe abstract formula shapes. A concrete adapter must preserve
// its own binding/type evidence; only Lean elaboration can certify an application.
const variable=name=>({meta:name});
const binary=(op,left,right)=>({kind:'binary',op,left,right});
const A=variable('A'),B=variable('B'),C=variable('C');
const schemas=[
 {rule:'And.left',label:'left conjunction elimination',premises:[binary('∧',A,B)],result:A},
 {rule:'And.right',label:'right conjunction elimination',premises:[binary('∧',A,B)],result:B},
 {rule:'Eq.symm',label:'equality symmetry',premises:[binary('=',A,B)],result:binary('=',B,A)},
 {rule:'And.intro',label:'conjunction introduction',premises:[A,B],result:binary('∧',A,B)},
 {rule:'Eq.trans',label:'transitivity =',premises:[binary('=',A,B),binary('=',B,C)],result:binary('=',A,C)}
];
function freeze(value){if(value&&typeof value==='object'&&!Object.isFrozen(value)){for(const v of Object.values(value))freeze(v);Object.freeze(value);}return value;}
export const inferenceSchemas=freeze(schemas);
const byRule=new Map(inferenceSchemas.map(schema=>[schema.rule,schema]));
export const hasInferenceSchema=rule=>byRule.has(rule);

function match(pattern,actual,bindings){
 if(!actual||typeof actual!=='object')return false;
 if(Object.hasOwn(pattern,'meta')){
  if(bindings.has(pattern.meta))return JSON.stringify(bindings.get(pattern.meta))===JSON.stringify(actual);
  bindings.set(pattern.meta,actual);return true;
 }
 return actual.kind===pattern.kind&&actual.op===pattern.op&&
  match(pattern.left,actual.left,bindings)&&match(pattern.right,actual.right,bindings);
}
export function matchInferenceSchema(rule,premises,result){
 const schema=byRule.get(rule);
 if(!schema||!Array.isArray(premises)||premises.length!==schema.premises.length)return null;
 const bindings=new Map();
 if(!schema.premises.every((pattern,i)=>match(pattern,premises[i],bindings))||
    !match(schema.result,result,bindings))return null;
 return {rule:schema.rule,label:schema.label,substitution:Object.fromEntries(bindings),
  status:'structural-candidate'};
}
