import test from 'node:test';
import assert from 'node:assert/strict';
import {kernelRuleOccurrence,parseKernelRuleCitation,renderKernelRuleCitation} from '../web/kernel-rule-bridge.mjs';
const name=s=>s.split('.').reduce((p,k)=>[p,'str',k],[]);
const con=(s,levels=[])=>['const',name(s),levels];
const local=i=>['local',i];
const app=(head,...args)=>args.reduce((f,a)=>['app',f,a],head);
const eq=(a,b,carrier=con('Nat'))=>app(con('Eq',[['succ',['zero']]]),carrier,a,b);
const and=(a,b)=>app(con('And'),a,b);
const decl=(slot,display,type)=>({slot,display,name:name(display),binder:'explicit',internal:false,value:null,type});
function ir(context,term,type){
 return {schema:1,format:'leanduet.kernel-judgment',path:'root/body',declaration:name('demo'),universes:[],
  judgment:{context,term,type,kind:'proof',formula:null,roundTrip:{mode:'same-environment-fresh-context',checked:true,shapePreserved:true,encodingPreserved:true,typeDefEq:true,freshContextChecked:true}}};
}
const eqIR=()=>ir([decl(0,'a',con('Nat')),decl(1,'b',con('Nat')),decl(2,'c',con('Nat')),
 decl(3,'hab',eq(local(0),local(1))),decl(4,'hbc',eq(local(1),local(2)))],
 app(con('Eq.trans',[['succ',['zero']]]),con('Nat'),local(0),local(1),local(2),local(3),local(4)),eq(local(0),local(2)));
test('native route retains exact proof arguments and full expression',()=>{
 const input=eqIR(),o=kernelRuleOccurrence(input);
 assert.deepEqual(o.premiseSlots,[3,4]);
 assert.deepEqual(o.originalTerm,input.judgment.term);
 assert.equal(o.implicitArguments.length,4);
 for(const lang of ['en','zh']){
  const r=renderKernelRuleCitation(input,lang);
  assert.equal(r.recovered.term,'Eq.trans hab hbc');
  assert.deepEqual(r.recovered.premiseSlots,[3,4]);
 }
});
test('same proposition does not identify proof constructors or local occurrences',()=>{
 const P=local(0),context=[decl(0,'P',['sort',['zero']]),decl(1,'h',and(P,P))];
 const left=ir(context,app(con('And.left'),P,P,local(1)),P);
 const right=ir(context,app(con('And.right'),P,P,local(1)),P);
 assert.equal(kernelRuleOccurrence(left).rule,'And.left');
 assert.equal(kernelRuleOccurrence(right).rule,'And.right');
 const ambiguous=eqIR();ambiguous.judgment.context.push(decl(5,'hab',eq(local(0),local(1))));
 assert.equal(kernelRuleOccurrence(ambiguous),null);
});
test('strict native carrier, argument order and proof evidence checks',()=>{
 const x=eqIR();
 assert.throws(()=>parseKernelRuleCitation('由 等式传递性 使用 hbc 与 hab',x));
 const wrong=structuredClone(x);wrong.judgment.context[4].type=eq(local(1),local(2),con('Int'));
 assert.equal(kernelRuleOccurrence(wrong),null);
 const unverified=structuredClone(x);delete unverified.judgment.roundTrip;
 assert.throws(()=>kernelRuleOccurrence(unverified));
 const counterfeit=structuredClone(x);let head=counterfeit.judgment.term;
 while(head[0]==='app')head=head[1];
 head[1]=[[],'str','Eq.trans'];
 assert.equal(kernelRuleOccurrence(counterfeit),null);
});
