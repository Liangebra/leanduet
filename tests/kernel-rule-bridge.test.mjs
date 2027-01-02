import test from 'node:test';
import assert from 'node:assert/strict';
import {kernelRuleOccurrence,parseKernelRuleCitation,renderKernelRuleCitation,recoverKernelArgument,renderKernelArgument,replayKernelArgument,localApplicationRoles} from '../web/kernel-rule-bridge.mjs';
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


// A nested native-IR fixture. Independent Lean extraction is exercised by
// kernel_rule_bridge_integration.py; these are structural regression inputs.
function nestedIR(){
 const x=eqIR(),ctx=x.judgment.context,levels=[['succ',['zero']]],a=local(0),b=local(1),c=local(2);
 ctx.push(decl(5,'hac',eq(a,c)));
 const proof=(path,term,type,kind,edges=[])=>({path,kind,binderSlot:null,edges,
  judgment:{...x.judgment,context:ctx,term,type,typeDisplay:'display only'}});
 const h=proof('proof/arg4/arg3',local(3),eq(a,b),'hypothesis');
 const s=proof('proof/arg4',app(con('Eq.symm',levels),con('Nat'),a,b,local(3)),
  eq(b,a),'application',[{role:'argument',index:3,node:h}]);
 const k=proof('proof/arg5',local(5),eq(a,c),'hypothesis');
 const root=proof('proof',app(con('Eq.trans',levels),con('Nat'),b,a,c,s.judgment.term,k.judgment.term),
  eq(b,c),'application',[{role:'argument',index:4,node:s},{role:'argument',index:5,node:k}]);
 return {schema:1,format:'leanduet.recursive-proof-ir',selectedPath:x.path,
  declaration:x.declaration,universes:x.universes,root};
}
test('nested native rules compose into a bilingual argument and replay',()=>{
 const x=nestedIR(),before=JSON.stringify(x);
 const a=recoverKernelArgument(x);
 assert.equal(a.status,'native-structural-argument');
 assert.deepEqual(a.steps.map(s=>s.rule),['Eq.symm','Eq.trans']);
 assert.equal(a.steps[1].premises[0].path,a.steps[0].path);
 assert.equal(a.steps[0].premises[0].slot,3);
 assert.equal(a.steps[1].premises[1].slot,5);
 for(const lang of ['zh','en']){
  const reading=renderKernelArgument(x,lang);
  assert.equal(reading.citations.length,2);
  const r=replayKernelArgument(x,reading.citations);
  assert.equal(r.status,'requires-native-reelaboration');
  assert.equal(r.term,'(_root_.Eq.trans (_root_.Eq.symm hab) hac)');
 }
 assert.equal(JSON.stringify(x),before);
});
test('replay rejects citation reordering and changed same-typed proof identity',()=>{
 const x=nestedIR();
 x.root.judgment.context.push(decl(6,'hab2',eq(local(0),local(1))));
 const rows=renderKernelArgument(x,'zh').citations;
 assert.throws(()=>replayKernelArgument(x,[...rows].reverse()),/occurrence changed/);
 assert.throws(()=>replayKernelArgument(x,[{...rows[0],text:rows[0].text.replace('hab','hab2')},rows[1]]),/proof route/);
 assert.throws(()=>replayKernelArgument(x,rows.slice(1)),/complete citations/);
});
test('omitted or opaque proof evidence never becomes a completed argument',()=>{
 const x=nestedIR();
 x.root.edges.pop();
 assert.equal(recoverKernelArgument(x).status,'unresolved');
 assert.deepEqual(recoverKernelArgument(x).steps,[]);
 const y=nestedIR(),node=y.root.edges[0].node;
 node.kind='opaque';node.edges=[];
 assert.equal(renderKernelArgument(y,'zh').status,'unresolved');
});
test('generated presentation labels never shadow existing locals',()=>{
 const x=nestedIR();
 x.root.judgment.context.push(decl(6,'duet_step1',eq(local(0),local(1))));
 const reading=renderKernelArgument(x,'zh');
 assert.equal(reading.steps[0].label,'duet_step2');
 assert.equal(reading.steps[1].premises[0].label,'duet_step2');
});

test('lambda scope preserves binder slot and rejects changed scope citation',()=>{
 const P=local(0),ctx=[decl(0,'P',['sort',['zero']])],d=decl(1,'h',P);
 const type=['pi',name('h'),'explicit',P,P];
 const x=ir(ctx,['lambda',name('h'),'explicit',P,['bound',0]],type);
 const body={path:'proof/body',kind:'hypothesis',binderSlot:null,edges:[],
  judgment:{...x.judgment,context:[...ctx,d],term:local(1),type:P}};
 const tree={schema:1,format:'leanduet.recursive-proof-ir',selectedPath:x.path,
  declaration:x.declaration,universes:[],root:{path:'proof',kind:'lambda',binderSlot:1,
   judgment:x.judgment,edges:[{role:'body',node:body}]}};
 const a=renderKernelArgument(tree,'zh');
 assert.equal(a.steps[0].binderSlot,1);
 assert.equal(a.steps[0].result.slot,1);
 assert.equal(replayKernelArgument(tree,a.citations).term,'(fun duet_step1 => duet_step1)');
 const bad=structuredClone(a.citations);bad[0].binderSlot=0;
 assert.throws(()=>replayKernelArgument(tree,bad),/Binder identity changed/);
});

test('general local implication application retains the actual function and argument',()=>{
 const P=local(0),Q=local(1),ctx=[decl(0,'P',['sort',['zero']]),decl(1,'Q',['sort',['zero']]),
  decl(2,'f',['pi',name('h'),'explicit',P,Q]),decl(3,'h',P)];
 const x=ir(ctx,app(local(2),local(3)),Q);
 const leaf={path:'proof/arg0',kind:'hypothesis',binderSlot:null,edges:[],
  judgment:{...x.judgment,term:local(3),type:P}};
 const tree={schema:1,format:'leanduet.recursive-proof-ir',selectedPath:x.path,declaration:x.declaration,universes:[],
  root:{path:'proof',kind:'application',binderSlot:null,judgment:x.judgment,edges:[{role:'argument',index:0,node:leaf}]}};
 const a=renderKernelArgument(tree,'zh');
 assert.equal(a.steps[0].target.slot,2);
 assert.equal(a.steps[0].signatureEvidence.roles[0].role,'proof');
 assert.equal(a.steps[0].premises[0].slot,3);
 assert.equal(replayKernelArgument(tree,a.citations).term,'(@f h)');
 const bad=structuredClone(a.citations);bad[0].target.slot=3;
 assert.throws(()=>replayKernelArgument(tree,bad),/Native application changed/);
});

test('dependent signature instantiates proposition parameter before proof argument',()=>{
 const prop=['sort',['zero']],P=local(0),h=local(1),ctx=[decl(0,'P',prop),decl(1,'h',P)];
 const sig=['pi',name('p'),'implicit',prop,['pi',name('hp'),'explicit',['bound',0],['bound',1]]];
 const e=localApplicationRoles(sig,[P,h],[{type:prop},{type:P}],ctx,P);
 assert.deepEqual(e.roles.map(r=>[r.visibility,r.role]),[['implicit','type-or-proposition'],['explicit','proof']]);
 assert.equal(localApplicationRoles(sig,[P,h],[{type:prop},{type:prop}],ctx,P),null);
 assert.equal(localApplicationRoles(sig,[P,h],[{type:prop},{type:P}],ctx,prop),null);
});
test('dependent signature substitution respects nested binder indices',()=>{
 const prop=['sort',['zero']],P=local(0),ctx=[decl(0,'P',prop)];
 const sig=['pi',name('p'),'explicit',prop,['pi',name('h'),'explicit',['bound',0],['bound',1]]];
 const expected=['pi',name('h'),'explicit',P,P];
 assert.deepEqual(localApplicationRoles(sig,[P],[{type:prop}],ctx,expected).resultType,expected);
});
test('a checked reference head is not an extra premise and cannot mask a missing one',()=>{
 const x=nestedIR(),n=x.root;
 let head=n.judgment.term;
 while(head[0]==='app')head=head[1];
 const judgment={...n.judgment,term:head,type:['pi',name('P'),'implicit',['sort',['zero']],['bound',0]]};
 n.edges.unshift({role:'head',node:{path:'proof/head',kind:'reference',edges:[],binderSlot:null,judgment}});
 assert.deepEqual(recoverKernelArgument(x).steps.map(s=>s.rule),['Eq.symm','Eq.trans']);
 n.edges.pop();
 assert.equal(recoverKernelArgument(x).status,'unresolved');
});
