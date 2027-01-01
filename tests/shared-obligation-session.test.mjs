import test from 'node:test';
import assert from 'node:assert/strict';
import {sharedObligationSession} from '../web/shared-obligation-session.mjs';
const name=s=>[[],'str',s],prop=['sort',['zero']];
const local=n=>['local',n],hole=id=>['hole',id],app=(f,a)=>['app',f,a];
const ctx=[{slot:0,name:name('P'),display:'P',binder:'explicit',internal:false,type:prop,value:null},
 {slot:1,name:name('hp'),display:'hp',binder:'explicit',internal:false,type:local(0),value:null},
 {slot:2,name:name('hq'),display:'hq',binder:'explicit',internal:false,type:local(0),value:null}];
const identity=ctx.map(d=>({from:d.slot,term:local(d.slot)}));
const record=(id,partialType,requires=[])=>({schema:1,format:'leanduet.contextual-obligation',status:'open',origin:'application-premise',
 id,index:0,proofIndex:0,display:id,context:ctx,type:requires.length?null:partialType,partialType,
 typeStatus:requires.length?'unresolved':'determined',requires,choices:[],substitution:identity});
const r=[record('h',local(0)),record('k',app(['const',name('R'),[]],hole('h')),['h']),record('z',local(0))];
const makeApp=ids=>({schema:1,format:'leanduet.open-application',status:'open',rule:name('f'),context:ctx,holes:ids,
 term:ids.reduce((f,id)=>app(f,hole(id)),['const',name('f'),[]]),type:local(0)});
const full=makeApp(['h','k','z']);
const target={schema:1,format:'leanduet.kernel-judgment',path:'root',declaration:[],universes:[],judgment:{
 context:ctx,kind:'proof',term:local(1),type:local(0),formula:null,
 roundTrip:{mode:'same-environment-fresh-context',checked:true,shapePreserved:true,encodingPreserved:true,typeDefEq:true,freshContextChecked:true}}};
const swap=[identity[0],{from:1,term:local(2)},{from:2,term:local(1)}];
function setup(){
 const session=sharedObligationSession(full,r);
 session.setOccurrence('left',target,identity,makeApp(['h','k']));
 session.setOccurrence('right',target,swap,makeApp(['h','k']));
 session.setOccurrence('independent',target,identity,makeApp(['z']));
 return session;
}
test('one assignment updates two contexts and dependent types, leaves unrelated projection cached',()=>{
 const s=setup();for(const k of ['left','right','independent'])s.read(k);
 const before=s.stats();
 assert.deepEqual(new Set(s.setAssignment('h',local(1))),new Set(['h','k']));
 assert.deepEqual(s.read('left').obligations[1].expected,app(['const',name('R'),[]],local(1)));
 assert.deepEqual(s.read('right').obligations[1].expected,app(['const',name('R'),[]],local(2)));
 s.read('independent');
 const after=s.stats();assert.equal(after.obligations-before.obligations,2);assert.equal(after.occurrences-before.occurrences,2);
 assert.deepEqual(s.setAssignment('h',local(1)),[]);
 assert.throws(()=>s.setAssignment('h',['bound',0]));
});
test('withdrawal reopens dependent type, incremental results agree with cold replay',()=>{
 const s=setup();s.setAssignment('k',local(2));assert.equal(s.obligation('k').term,null);
 for(const value of [local(1),local(2),null]){
  s.setAssignment('h',value);
  const cold=setup();cold.setAssignment('k',local(2));cold.setAssignment('h',value);
  for(const key of ['left','right','independent'])assert.deepEqual(s.read(key).plan,cold.read(key).plan);
 }
 assert.equal(s.obligation('k').term,null);assert.equal(s.obligation('k').status,'dependent-open');
});
test('editing one target occurrence does not recompute shared obligations or other targets',()=>{
 const s=setup();for(const key of ['left','right','independent'])s.read(key);
 const before=s.stats();s.setOccurrence('left',target,swap,makeApp(['h','k']));
 for(const key of ['left','right','independent'])s.read(key);
 const after=s.stats();assert.equal(after.obligations,before.obligations);assert.equal(after.occurrences-before.occurrences,1);
});

test('native check responses are bound to live occurrence revisions, unaffected views remain usable',()=>{
 const s=setup(),left=s.read('left'),independent=s.read('independent');
 const result=v=>({schema:1,format:'leanduet.open-occurrence-check',status:'open-checked',proofChecked:false,
  holes:v.obligations.filter(o=>o.term===null).map(o=>o.id),term:v.term,type:v.type});
 assert.equal(s.acceptNativeResult('left',left.revision,result(left)),true);
 assert.equal(s.read('left').nativeCheck.status,'open-checked');
 s.setAssignment('h',local(1));
 assert.equal(s.acceptNativeResult('left',left.revision,result(left)),false);
 assert.equal(s.acceptNativeResult('independent',independent.revision,result(independent)),true);
 const fresh=s.read('left');
 assert.equal(s.acceptNativeResult('left',fresh.revision,{...result(fresh),proofChecked:true}),false);
 assert.equal(s.acceptNativeResult('left',fresh.revision,result(fresh)),true);
});
