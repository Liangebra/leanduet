import test from 'node:test';
import assert from 'node:assert/strict';
import {createNativeEditorSession} from '../web/native-editor-session.mjs';
const name=s=>[[],'str',s],prop=['sort',['zero']],local=i=>['local',i];
const P={name:'P',type:'Prop',kind:'given'},hp={name:'hp',type:'P',kind:'assume'},hq={...hp,name:'hq'};
const base=(bindings=[P,hp,hq])=>({name:'demo',bindings,imports:[],goal:'P',mode:'application',
 request:{rule:'f',objects:[],proofs:['?']},statement:'example'});
function fixture(plan){
 const context=plan.bindings.map((b,slot)=>({slot,name:name(b.name),display:b.name,binder:'explicit',
  internal:false,type:b.type==='Prop'?prop:local(0),value:null}));
 const chosen=plan.request.proofs[0];
 if(chosen!=='?')return {schema:1,format:'leanduet.draft-discourse',complete:true,obligations:[],
  candidates:[{chosen}],branch:{openApplication:null}};
 const hole={schema:1,format:'leanduet.contextual-obligation',status:'open',id:'a',origin:'application-premise',
  index:1,proofIndex:0,display:'P',context,type:local(0),partialType:local(0),typeStatus:'determined',
  choices:context.filter(d=>d.type[0]==='local').map(d=>({kind:'local',slot:d.slot,name:d.name,type:d.type})),
  requires:[],substitution:context.map(d=>({from:d.slot,term:local(d.slot)}))};
 return {schema:1,format:'leanduet.draft-discourse',complete:false,candidates:[],obligations:[hole],
  branch:{openApplication:{schema:1,format:'leanduet.open-application',status:'open',rule:name('f'),
   context,holes:['a'],term:['app',['const',name('f'),[]],['hole','a']],type:local(0)}}};
}
function setup(){
 let epoch='env1',calls=0;
 const editor=createNativeEditorSession({readEnvironment:async()=>({epoch,reusable:true}),
  solve:async(plan,requested)=>{calls++;assert.equal(requested,epoch);
   return {result:fixture(plan),environment:{epoch,reusable:true},execution:{provider:'test-native'}};}});
 return {editor,calls:()=>calls,setEpoch:v=>{epoch=v;}};
}
test('explicit proof selection uses shared propagation and survives a binder insertion only after fresh matching',async()=>{
 const {editor,calls}=setup(),p=base(),first=await editor.check('a.md',p);
 const selected=await editor.choose('a.md',p,p,first.checked,'a',2);
 assert.equal(selected.checked.complete,true);
 assert.equal(selected.plan.request.proofs[0],'hq');
 assert.deepEqual(selected.propagation.term,['app',['const',name('f'),[]],local(2)]);
 const edited=base([P,{...hp,name:'extra'},hp,hq]);
 const migrated=await editor.check('a.md',edited);
 assert.equal(migrated.checked.complete,true);
 assert.equal(migrated.plan.request.proofs[0],'hq');
 assert.deepEqual(migrated.propagation.term,['app',['const',name('f'),[]],local(3)]);
 assert.equal(calls(),4);
 const removed=await editor.check('a.md',base([P,hp]));
 assert.equal(removed.checked.complete,false);assert.equal(removed.dropped,1);
});
test('same semantic request is reused; file identity and environment changes are isolated',async()=>{
 const {editor,calls,setEpoch}=setup(),p=base();
 const first=await editor.check('a.md',p);
 await editor.choose('a.md',p,p,first.checked,'a',2);
 const again=await editor.check('a.md',{...p,statement:'new formatting'});
 assert.equal(again.checked.complete,true);assert.equal(calls(),2);
 const other=await editor.check('b.md',p);assert.equal(other.checked.complete,false);assert.equal(calls(),3);
 setEpoch('env2');
 const refreshed=await editor.check('a.md',p);
 assert.equal(refreshed.checked.complete,true);assert.equal(calls(),5);
});
test('changed proof route does not inherit earlier choices',async()=>{
 const {editor}=setup(),p=base(),first=await editor.check('a.md',p);
 await editor.choose('a.md',p,p,first.checked,'a',2);
 const changed={...p,request:{...p.request,rule:'g'}};
 const result=await editor.check('a.md',changed);
 assert.equal(result.checked.complete,false);
});

test('a reusable request cannot publish an uncached result even with the same epoch',async()=>{
 let calls=0, downgrade=true;
 const editor=createNativeEditorSession({
  readEnvironment:async()=>({epoch:'env1',reusable:true}),
  solve:async plan=>{calls++;return {result:fixture(plan),environment:{epoch:'env1',reusable:!downgrade}};}
 });
 const p=base();
 await assert.rejects(editor.check('a.md',p),/Native environment changed/);
 downgrade=false;
 const accepted=await editor.check('a.md',p);
 assert.equal(accepted.checked.complete,false);
 await editor.check('a.md',p);
 assert.equal(calls,2,'a rejected result must not populate the reusable cache');
});
test('nonreusable environment results are never reused across editor checks',async()=>{
 let calls=0;
 const editor=createNativeEditorSession({
  readEnvironment:async()=>({epoch:'uncertain',reusable:false}),
  solve:async(plan,epoch)=>{
   assert.match(epoch,/:uncached:/);calls++;
   return {result:fixture(plan),environment:{epoch:'uncertain',reusable:false}};
  }
 });
 await editor.check('a.md',base());await editor.check('a.md',base());
 assert.equal(calls,2);
});
test('changing an explicit proof argument invalidates earlier implicit selections',async()=>{
 const {editor}=setup(),p=base(),first=await editor.check('a.md',p);
 await editor.choose('a.md',p,p,first.checked,'a',2);
 // Even a change to another argument belongs to a new authored application.
 const edited={...p,request:{...p.request,proofs:['?','hp']}};
 assert.equal((await editor.check('a.md',edited)).checked.complete,false);
});
