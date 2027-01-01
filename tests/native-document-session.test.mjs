import test from 'node:test';
import assert from 'node:assert/strict';
import {nativeDocumentSession} from '../web/native-document-session.mjs';
const P={name:'P',kind:'given',type:'Prop'},h={name:'hp',kind:'assume',type:'P'},h2={...h,name:'hp2'};
const def=value=>({name:'n',kind:'define',type:'Nat',value});
const plan=name=>({name,imports:[],goal:'P',mode:'passage',request:{steps:[]}});
const response=bindings=>({schema:1,format:'leanduet.draft-discourse',
 candidates:bindings.filter(b=>b.kind==='assume').map(b=>b.name),obligations:[],complete:bindings.some(b=>b.kind==='assume'),
 values:bindings.filter(b=>b.kind==='define').map(b=>b.value)});
function setup(solve=async p=>response(p.bindings)){
 const s=nativeDocumentSession({environment:'env1',solve});
 s.setScope('root',{bindings:[P]});
 s.setScope('a',{parent:'root',bindings:[def('0')]});
 s.setScope('b',{parent:'a',bindings:[]});
 s.setScope('other',{parent:'root',bindings:[h]});
 for(const q of ['a','b','other'])s.setQuery(q,q,plan(q));
 return s;
}
test('adding a premise invalidates empty and nonempty candidate domains only in visible scopes',async()=>{
 const s=setup();
 assert.deepEqual((await s.read('a')).candidates,[]);
 await s.read('b');await s.read('other');
 s.setScope('a',{parent:'root',bindings:[def('0'),h]});
 assert.deepEqual((await s.read('a')).candidates,['hp']);
 assert.deepEqual((await s.read('b')).candidates,['hp']);
 await s.read('other');assert.equal(s.stats().started,5);
 s.setScope('a',{parent:'root',bindings:[def('0'),h,h2]});
 assert.deepEqual((await s.read('a')).candidates,['hp','hp2']);
 assert.equal(s.stats().started,6);
});
test('definition value edit, withdrawal and cold equivalence across nested scopes',async()=>{
 const s=setup();await s.read('a');await s.read('b');await s.read('other');
 for(const value of ['1','2','0']){
  s.setScope('a',{parent:'root',bindings:[def(value)]});
  const cold=setup();cold.setScope('a',{parent:'root',bindings:[def(value)]});
  for(const q of ['a','b','other'])assert.deepEqual(await s.read(q),await cold.read(q));
 }
 assert.equal(s.stats().started,9);
 s.setEnvironment('env2');await s.read('other');assert.equal(s.stats().started,10);
});
test('scope topology changes and shadowing cannot reuse old evidence',async()=>{
 const s=setup();await s.read('b');
 assert.throws(()=>s.setScope('a',{parent:'b',bindings:[]}));
 s.setScope('b',{parent:'other',bindings:[]});
 assert.deepEqual((await s.read('b')).candidates,['hp']);
 s.setScope('b',{parent:'other',bindings:[h]});
 await assert.rejects(s.read('b'),/shadowing/);
});
test('late response after edits or environment change is rejected even after undo',async()=>{
 let release;let calls=0;
 const s=setup(p=>{calls++;return new Promise(r=>{release=()=>r(response(p.bindings));});});
 const pending=s.read('a');const duplicate=s.read('a');await Promise.resolve();
 assert.equal(calls,1);
 s.setScope('a',{parent:'root',bindings:[def('1')]});
 s.setScope('a',{parent:'root',bindings:[def('0')]});
 release();await assert.rejects(pending,/Stale/);await assert.rejects(duplicate,/Stale/);
 const fresh=s.read('a');await Promise.resolve();release();await fresh;
 assert.equal(s.stats().started,2);
});
