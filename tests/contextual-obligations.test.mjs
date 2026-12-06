import test from 'node:test';
import assert from 'node:assert/strict';
import {validateOpenObligations,validateOpenApplication,resolveDraftObligation} from '../web/contextual-obligations.mjs';
const name=s=>[[],'str',s];
const prop=['sort',['zero']];
const context=[{slot:0,name:name('P'),display:'P',binder:'explicit',internal:false,type:prop,value:null},
 {slot:1,name:name('hp'),display:'hp',binder:'explicit',internal:false,type:['local',0],value:null}];
const obligation={schema:1,format:'leanduet.contextual-obligation',status:'open',id:'a',origin:'application-premise',
 index:1,proofIndex:0,display:'P',context,type:['local',0],partialType:['local',0],typeStatus:'determined',
 choices:[{kind:'local',slot:1,name:name('hp'),type:['local',0]}],requires:[],
 substitution:context.map(d=>({from:d.slot,term:['local',d.slot]}))};
const application={schema:1,format:'leanduet.open-application',status:'open',rule:name('f'),context,
 holes:['a'],term:['app',['const',name('f'),[]],['hole','a']],type:['local',0]};
test('a native hole remains linked to its actual occurrence',()=>{
 assert.equal(validateOpenApplication(application,[obligation]),application);
 for(const bad of [
  {...application,term:['const',name('f'),[]]},
  {...application,holes:[],term:['unresolved']},
  {...application,context:[]}
 ])assert.throws(()=>validateOpenApplication(bad,[obligation]));
 assert.throws(()=>validateOpenApplication({...application,holes:[],term:['local',1]},[]));
});
test('an open result cannot smuggle open syntax into its creation telescope',()=>{
 const badContext=[{...context[0],type:['sort',['unresolved']]}];
 assert.throws(()=>validateOpenApplication({...application,context:badContext,holes:[],term:['unresolved']},[]));
});
test('dependent obligation types become determined only when their open syntax is gone',()=>{
 const b={...obligation,id:'b',index:2,proofIndex:1,typeStatus:'unresolved',type:null,choices:[],partialType:['app',['const',name('R'),[]],['hole','a']],requires:['a']};
 assert.deepEqual(validateOpenObligations([obligation,b]),[obligation,b]);
 assert.throws(()=>validateOpenObligations([obligation,{...b,partialType:['local',0],requires:[]}]));
 assert.throws(()=>validateOpenObligations([obligation,{...b,requires:[]}]));
});
test('replay rejects a name that no longer uniquely identifies the chosen slot',()=>{
 const plan={mode:'application',request:{proofs:['?']}};
 assert.deepEqual(resolveDraftObligation(plan,[obligation],'a',1).request.proofs,['hp']);
 const ctx=[...context,{...context[1],slot:2}];
 const ambiguous={...obligation,context:ctx,substitution:ctx.map(d=>({from:d.slot,term:['local',d.slot]}))};
 assert.throws(()=>resolveDraftObligation(plan,[ambiguous],'a',1));
});
