import test from 'node:test';
import assert from 'node:assert/strict';
import {validateOpenObligations,validateOpenApplication,resolveDraftObligation,planOpenApplicationSubstitution} from '../web/contextual-obligations.mjs';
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

const certificate={mode:'same-environment-fresh-context',checked:true,shapePreserved:true,encodingPreserved:true,typeDefEq:true,freshContextChecked:true};
const targetOf=context=>({schema:1,format:'leanduet.kernel-judgment',path:'root',declaration:[],universes:[],
 judgment:{kind:'proof',context,term:['const',name('True.intro'),[]],type:['const',name('True'),[]],formula:null,roundTrip:certificate}});
test('open context transport keeps hole creation identity and substitutes dependent expected types simultaneously',()=>{
 const targetContext=[{...context[0],slot:3},{...context[1],slot:4,type:['local',3]}];
 const b={...obligation,id:'b',index:2,proofIndex:1,typeStatus:'unresolved',type:null,choices:[],partialType:['app',['const',name('R'),[]],['hole','a']],requires:['a']};
 const app={...application,holes:['a','b'],term:['app',['app',['local',0],['hole','a']],['hole','b']]};
 const assignments=[{from:1,term:['local',4]},{from:0,term:['local',3]}];
 const plan=planOpenApplicationSubstitution(app,[obligation,b],targetOf(targetContext),assignments);
 assert.equal(plan.status,'requires-native-check');
 assert.deepEqual(plan.term,['app',['app',['local',3],['hole','a']],['hole','b']]);
 assert.deepEqual(plan.occurrences[0].creationContext,context);
 assert.deepEqual(plan.occurrences[0].expectedType,['local',3]);
 assert.deepEqual(plan.occurrences[1].expectedType,b.partialType);
 assert.deepEqual(plan.occurrences[1].requires,['a']);
 assert.deepEqual(plan.occurrences[1].substitution,assignments.slice().reverse());
 assert.deepEqual(app.term,['app',['app',['local',0],['hole','a']],['hole','b']]);
 assert.throws(()=>planOpenApplicationSubstitution(app,[obligation,b],targetOf(targetContext),assignments.slice(1)));
 assert.throws(()=>planOpenApplicationSubstitution(app,[obligation,b],targetOf(targetContext),[{from:0,term:['bound',0]},assignments[0]]));
});
test('open context transport neither captures a binder nor treats anonymous unknowns as named holes',()=>{
 const binder=['lambda',name('x'),'explicit',prop,['bound',0]];
 const app={...application,term:['lambda',name('x'),'explicit',['local',0],['app',['local',1],['hole','a']]]};
 const plan=planOpenApplicationSubstitution(app,[obligation],targetOf(context),[{from:0,term:['local',0]},{from:1,term:binder}]);
 assert.deepEqual(plan.term[4][1],binder);
 assert.throws(()=>planOpenApplicationSubstitution({...application,type:['sort',['unresolved']]},[obligation],targetOf(context),obligation.substitution));
});
