import test from 'node:test';
import assert from 'node:assert/strict';
import {auditProofReadiness,captureDraftTarget,sameDraftTarget,projectDraftReadiness} from '../web/proof-readiness.mjs';
import {createDraftSession,draftProof} from '../web/natural-draft.mjs';
import {compileMathDocument} from '../web/document-compiler.mjs';
const n=(id,proofStatus,dependencies=[],extra={})=>({id,kind:'establish',proofStatus,dependencies,...extra});
const g=(nodes,goal='P')=>({goal,nodes});

test('open obligations block dependents but not an independent candidate',()=>{
 const report=auditProofReadiness(g([n('a','open'),n('b','depends-on-open',['a']),n('c','candidate',['b']),n('d','candidate')]));
 assert.deepEqual(report.obligations,[{id:'a',reason:'open-obligation',type:null,blockingCount:2}]);
 assert.deepEqual(report.entries.map(e=>e.state),['open','graph-blocked','graph-blocked','candidate-unverified']);
 assert.equal(report.verification,'not-run');
});
test('unselected alternatives and constraint edges are not proof dependencies',()=>{
 const report=auditProofReadiness(g([n('a','open'),n('b','candidate',[],{constraintRefs:['a'],alternatives:[{dependencies:['a']}]})]));
 assert.equal(report.entries[1].state,'candidate-unverified');
});
test('nested inherited context cannot erase a parent obligation',()=>{
 const child=g([n('a',undefined,[],{kind:'context'}),n('inner','depends-on-open',['a'])]);
 const report=auditProofReadiness(g([n('a','open'),n('parent','open',['inner'],{subgoals:[{resultId:'inner',graph:child}]})]));
 assert.deepEqual(report.obligations.map(e=>e.id),['a']);
 assert.deepEqual(report.entries.find(e=>e.id==='parent').blockingIds,['a']);
 assert.deepEqual(report.duplicateIds,[]);
});
test('unlocated open bindings and missing references are exposed',()=>{
 const report=auditProofReadiness(g([n('a','depends-on-open',['external'])]));
 assert.equal(report.obligations[0].reason,'unlocated-open-dependency');
 assert.deepEqual(report.missingDependencies,[{id:'a',dependency:'external'}]);
});
test('target contract ignores proof edits but catches context or goal changes',()=>{
 const context={id:'context:0',kind:'context',name:'P',type:'Prop'};
 const a=captureDraftTarget(g([context,n('a','open')]));
 assert.ok(sameDraftTarget(a,captureDraftTarget(g([context,n('a','candidate')]))));
 assert.ok(!sameDraftTarget(a,captureDraftTarget(g([context],'Q'))));
 assert.ok(!sameDraftTarget(a,captureDraftTarget(g([{...context,type:'Type'}]))));
 assert.ok(!sameDraftTarget(captureDraftTarget(g([],null)),captureDraftTarget(g([],null))));
});
test('real editor draft exposes readiness while retaining native verification boundary',()=>{
 const session=createDraftSession();
 const r=session.evaluate('建立 hp : $P$\n$P$ | hp',['P'],new Map([['P','Prop']]),{goal:'P'});
 const p=projectDraftReadiness(r);
 assert.equal(p.readiness.verification,'not-run');
 assert.ok(p.readiness.obligations.length);
 assert.equal(p.targetContract.goal,'P');
 const cold=draftProof('建立 hp : $P$\n$P$ | hp',['P'],new Map([['P','Prop']]),{goal:'P'});
 assert.deepEqual(p,projectDraftReadiness(cold));
 assert.equal(r.leanVerification,'not-run');
});

test('document keeps readiness for an incomplete named proof rather than discarding the graph',()=>{
 const source=['**定理** Notebook.open','给定 P：$Prop$。','证明目标：$P$。','**证明**','$P$'].join('\n');
 const r=compileMathDocument(source);
 assert.equal(r.readyToLoad,false);
 assert.equal(r.readiness.verification,'not-run');
 assert.ok(r.readiness.obligations.length);
 assert.equal(r.targetContract.goal,'P');
});
