import test from 'node:test';
import assert from 'node:assert/strict';
import {compileNaturalDraft} from '../web/natural-draft.mjs';

test('a child goal that uses an open premise is marked depends-on-open',()=>{
 const input=[
  'split conjunction',
  '  first goal',
  '    $P$ | hp',
  '  second goal',
  '    $Q$ | hq'
 ].join('\n');
 const context=new Map([['hp','P'],['hq','Q']]);
 const result=compileNaturalDraft(input,[...context.keys()],context,{
  goal:'P ∧ Q',openBindings:['hp']
 });
 assert.equal(result.complete,true,'a structurally rendered candidate may still depend on an open premise');
 const operation=result.graph.nodes.find(node=>node.kind==='and-intro');
 assert.equal(operation.proofStatus,'depends-on-open');
 assert.deepEqual(operation.subgoals.map(subgoal=>subgoal.status),['depends-on-open','complete']);
 assert.equal(result.rows[0].resolutionStatus,'depends-on-open');
 assert.ok(operation.subgoals[0].dependencies.includes('context:0'));
});

test('a direct exact-search hole stays an open obligation rather than a dependency',()=>{
 const input=[
  'split conjunction',
  '  first goal',
  '    $P$',
  '  second goal',
  '    $Q$ | hq'
 ].join('\n');
 const result=compileNaturalDraft(input,['hq'],new Map([['hq','Q']]),{goal:'P ∧ Q'});
 assert.equal(result.complete,true);
 const operation=result.graph.nodes.find(node=>node.kind==='and-intro');
 assert.equal(operation.proofStatus,'open');
 assert.deepEqual(operation.subgoals.map(subgoal=>subgoal.status),['open-obligation','complete']);
});

test('case branches preserve nested dependencies on an open premise',()=>{
 const input=[
  'case split h, establish hR : $P ∧ Q$',
  '  left case hp',
  '    split conjunction',
  '      first goal',
  '        $P$ | hP',
  '      second goal',
  '        $Q$ | hQ',
  '  right case hq',
  '    split conjunction',
  '      first goal',
  '        $P$ | hP',
  '      second goal',
  '        $Q$ | hQ'
 ].join('\n');
 const context=new Map([['h','P ∨ P'],['hP','P'],['hQ','Q']]);
 const result=compileNaturalDraft(input,[...context.keys()],context,{
  goal:'P ∧ Q',openBindings:['hP']
 });
 assert.equal(result.complete,true,'the case result remains a structural candidate');
 const cases=result.rows.find(row=>row.kind==='cases');
 assert.equal(cases.proofStatus,'depends-on-open');
 assert.deepEqual(cases.branches.map(branch=>branch.status),['depends-on-open','depends-on-open']);
 assert.equal(result.rows.filter(row=>row.kind==='and-intro').length,2);
 assert.ok(result.rows.filter(row=>row.kind==='and-intro').every(row=>row.proofStatus==='depends-on-open'));
});

test('a branch assumption with a parent open name resolves to its own identity',()=>{
 const input=[
  'cases k, establish qResult : $Q$',
  '  left case openP',
  '    $Q$ | openP',
  '  right case hq',
  '    $Q$ | hq'
 ].join('\n');
 const context=new Map([['openP','P'],['k','Q ∨ Q']]);
 const result=compileNaturalDraft(input,[...context.keys()],context,{
  goal:'Q',openBindings:['openP']
 });
 assert.equal(result.complete,true);
 const cases=result.rows.find(row=>row.kind==='cases');
 assert.equal(cases.proofStatus,'candidate');
 assert.deepEqual(cases.branches.map(branch=>branch.status),['complete','complete']);
});

test('a child assumption shadowing an open parent name is not an open dependency',()=>{
 const input=[
  'classical reductio hnot',
  '  contradiction',
  '    $False$ | hnot hp'
 ].join('\n');
 const context=new Map([['hnot','Q'],['hp','P']]);
 const result=compileNaturalDraft(input,[...context.keys()],context,{
  goal:'P',openBindings:['hnot']
 });
 assert.equal(result.complete,true);
 const operation=result.rows.find(row=>row.kind==='classical-reductio');
 assert.equal(operation.proofStatus,'candidate');
 assert.equal(operation.subgoals[0].status,'complete');
});

test('a universal variable may shadow an open parent name without inheriting its status',()=>{
 const context=new Map([
  ['x','∀ t : Nat, R t'],
  ['h','∀ t : Nat, R t']
 ]);
 const input=[
  'take an element x satisfying $R(x)$',
  '$R(x)$ | h x'
 ].join('\n');
 const result=compileNaturalDraft(input,[...context.keys()],context,{
  goal:'∀ y : Nat, R y',openBindings:['x']
 });
 assert.equal(result.complete,true,JSON.stringify(result.rows,null,2));
 assert.equal(result.rows[0].step.kind,'introduce');
 assert.equal(result.rows[1].proofStatus,'candidate');
 assert.deepEqual(result.rows[1].dependencies,[]);
});

test('same display names in sibling branches keep separate object identities',()=>{
 const facts=new Map([
  ['P','Prop'],['Q','Prop'],['R','Prop'],['h','P ∨ Q'],
  ['f','P → R'],['g','Q → R']
 ]);
 const input=[
  'cases h, establish common : $R$',
  '  left case hx',
  '    $R$ | f hx',
  '  right case hx',
  '    $R$ | g hx',
  '$R$ | common'
 ].join('\n');
 const result=compileNaturalDraft(input,[...facts.keys()],facts,{goal:'R'});
 assert.equal(result.complete,true,JSON.stringify(result));
 const row=result.rows.find(item=>item.kind==='cases');
 assert.ok(row);
 const [left,right]=row.branches;
 assert.equal(left.name,right.name);
 assert.notEqual(left.id,right.id);
 assert.notEqual(left.bindingId,right.bindingId);
 const leftBinding=left.graph.nodes.find(node=>node.id===left.bindingId);
 const rightBinding=right.graph.nodes.find(node=>node.id===right.bindingId);
 assert.equal(leftBinding.type,'P');
 assert.equal(rightBinding.type,'Q');
});
