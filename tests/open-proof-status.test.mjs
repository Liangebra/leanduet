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
