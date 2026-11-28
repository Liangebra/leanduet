import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {compileNaturalDraft} from '../web/natural-draft.mjs';

const [example]=JSON.parse(readFileSync(new URL('./fixtures/mathlib-proof-operations.json',import.meta.url),'utf8'));

test('dependent Fin witness operation retains its chosen object and property subgoal',()=>{
 const result=compileNaturalDraft(example.naturalDraft,example.scope,
  new Map(Object.entries(example.context)),{goal:example.goal});
 assert.equal(result.complete,true,JSON.stringify(result.rows,null,2));
 assert.equal(result.completionKind,'structural-export-ready');
 assert.equal(result.leanVerification,'not-run');
 assert.equal(result.semanticFidelity,'not-assessed');
 assert.equal(result.steps.length,1);
 assert.equal(result.steps[0].kind,'exists-intro');
 assert.equal(result.steps[0].witness,example.expectedWitness);
 const operation=result.rows.find(row=>row.step?.kind==='exists-intro');
 assert.equal(operation.goalOperation.logic,'dependent-function');
 assert.equal(operation.goalOperation.subgoals[0].goal,example.expectedSubgoal);
 assert.equal(operation.subgoals[0].status,'complete');
 assert.equal(operation.proofStatus,'candidate');
 assert.match(result.term,/Exists\.intro|⟨x,/);
 assert.match(example.alignmentStatus,/structural candidate/);
});
