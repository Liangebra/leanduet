import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {compileNaturalDraft} from '../web/natural-draft.mjs';

const cases=JSON.parse(readFileSync(new URL('./fixtures/real-math-cases.json',import.meta.url),'utf8'));
const mathlibCases=JSON.parse(readFileSync(new URL('./fixtures/mathlib-cases.json',import.meta.url),'utf8'));

test('aligned real-math fixtures preserve set operations and proof structure',()=>{
 assert.equal(cases.length,2);
 for(const example of cases){
  const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
  assert.equal(result.complete,true,example.id);
  assert.equal(result.rows.at(-1).type,example.expectedLastType,example.id);
  assert.deepEqual(result.steps.map(step=>step.kind),example.expectedStepKinds,example.id);
  assert.ok(result.term.includes(example.focusCandidate),example.id);
  assert.ok(result.rows.every(row=>row.proofStatus==='candidate'),example.id);
  assert.equal(result.rows.at(-1).proofStatus,'candidate','structural candidacy is not a Lean verification result');
 }
});

test('compact image preserves an explicitly named Mathlib rule and premises',()=>{
 const facts=new Map([['hs','IsCompact s'],['hf','Continuous f']]);
 const input=String.raw`因此 $IsCompact (f '' s)$，由紧集的连续像，使用 hs 和 hf`;
 const result=compileNaturalDraft(input,['f','s','hs','hf'],facts,{goal:"IsCompact (f '' s)"});
 assert.equal(result.complete,true);
 assert.equal(result.rows.at(-1).proofStatus,'candidate');
 assert.match(result.term,/IsCompact\.image hs hf/);
 assert.throws(()=>compileNaturalDraft(input,['f','s','hs'],new Map([['hs','IsCompact s']]),{goal:"IsCompact (f '' s)"}),
  'continuity is a required premise; the draft must not invent or omit hf');
});

test('Mathlib corpus seed matches the existing structural candidate',()=>{
 for(const id of ['compact-image-continuous','subgroup-multiplication-closure','linear-map-additivity','continuous-function-composition','submodule-addition-closure'])
  assert.ok(mathlibCases.some(example=>example.id===id),`missing Mathlib fixture: ${id}`);
 for(const example of mathlibCases){
  const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
  assert.equal(result.complete,true,example.id);
  assert.deepEqual(result.steps.map(step=>({kind:step.kind,claim:step.type,application:step.application})),example.expectedStructure,example.id);
  assert.equal(result.rows.at(-1).proofStatus,'candidate',example.id);
  assert.match(example.alignmentStatus,/draft correspondence/);
 }
});

test('continuous composition keeps its named Mathlib rule and both hypotheses',()=>{
 const example=mathlibCases.find(value=>value.id==='continuous-function-composition');
 const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
 assert.equal(result.complete,true);
 assert.deepEqual(result.steps.map(step=>({kind:step.kind,claim:step.type,application:step.application})),example.expectedStructure);
 assert.match(result.term,/Continuous\.comp hg hf/);
 assert.equal(result.semanticFidelity,'not-assessed');
});

test('the subgroup fixture keeps its cited rule and both membership premises',()=>{
 const example=mathlibCases.find(value=>value.id==='subgroup-multiplication-closure');
 const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
 assert.equal(result.complete,true);
 assert.deepEqual(result.steps.map(step=>step.application),['Subgroup.mul_mem H hx hy']);
 const node=result.graph.nodes.find(value=>value.kind==='conclude');
 assert.ok(node.formula.refs.includes('context:1'),'the conclusion depends on the subgroup object');
 assert.ok(node.dependencies.includes('context:4'),'the proof cites the first membership fact');
 assert.ok(node.dependencies.includes('context:5'),'the proof cites the second membership fact');
 assert.match(example.alignmentStatus,/explicit rule and premises are checked/);
});

test('compact-image local lemma returns only its stated proposition',()=>{
 const example=mathlibCases[0];
 const result=compileNaturalDraft(example.localLemmaDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
 assert.equal(result.complete,true);
 assert.deepEqual(result.steps.map(step=>step.kind),['local-lemma','conclude']);
 assert.equal(result.steps[0].subgoals[0].goal,'(IsCompact (f \'\' s))');
 assert.match(result.term,/have himage : \(IsCompact \(f '' s\)\) := by[\s\S]*exact IsCompact\.image hs hf[\s\S]*exact himage/);
 assert.equal(result.rows[0].proofStatus,'candidate');
 assert.equal(result.rows.at(-1).proofStatus,'candidate');
});


test('submodule addition cites the selected same-typed premise by identity',()=>{
 const example=mathlibCases.find(value=>value.id==='submodule-addition-closure');
 const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
 assert.equal(result.complete,true);
 assert.deepEqual(result.steps.map(step=>({kind:step.kind,claim:step.type,application:step.application})),example.expectedStructure);
 assert.equal(result.rows.at(-1).proofStatus,'candidate');
 const node=result.graph.nodes.find(value=>value.kind==='conclude');
 assert.ok(node.dependencies.includes('context:2'),'the proof uses the submodule object S');
 assert.ok(node.dependencies.includes('context:6'),'the proof cites h2 by identity');
 assert.ok(node.dependencies.includes('context:7'),'the proof cites hy by identity');
 assert.ok(!node.dependencies.includes('context:5'),'the same-typed but unused h1 is not a proof dependency');
 assert.match(example.alignmentStatus,/same-typed premise identity/);
});

test('proof alignment maps explicit narrative and Lean source spans without guessing premise identity',()=>{
 const example=mathlibCases.find(value=>value.id==='submodule-addition-closure');
 const alignment=example.proofAlignment;
 assert.equal(alignment.status,'candidate-needs-human-review');
 assert.equal(alignment.claim,example.goal);
 const narrative=example[alignment.naturalSource.field];
 assert.equal(narrative.slice(...alignment.naturalSource.range),narrative);
 assert.match(narrative,/\bh2\b/);
 assert.doesNotMatch(example.naturalProof,/\bh2\b/,'the general prose does not uniquely select h2');
 const source=readFileSync(new URL('./mathlib/ProofRefactorCounterexamples.lean',import.meta.url),'utf8');
 assert.equal(source.slice(...alignment.leanSource.range),alignment.leanSource.term);
 const declarationStart=source.indexOf(`theorem ${alignment.leanSource.declaration}`);
 assert.notEqual(declarationStart,-1);
 const followingDeclaration=source.indexOf('\ntheorem ',declarationStart+1);
 const declaration=source.slice(declarationStart,followingDeclaration<0?source.length:followingDeclaration);
 const localStart=alignment.leanSource.range[0]-declarationStart;
 assert.equal(declaration.slice(localStart,localStart+alignment.leanSource.term.length),alignment.leanSource.term);
 assert.equal(declaration.indexOf(alignment.leanSource.term,localStart+1),-1,'selected subterm is unique in the named declaration');
 assert.equal(alignment.invokedDeclaration,'Submodule.add_mem');
 assert.deepEqual(alignment.explicitPremises,['h2','hy']);
 assert.deepEqual(alignment.claimObjects,['S','x','y']);
 assert.deepEqual(alignment.expectedContextClosure,example.expectedContextClosure);
 const result=compileNaturalDraft(example.naturalDraft,example.scope,new Map(Object.entries(example.context)),{goal:example.goal});
 const node=result.graph.nodes.find(value=>value.kind==='conclude');
 const directNames=node.dependencies.map(id=>Number(id.split(':')[1])).filter(Number.isInteger).map(index=>example.scope[index]);
 assert.deepEqual(directNames.sort(),alignment.directDependencies.slice().sort());
 assert.ok(!directNames.includes('h1'),'same-typed alternative is not an occurrence dependency');
 assert.equal(result.steps.at(-1).application,'Submodule.add_mem S h2 hy');
});
