import test from 'node:test';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {compileMathDocument} from '../web/document-compiler.mjs';

const direct='**定理** 设 $P,Q$ 为命题，已知 $P$ 和 $P\\to Q$。则 $Q$ 成立。\n\n**证明** 由 $P$ 与 $P\\to Q$ 得 $Q$。';
const cases='**定理** 设 \\(P,Q,R\\) 为命题，已知 \\(P\\lor Q\\)、\\(P\\implies R\\) 和 \\(Q\\implies R\\)。则 \\(R\\) 成立。\n\n**证明** 由析取命题分两种情形。若 \\(P\\) 成立，由 \\(P\\implies R\\) 得 \\(R\\)。若 \\(Q\\) 成立，由 \\(Q\\implies R\\) 同样得 \\(R\\)。故无论哪种情形，\\(R\\) 均成立。';

test('ordinary explicit inference is translated through the existing proof graph without a model',()=>{
 const result=compileMathDocument(direct);
 assert.equal(result.readyToLoad,true,result.screening.reason);
 assert.equal(result.origin,'deterministic');
 assert.match(result.candidateSource,/exact duet_h2 duet_h1/);
 assert.equal(result.verification.status,'not_checked');
 assert.ok(result.semanticGraph.nodes.length);
 for(const step of result.steps)assert.equal(Buffer.from(result.candidateSource).subarray(step.leanRange.startByte,step.leanRange.endByte).toString(),step.leanExcerpt);
});
test('disjunction prose uses distinct branch identities in existing graph',()=>{
 const result=compileMathDocument(cases);
 assert.equal(result.readyToLoad,true,result.screening.reason);
 const split=result.semanticGraph.nodes.find(n=>n.kind==='cases');
 assert.ok(split);
 assert.notEqual(split.branches[0].binding.id,split.branches[1].binding.id);
 assert.match(result.candidateSource,/cases duet_h1 with/);
 assert.equal(compileMathDocument(cases.replaceAll('P','A').replaceAll('Q','B').replaceAll('R','C')).readyToLoad,true);
});
test('unknown, changed or ambiguous statements never silently fall back to AI or search',()=>{
 for(const source of [direct+' 隐含条件。',direct.replace('得 $Q$','得 $P$'),direct.replace('已知 $P$','已知 $P$、$P$'),cases.replace('若 \\(Q\\) 成立','若 \\(P\\) 成立')]){
  const r=compileMathDocument(source);
  assert.equal(r.readyToLoad,false,source);
  assert.equal(r.candidateSource,'');
  assert.ok(r.unresolved.length);
 }
});

test('a dependent witness can be used only after its source is opened',()=>{
 const source=readFileSync(new URL('../research/tychonoff/CoverContradiction.md',import.meta.url),'utf8');
 const result=compileMathDocument(source);
 assert.equal(result.readyToLoad,true,result.screening.reason);
 assert.match(result.candidateSource,/rcases duet_exists_U with ⟨U, hU⟩/);
 assert.match(result.candidateSource,/change \(Set \(X i\)\) at U/);
 for(const changed of [
  source.replace('由 hi 取 U','由 cover 取 U'),
  source.replace('avoid i U hc','avoid j U hc'),
  source.replace(' | hn hx',' | ?'),
 ]){
  const invalid=compileMathDocument(changed);
  assert.equal(invalid.readyToLoad,false,invalid.candidateSource);
 }
});

test('generic imports and instance binders preserve explicit native declaration citations',()=>{
 const source=[
  '依赖 Mathlib.Data.Set.Basic。','依赖 Mathlib.Data.Set.Finite.Basic。',
  '**定理** inhabited_nonempty','给定 T：$Type$。','实例 inst：$Inhabited T$。',
  '证明目标：$Nonempty T$。','**证明**',
  '建立 a：$T$ | default。','结论：$Nonempty(T)$ | Nonempty.intro using a。',
 ].join('\n');
 const result=compileMathDocument(source);
 assert.equal(result.readyToLoad,true,result.screening.reason);
 assert.match(result.candidateSource,/import Mathlib.Data.Set.Basic\nimport Mathlib.Data.Set.Finite.Basic/);
 assert.match(result.candidateSource,/\[inst : \(Inhabited T\)\]/);
 assert.match(result.candidateSource,/exact Nonempty.intro a/);
});
