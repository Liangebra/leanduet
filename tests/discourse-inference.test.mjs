import test from 'node:test';
import assert from 'node:assert/strict';
import {parseDiscourseInference,parseDiscoursePassage,parseObjectConstructionRequest} from '../web/math-discourse.mjs';

test('one clause grammar builds typed proposition requests without theorem names',()=>{
 const source='由 $s$ 为紧集且 $t$ 为紧集，得 $s \\cup t$ 为紧集。';
 const p=parseDiscourseInference(source);
 assert.equal(p.language,'zh');
 assert.deepEqual(p.premises.map(a=>a.lean),['IsCompact (s)','IsCompact (t)']);
 assert.match(p.conclusion.lean,/^IsCompact \(/);
 assert.match(p.conclusion.lean,/∪/);
 for(const a of [...p.premises,p.conclusion]){
  assert.equal(source.slice(a.sourceRange.start,a.sourceRange.end),a.source);
 }
 assert.ok(!JSON.stringify(p).includes('IsCompact.union'));
});
test('reuse the same predicate in a different relation and English realization',()=>{
 const a=parseDiscourseInference('由 $s$ 为紧集且 $t$ 为闭集，得 $s \\cap t$ 为紧集。');
 assert.equal(a.premises[1].lean,'IsClosed (t)');
 const b=parseDiscourseInference('Since $s$ is compact and $t$ is compact, therefore $s \\cup t$ is compact.');
 assert.deepEqual(b.premises.map(x=>x.lean),a.premises.map((x,i)=>i===1?'IsCompact (t)':x.lean));
 const c=parseDiscourseInference('由 $a=b$ 且 $b=c$，可知 $a=c$。');
 assert.equal(c.premises.length,2);
 assert.ok(c.premises.every(x=>x.kind==='formula'));
});
test('unknown modifiers and incomplete syntax cannot be dropped',()=>{
 for(const s of [
  '由 $s$ 不是紧集且 $t$ 为紧集，得 $s \\cup t$ 为紧集。',
  '由 $s$ 为紧集且 $t$ 为紧集，得 $s \\cup t$ 不一定为紧集。',
  '由 $s$ 为紧集，得 $t$ 为紧集且 $u$ 为紧集。',
  '由 $s$ 为未知对象，得 $t$ 为紧集。',
  '由 $s$ 为紧集或 $t$ 为紧集，得 $s \\cup t$ 为紧集。'
 ])assert.throws(()=>parseDiscourseInference(s),s);
});

test('preceding conclusion is a source-ranged reference, not a new fact',()=>{
 const source='由 $s$ 为紧集且 $t$ 为紧集，得 $s ∪ t$ 为紧集。由上述结论且 $u$ 为闭集，得 $(s ∪ t) ∩ u$ 为紧集。';
 const p=parseDiscoursePassage(source);
 assert.equal(p.steps.length,2);
 const ref=p.steps[1].premises[0];
 assert.equal(ref.kind,'previous-conclusion');
 assert.equal(ref.lean,p.steps[0].conclusion.lean);
 assert.deepEqual(ref.antecedent,p.steps[0].conclusion.sourceRange);
 assert.equal(source.slice(ref.sourceRange.start,ref.sourceRange.end),ref.source);
 assert.throws(()=>parseDiscoursePassage('由上述结论，得 $P$。'),/Unresolved/);
});

test('index realization supplies objects but does not invent a validity predicate',()=>{
 assert.deepEqual(parseObjectConstructionRequest('取 $xs[i]$：$Nat$。'),{rule:'GetElem.getElem',expected:'Nat',objects:['xs','i'],proofs:[]});
 assert.deepEqual(parseObjectConstructionRequest('Fin.mk | Fin n | i | ?'),{rule:'Fin.mk',expected:'Fin n',objects:['i'],proofs:['?']});
 assert.throws(()=>parseObjectConstructionRequest('取 $xs[i]$，且假设下标合法。'));
});
