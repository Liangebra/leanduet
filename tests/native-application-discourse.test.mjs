import test from 'node:test';
import assert from 'node:assert/strict';
import {nativeDraftPlan} from '../web/document-compiler.mjs';
import {parseDiscoursePassage} from '../web/math-discourse.mjs';

test('native proof sentences share Lean application syntax with their statement',()=>{
 const source=String.raw`**定理** nativeApplication
给定 f：$Nat → Prop$。
假设 h：$f 0$。
假设 k：$f 1$。
证明目标：$(f 0 \land f 1) \land f 0$。

**证明**
由 $f 0$ 且 $f 1$，得 $f 0 \land f 1$。
由上述结论且 $f 0$，得 $(f 0 \land f 1) \land f 0$。`;
 const plan=nativeDraftPlan(source);
 assert.ok(plan);
 assert.equal(plan.mode,'passage');
 assert.deepEqual(plan.request.steps[0].premises.map(x=>x.text),plan.bindings.slice(1).map(x=>x.type));
 assert.deepEqual(plan.request.steps[1].premises[0],{kind:'previous-conclusion'});
 assert.equal(plan.request.steps[1].conclusion,plan.goal);
 assert.equal(nativeDraftPlan(source.replace('且 $f 1$','或 $f 1$')),null);
});

test('presentation math discourse does not silently admit Lean juxtaposition',()=>{
 assert.throws(()=>parseDiscoursePassage('由 $f 0$，得 $f 0$。'));
 assert.equal(parseDiscoursePassage('由 $f(0)$，得 $f(0)$。').steps[0].conclusion.lean,'(f 0)');
});
