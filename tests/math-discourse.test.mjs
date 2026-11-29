import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {analyzeMathDocument} from '../web/math-discourse.mjs';

test('ordinary Tychonoff prose yields source-ranged, explicitly unresolved discourse candidates',()=>{
 const source=readFileSync(new URL('../research/tychonoff/TychonoffAlexander.md',import.meta.url),'utf8');
 const result=analyzeMathDocument(source);
 assert.equal(result.source,source);
 assert.equal(result.format,'leanduet.math-discourse-candidates');
 assert.equal(result.summary.formalized,0);
 assert.equal(result.summary.leanChecked,0);
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='goal_reduction'&&act.marker==='只需证明')));
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='finite_intersection_property')));
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='choice_principle')));
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='contradiction')));
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='arbitrary_case'&&act.marker==='任取')));
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='introduce_object'&&act.marker==='选取')));
 const reference=result.nodes.flatMap(node=>node.acts).find(act=>act.kind==='theorem_reference'&&act.query==='Alexander 子基定理');
 assert.ok(reference);
 assert.equal(source.slice(reference.sourceRange.start,reference.sourceRange.end),reference.marker);
 for(const node of result.nodes){
  assert.equal(source.slice(node.sourceRange.start,node.sourceRange.end),node.text);
  for(const formula of node.formulas){
   const formulaSource=source.slice(formula.sourceRange.start,formula.sourceRange.end);
   if(node.kind==='display-math')assert.equal(formulaSource,formula.latex);
   else assert.equal(formulaSource.startsWith('$')||formulaSource.startsWith('\\('),true);
  }
 }
 assert.ok(result.summary.unresolvedObligations>0);
});

test('Chinese natural prose can contain several acts and a formula without entering a controlled grammar',()=>{
 const source='设 $x$ 满足 $P(x)$。由 Alexander 子基定理，只需证明该族具有有限交性质。';
 const result=analyzeMathDocument(source);
 const acts=result.nodes.flatMap(node=>node.acts);
 assert.ok(acts.some(act=>act.kind==='assume_proposition'));
 assert.ok(acts.some(act=>act.kind==='theorem_reference'&&act.query==='Alexander 子基定理'));
 assert.ok(acts.some(act=>act.kind==='goal_reduction'));
 assert.ok(acts.some(act=>act.kind==='finite_intersection_property'));
 assert.ok(result.nodes[0].formulas.some(formula=>formula.status==='expression_candidate'));
 assert.equal(result.summary.leanChecked,0);
});

test('display LaTeX blocks participate in the same source-ranged formula candidate layer',()=>{
 const source='## 命题\n\n$$\nP \\to Q\n$$';
 const node=analyzeMathDocument(source).nodes.find(item=>item.kind==='display-math');
 assert.ok(node);
 assert.equal(node.formulas.length,1);
 assert.equal(node.formulas[0].latex,'P \\to Q');
 assert.equal(node.formulas[0].status,'expression_candidate');
 assert.equal(source.slice(node.formulas[0].sourceRange.start,node.formulas[0].sourceRange.end),'P \\to Q');
 assert.equal(node.formalizationStatus,'not_generated');
});

test('surface cues do not invent roles for unmarked mathematics prose',()=>{
 const source='这个闭集族的总交非空。';
 const result=analyzeMathDocument(source);
 assert.equal(result.nodes.length,1);
 assert.deepEqual(result.nodes[0].acts,[]);
 assert.equal(result.nodes[0].text,source);
 assert.equal(result.nodes[0].formalizationStatus,'not_generated');
});

test('selection ranges survive bold markup and false-positive nominal uses are ignored',()=>{
 const source='**定理** 设 $x$。这与 $x$ 的选取满足 $P(x)$ 矛盾。';
 const result=analyzeMathDocument(source);
 const theorem=result.nodes[0].acts.find(act=>act.kind==='theorem_statement');
 assert.equal(source.slice(theorem.sourceRange.start,theorem.sourceRange.end),'定理');
 assert.equal(analyzeMathDocument('# A document title').nodes[0].label,'文档标题');
 const selection=result.nodes[1];
 assert.equal(selection.acts.some(act=>act.kind==='introduce_object'),false);
});
