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
 assert.ok(result.nodes.some(node=>node.acts.some(act=>act.kind==='witness_construction'&&act.marker==='选取'&&act.interpretations.includes('introduce_object'))));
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
 assert.ok(acts.some(act=>act.kind==='ambiguous_setup'&&act.interpretations.includes('introduce_object')&&act.interpretations.includes('assume_proposition')));
 assert.ok(acts.some(act=>act.kind==='theorem_reference'&&act.query==='Alexander 子基定理'));
 assert.ok(acts.some(act=>act.kind==='goal_reduction'));
 assert.ok(acts.some(act=>act.kind==='finite_intersection_property'));
 assert.ok(result.nodes[0].formulas.some(formula=>formula.status==='expression_candidate'));
 assert.equal(result.summary.leanChecked,0);
});

test('“设 a family of compact spaces” is an object introduction, not a bare proposition assumption',()=>{
 const source='设 $\\{X_i\\}_{i\\in I}$ 为一族紧空间。';
 const act=analyzeMathDocument(source).nodes[0].acts.find(item=>item.marker==='设');
 assert.equal(act.kind,'introduce_object');
 assert.equal(act.subjectCandidate,'$\\{X_i\\}_{i\\in I}$');
 assert.equal(act.conditionText,'一族紧空间');
});

test('explicit truth wording identifies a proposition assumption while bare “设” stays ambiguous',()=>{
 const proposition=analyzeMathDocument('设 $P$ 成立。').nodes[0].acts[0];
 assert.equal(proposition.kind,'assume_proposition');
 const bare=analyzeMathDocument('设 $x$。').nodes[0].acts[0];
 assert.equal(bare.kind,'ambiguous_setup');
 assert.deepEqual(bare.interpretations,['introduce_object','assume_proposition']);
});

test('coordinated indexed-family setup keeps separate object candidates and local clauses',()=>{
 const source='设 \\(I\\) 为任意指标集，\\((X_i)_{i\\in I}\\) 是一族紧拓扑空间。';
 const acts=analyzeMathDocument(source).nodes[0].acts;
 const indexSet=acts.find(act=>act.marker==='设');
 const family=acts.find(act=>act.kind==='object_description_candidate');
 assert.equal(indexSet.subjectCandidate,'\\(I\\)');
 assert.equal(indexSet.conditionText,'任意指标集');
 assert.equal(family.subjectCandidate,'\\((X_i)_{i\\in I}\\)');
 assert.equal(family.conditionText,'一族紧拓扑空间');
 assert.deepEqual(family.interpretations,['new_object','type_ascription','property_assertion']);
});

test('existence wording and witness construction retain distinct unresolved obligations',()=>{
 const source='存在某个元素 $x$ 使得 $P(x)$。可取 $x$ 为所求见证。';
 const acts=analyzeMathDocument(source).nodes.flatMap(node=>node.acts);
 const existence=acts.find(act=>act.kind==='existence_claim');
 const construction=acts.find(act=>act.kind==='witness_construction');
 assert.equal(source.slice(existence.sourceRange.start,existence.sourceRange.end),'存在某个');
 assert.deepEqual(construction.interpretations,['introduce_object','construct_witness']);
 assert.ok(analyzeMathDocument(source).nodes.some(node=>node.obligations.includes('恢复存在对象的定义域、性质及见证依赖')));
 assert.equal(analyzeMathDocument(source).summary.formalized,0);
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

test('standalone inline display math and fenced code retain evidence spans',()=>{
 const source='$$P \\to Q$$\n\n```lean\nhave h : P := hp\n```\n\n因此 $Q$。';
 const result=analyzeMathDocument(source);
 assert.equal(result.nodes[0].formulas[0].latex,'P \\to Q');
 const code=result.nodes.find(node=>node.kind==='code');
 assert.ok(code);
 assert.equal(code.text,source.slice(code.sourceRange.start,code.sourceRange.end));
 assert.match(code.text,/have h : P/);
 assert.equal(code.formulas.length,0);
 assert.ok(code.obligations.length);
 assert.ok(result.nodes.at(-1).text.includes('因此'));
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
 assert.equal(selection.acts.some(act=>act.kind==='witness_construction'),false);
});
