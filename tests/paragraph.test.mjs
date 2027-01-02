import {test} from 'node:test';
import assert from 'node:assert/strict';
import {nativeDocumentPlan,meanFormula} from '../web/document-compiler.mjs';
import {parseRuleIntentCandidates as read} from '../web/rule-intent.mjs';
import {describeClaim} from '../web/expression-realizations.mjs';
import {readCitation} from '../web/gf-citations.mjs';

test('a reviewed concept remains an exact declaration even under local shadowing',()=>{
 const text='**定义** held\n给定 X：$Type$。\n定义类型：$Type$。\n定义值：$《集合》 X$。';
 assert.equal(nativeDocumentPlan(text).plans[0].value,'(_root_.Set X)');
 assert.throws(()=>nativeDocumentPlan(text.replace('集合','未知集合')));
 assert.equal(nativeDocumentPlan(text.replace('集合','Q1514741')).plans[0].value,'(_root_.Set X)');
});
test('Mean Nat binders use the document expression path and leave proof obligations open',()=>{
 const value='for every natural number n: n = n';
 const text='**定义** reflexiveClaim\n定义类型：$Prop$。\n定义值：$'+value+'$。';
 assert.equal(nativeDocumentPlan(text).plans[0].value,meanFormula(value));
 assert.throws(()=>meanFormula('for every natural number n: '+value));
});
test('controlled Chinese keeps ambiguous projections and omitted premises',()=>{
 assert.deepEqual(readCitation(null,'zh','取 h 的一项。',read).rules,['And.left','And.right']);
 assert.deepEqual(read('由 h 可得其第一项。').rules,['And.left']);
 assert.deepEqual(read('利用连续映射保持紧致性。').required,['?','?']);
});
test('display follows the native predicate and composition order',()=>{
 const c=name=>['const',name.split('.').reduce((p,x)=>[p,'str',x],[]),[]];
 const image=['app',['app',c('Set.image'),['local',1]],['local',0]];
 const j={context:[{display:'K',slot:0},{display:'f',slot:1}],type:['app',c('IsCompact'),image],typeDisplay:'fallback'};
 assert.equal(describeClaim(j),'f(K) 为紧集');
 j.type[1]=c('Custom.IsCompact');
 assert.equal(describeClaim(j),'fallback');
});
