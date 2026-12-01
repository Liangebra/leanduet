import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {registerPack} from '../web/languages.mjs';
import {contextCandidates} from '../web/context-grammar.mjs';
import {renderSharedRuleCitation,parseSharedRuleCitation,citationFromOccurrence} from '../web/shared-rule-citation.mjs';
import {inferenceSchemas} from '../web/inference-schemas.mjs';

registerPack(JSON.parse(fs.readFileSync(new URL('../examples/language-ur.json',import.meta.url),'utf8')));
const examples=[
 {rule:'Eq.symm',premises:['hab'],goal:'b = a',facts:new Map([['hab','a = b']])},
 {rule:'Eq.trans',premises:['hab','hbc'],goal:'a = c',facts:new Map([['hab','a = b'],['hbc','b = c']])},
 {rule:'And.intro',premises:['hp','hq'],goal:'P ∧ Q',facts:new Map([['hp','P'],['hq','Q']])},
 {rule:'And.left',premises:['h'],goal:'P',facts:new Map([['h','P ∧ Q']])},
 {rule:'And.right',premises:['h'],goal:'Q',facts:new Map([['h','P ∧ Q']])}
];
test('five declarations have one structural schema each',()=>{
 assert.equal(inferenceSchemas.length,5);
 for(const x of examples){
  const expected=[x.rule,...x.premises].join(' ');
  assert.ok(contextCandidates(x.goal,x.premises,x.facts).some(c=>c.term===expected));
  // Urdu has aliases for all five. Chinese and English have reviewed
  // aliases for four; And.right may lack one, so never invent an alias.
  const ur=renderSharedRuleCitation({...x,language:'ur'});
  assert.equal(parseSharedRuleCitation(ur.text,x).term,expected);
  if(x.rule!=='And.right')for(const language of ['zh','en']){
   const rendered=renderSharedRuleCitation({...x,language});
   assert.equal(parseSharedRuleCitation(rendered.text,x).term,expected);
  }
 }
});
test('same conclusion does not collapse different proof routes',()=>{
 const facts=new Map([['h','P ∧ P']]);
 const x={premises:['h'],goal:'P',facts,language:'ur'};
 const a=renderSharedRuleCitation({...x,rule:'And.left'});
 const b=renderSharedRuleCitation({...x,rule:'And.right'});
 assert.notEqual(a.text,b.text);
 assert.equal(parseSharedRuleCitation(a.text,x).term,'And.left h');
 assert.equal(parseSharedRuleCitation(b.text,x).term,'And.right h');
});
test('wrong argument order, goal or missing context is not guessed',()=>{
 const x=examples[1];
 assert.throws(()=>renderSharedRuleCitation({...x,premises:['hbc','hab'],language:'ur'}));
 assert.throws(()=>renderSharedRuleCitation({...x,goal:'c = a',language:'ur'}));
 assert.throws(()=>renderSharedRuleCitation({...x,facts:new Map(),language:'ur'}));
 const text=renderSharedRuleCitation({...x,language:'ur'}).text;
 assert.throws(()=>parseSharedRuleCitation(text,{...x,goal:'c = a'}));
});


test('recovery requires matching node-local occurrence evidence',()=>{
 const a={name:'hab',type:'a = b',contextIndex:7,usedInTerm:true};
 const b={name:'hbc',type:'b = c',contextIndex:8,usedInTerm:true};
 const n={kind:'apply',reference:'Eq.trans',type:'a = c',path:'root/body',scope:[a,b],
   children:[{kind:'hypothesis',term:'hab',type:a.type,scope:[a]},
    {kind:'hypothesis',term:'hbc',type:b.type,scope:[b]}]};
 const result=citationFromOccurrence(n,'ur');
 assert.equal(result.candidate.term,'Eq.trans hab hbc');
 assert.deepEqual(result.premiseContextIndices,[7,8]);
 assert.equal(citationFromOccurrence({...n,omittedProofArguments:1},'ur'),null);
 assert.equal(citationFromOccurrence({...n,scope:[a,{...a,contextIndex:99},b]},'ur'),null);
 const wrong=structuredClone(n);wrong.children[0].scope[0]={...wrong.children[0].scope[0],contextIndex:12};
 assert.equal(citationFromOccurrence(wrong,'ur'),null);
});
