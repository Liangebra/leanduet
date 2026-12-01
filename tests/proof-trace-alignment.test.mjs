import test from 'node:test';
import assert from 'node:assert/strict';
import {alignProofTrace} from '../web/proof-trace-alignment.mjs';

const reference=(path,name)=>({kind:'reference',path,reference:name,term:name,type:'P',children:[]});

test('a unique shared declaration produces a navigation candidate, not a certified alignment',()=>{
  const tree={kind:'apply',path:'root',reference:'And.intro',children:[reference('root/arg0','Topology.compactSpace') ]};
  const trace=[{syntax:'exact CompactSpace',sourceRange:{startByte:12,endByte:31},referencedDeclarations:['Topology.compactSpace']}];
  const result=alignProofTrace(tree,trace);
  assert.deepEqual(result.summary,{tactics:1,unique:1,ambiguous:0,withoutEvidence:0});
  assert.equal(result.alignments[0].status,'unique_candidate');
  assert.equal(result.alignments[0].candidates[0].proofPath,'root/arg0');
  assert.match(result.alignments[0].note,/not certified/);
});

test('repeated uses remain ambiguous instead of selecting one proof node',()=>{
  const tree={kind:'apply',path:'root',children:[
    reference('root/arg0','Set.finite'),
    reference('root/arg1','Set.finite'),
  ]};
  const result=alignProofTrace(tree,[{syntax:'simp [Set.finite]',referencedDeclarations:['Set.finite']}]);
  assert.equal(result.alignments[0].status,'ambiguous_candidates');
  assert.deepEqual(result.alignments[0].candidates.map((candidate)=>candidate.proofPath),['root/arg0','root/arg1']);
  assert.deepEqual(result.summary,{tactics:1,unique:0,ambiguous:1,withoutEvidence:0});
});

test('local references match only the recorded name and context index',()=>{
  const tree={kind:'apply',path:'root',children:[
    {kind:'hypothesis',path:'root/arg0',term:'h',type:'P',scope:[{name:'h',contextIndex:4}]},
    {kind:'hypothesis',path:'root/arg1',term:'h',type:'Q',scope:[{name:'h',contextIndex:8}]},
  ]};
  const result=alignProofTrace(tree,[{syntax:'exact h',referencedLocals:[{name:'h',contextIndex:8}]}]);
  assert.equal(result.alignments[0].status,'unique_candidate');
  assert.deepEqual(result.alignments[0].candidates[0],{
    proofPath:'root/arg1',evidence:['shared-local-binding'],references:['h'],
  });
});

test('a unique local name remains a navigation candidate when Lean renumbers the local context',()=>{
  const tree={kind:'apply',path:'root',children:[
    {kind:'hypothesis',path:'root/arg0',term:'h',type:'P',scope:[{name:'h',contextIndex:2}]},
  ]};
  const result=alignProofTrace(tree,[{syntax:'exact h',referencedLocals:[{name:'h',contextIndex:7}]}]);
  assert.equal(result.alignments[0].status,'unique_candidate');
  assert.deepEqual(result.alignments[0].candidates[0],{
    proofPath:'root/arg0',evidence:['local-name-candidate'],references:['h'],
  });
  assert.match(result.alignments[0].note,/not certified/);
});

test('a local-name fallback preserves ambiguity when the proof tree has shadowed bindings',()=>{
  const tree={kind:'apply',path:'root',children:[
    {kind:'hypothesis',path:'root/arg0',term:'h',type:'P',scope:[{name:'h',contextIndex:2}]},
    {kind:'hypothesis',path:'root/arg1',term:'h',type:'Q',scope:[{name:'h',contextIndex:7}]},
  ]};
  const result=alignProofTrace(tree,[{syntax:'exact h',referencedLocals:[{name:'h',contextIndex:11}]}]);
  assert.equal(result.alignments[0].status,'ambiguous_candidates');
  assert.deepEqual(result.alignments[0].candidates.map((candidate)=>candidate.proofPath),['root/arg0','root/arg1']);
});

test('nested InfoTree observations keep a shared local link on the innermost tactic',()=>{
  const tree={kind:'apply',path:'root',children:[
    {kind:'hypothesis',path:'root/arg0',term:'h',type:'P',scope:[{name:'h',contextIndex:4}]},
  ]};
  const tactics=[
    {syntax:'by\n exact h',sourceRange:{startByte:0,endByte:10},referencedLocals:[{name:'h',contextIndex:4}]},
    {syntax:'exact h',sourceRange:{startByte:3,endByte:10},referencedLocals:[{name:'h',contextIndex:4}]},
  ];
  const result=alignProofTrace(tree,tactics);
  assert.deepEqual(result.summary,{tactics:2,unique:1,ambiguous:0,withoutEvidence:1});
  assert.equal(result.alignments[0].status,'no_shared_evidence');
  assert.equal(result.alignments[0].candidates.length,0);
  assert.equal(result.alignments[1].status,'unique_candidate');
  assert.equal(result.alignments[1].candidates[0].proofPath,'root/arg0');
});

test('nested source ranges with different locals retain both relevant navigation links',()=>{
  const tree={kind:'apply',path:'root',children:[
    {kind:'hypothesis',path:'root/arg0',term:'h',type:'P',scope:[{name:'h',contextIndex:4}]},
    {kind:'hypothesis',path:'root/arg1',term:'k',type:'Q',scope:[{name:'k',contextIndex:5}]},
  ]};
  const result=alignProofTrace(tree,[
    {syntax:'by\n exact h; exact k',sourceRange:{startByte:0,endByte:20},referencedLocals:[
      {name:'h',contextIndex:4},{name:'k',contextIndex:5},
    ]},
    {syntax:'exact h',sourceRange:{startByte:3,endByte:10},referencedLocals:[{name:'h',contextIndex:4}]},
    {syntax:'exact k',sourceRange:{startByte:12,endByte:19},referencedLocals:[{name:'k',contextIndex:5}]},
  ]);
  assert.deepEqual(result.summary,{tactics:3,unique:2,ambiguous:0,withoutEvidence:1});
  assert.equal(result.alignments[0].status,'no_shared_evidence');
  assert.deepEqual(result.alignments.slice(1).map((item)=>item.candidates[0].proofPath),['root/arg0','root/arg1']);
});

test('missing references and opaque tactics preserve source rows without inventing links',()=>{
  const result=alignProofTrace(reference('root','Nat.add_comm'),[
    {syntax:'intro h',sourceRange:{startByte:0,endByte:7}},
  ]);
  assert.equal(result.alignments[0].status,'no_shared_evidence');
  assert.deepEqual(result.alignments[0].candidates,[]);
  assert.deepEqual(result.summary,{tactics:1,unique:0,ambiguous:0,withoutEvidence:1});
});
