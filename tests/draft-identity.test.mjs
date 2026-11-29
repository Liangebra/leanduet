import test from 'node:test';
import assert from 'node:assert/strict';
import {draftProof,compileNaturalDraft} from '../web/natural-draft.mjs';
import {reconcileDraftIdentity,migrateDraftChoices} from '../web/draft-identity.mjs';
import {compileFormula} from '../web/math-formula.mjs';
const scope=['P','Q','h','f'];
const facts=new Map([['h','P ∧ P'],['f','P → Q']]);
const original='establish hp : $P$ | from h\n$Q$ | from hp and f';
const graph=(s,ctx=facts,choices=new Map())=>draftProof(s,scope,ctx,{choices}).graph;
test('unique unchanged occurrences retain identity when source lines move',()=>{
 const choices=new Map([[1,'And.right h']]);
 const old=reconcileDraftIdentity(null,graph(original,facts,choices));
 const current=reconcileDraftIdentity(old,graph('\n'+original));
 assert.equal(current.ids.get('line:2'),old.ids.get('line:1'));
 assert.equal(current.ids.get('line:3'),old.ids.get('line:2'));
 assert.deepEqual([...migrateDraftChoices(old,current,choices)],[[2,'And.right h']]);
});
test('editing a named fact proof route keeps its proposition identity but drops a stale selection',()=>{
 const choices=new Map([[1,'And.right h']]);
 const old=reconcileDraftIdentity(null,graph(original,facts,choices));
 const current=reconcileDraftIdentity(old,graph(original.replace('from h','And.right using h')));
 assert.equal(current.ids.get('line:1'),old.ids.get('line:1'));
 assert.equal(migrateDraftChoices(old,current,choices).size,0);
});
test('same wording with ambiguous repeated occurrences is not reconciled',()=>{
 const old=reconcileDraftIdentity(null,graph('$P$\n$Q$'));
 const current=reconcileDraftIdentity(old,graph('$P$\n$P$\n$Q$'));
 assert.notEqual(current.ids.get('line:1'),old.ids.get('line:1'));
 assert.notEqual(current.ids.get('line:2'),old.ids.get('line:1'));
});
test('ambiguous duplicates stay fresh while a repeated step after a unique anchor keeps identity',()=>{
 const old=reconcileDraftIdentity(null,graph('$P$\n$Q$\n$P$'));
 const current=reconcileDraftIdentity(old,graph('$P$\n$P$\n$Q$\n$P$'));
 assert.notEqual(current.ids.get('line:1'),old.ids.get('line:1'));
 assert.notEqual(current.ids.get('line:2'),old.ids.get('line:1'));
 assert.equal(current.ids.get('line:4'),old.ids.get('line:3'));
});
test('deleting one repeated step preserves only the uniquely anchored suffix',()=>{
 const old=reconcileDraftIdentity(null,graph('$P$\n$P$\n$Q$\n$P$'));
 const current=reconcileDraftIdentity(old,graph('$P$\n$Q$\n$P$'));
 assert.notEqual(current.ids.get('line:1'),old.ids.get('line:1'));
 assert.notEqual(current.ids.get('line:1'),old.ids.get('line:2'));
 assert.equal(current.ids.get('line:2'),old.ids.get('line:3'));
 assert.equal(current.ids.get('line:3'),old.ids.get('line:4'));
});
test('changed context conservatively retires all identities and choices',()=>{
 const choices=new Map([[1,'And.right h']]);
 const old=reconcileDraftIdentity(null,graph(original,facts,choices));
 const current=reconcileDraftIdentity(old,graph(original,new Map([...facts,['h','P']])));
 assert.notEqual(current.ids.get('context:0'),old.ids.get('context:0'));
 assert.equal(migrateDraftChoices(old,current,choices).size,0);
});
test('unchanged formula references cannot point to a newly introduced object unnoticed',()=>{
 const old=reconcileDraftIdentity(null,graph('establish hp : $P$\n$hp = hp$'));
 const current=reconcileDraftIdentity(old,graph('establish hp : $Q$\n$hp = hp$'));
 assert.notEqual(current.ids.get('line:2'),old.ids.get('line:2'));
});

test('a selected type hole survives harmless source edits, but not contradictory constraints',()=>{
 const ctx=new Map([['h','P ∧ Q'],['f','P → R']]),sc=['P','Q','R','h','f'];
 const input='建立 hp : $?$,由 h\n$R$';
 const choices=new Map([[1,'And.right h']]);
 const old=reconcileDraftIdentity(null,draftProof(input,sc,ctx,{choices}).graph);
 const unselected=reconcileDraftIdentity(old,draftProof('\n'+input,sc,ctx).graph);
 assert.equal(unselected.ids.get('line:2'),old.ids.get('line:1'));
 assert.deepEqual([...migrateDraftChoices(old,unselected,choices)],[[2,'And.right h']]);
 const incompatible=reconcileDraftIdentity(old,draftProof('建立 hp : $?$,由 h\n由 hp 与 f 得到 $R$',sc,ctx).graph);
 assert.equal(incompatible.ids.get('line:1'),old.ids.get('line:1'));
 assert.equal(migrateDraftChoices(old,incompatible,choices).size,0);
});

test('branch-local candidate choices follow their scoped proof identity after line shifts',()=>{
 const ctx=new Map([['P','Prop'],['Q','Prop'],['h','P ∨ Q'],['p1','P'],['p2','P']]);
 const input='cases h, establish hR : $P$\n  left case hp\n    $P$\n  right case hq\n    $P$\n$P$ | hR';
 const choices=new Map([[3,'hp'],[5,'p1']]);
 const original=compileNaturalDraft(input,[...ctx.keys()],ctx,{goal:'P',choices});
 const old=reconcileDraftIdentity(null,original.graph);
 const shifted=reconcileDraftIdentity(old,compileNaturalDraft('\n'+input,[...ctx.keys()],ctx,{goal:'P'}).graph);
 const migrated=migrateDraftChoices(old,shifted,choices);
 assert.deepEqual([...migrated].sort((a,b)=>a[0]-b[0]),[[4,'hp'],[6,'p1']]);
 assert.equal(shifted.ids.get('root/case:2:inl:binding'),old.ids.get('root/case:1:inl:binding'));
});

test('candidate selection and graph identities use physical lines inside branches and continuation',()=>{
 const ctx=new Map([['P','Prop'],['Q','Prop'],['h','P ∨ Q'],['p1','P'],['p2','P']]);
 const input='cases h, establish hR : $P$\n  left case hp\n    establish ha : $P$ | hp\n\n    $P$\n  right case hq\n    $P$\n$P$ | hR\n\n$P$';
 const choices=new Map([[5,'hp'],[7,'p1'],[10,'hR']]);
 const r=compileNaturalDraft(input,[...ctx.keys()],ctx,{goal:'P',choices});
 assert.deepEqual(r.rows.map(row=>row.line),[1,3,5,7,8,10]);
 assert.equal(r.rows.find(row=>row.line===5).step.application,'hp');
 assert.equal(r.rows.find(row=>row.line===7).step.application,'p1');
 assert.equal(r.rows.find(row=>row.line===10).step.application,'hR');
 const before=reconcileDraftIdentity(null,r.graph);
 const edited=input.replace('    establish ha : $P$ | hp\n\n','    establish ha : $P$ | hp\n\n\n');
 const shifted=reconcileDraftIdentity(before,compileNaturalDraft(edited,[...ctx.keys()],ctx,{goal:'P',choices:new Map([[6,'hp'],[8,'p1'],[11,'hR']])}).graph);
 assert.deepEqual([...migrateDraftChoices(before,shifted,choices)].sort((a,b)=>a[0]-b[0]),[[6,'hp'],[8,'p1'],[11,'hR']]);
});

test('candidate choices inside child goals follow a unique unchanged subgoal after line shifts',()=>{
 const ctx=new Map([['p1','P'],['p2','P'],['q','Q']]),sc=[...ctx.keys()];
 const input='split conjunction\n  first goal\n    $P$\n  second goal\n    $Q$ | q';
 const choices=new Map([[3,'p1']]);
 const oldResult=compileNaturalDraft(input,sc,ctx,{goal:'P ∧ Q',choices});
 const old=reconcileDraftIdentity(null,oldResult.graph);
 const shiftedText=input.replace('  first goal\n','  first goal\n\n');
 const shiftedResult=compileNaturalDraft(shiftedText,sc,ctx,{goal:'P ∧ Q'});
 const shifted=reconcileDraftIdentity(old,shiftedResult.graph);
 assert.equal(shifted.ids.get('root/subgoal:1:first/line:4'),old.ids.get('root/subgoal:1:first/line:3'));
 assert.deepEqual([...migrateDraftChoices(old,shifted,choices)],[[4,'p1']]);
});


const goalGraph=(goal,type='Nat')=>({schema:1,identity:'revision-local',goal,nodes:[
 {id:'context:0',kind:'context',name:'h',type,ambiguousName:false}
]});
test('alpha-renaming a bound goal variable preserves the surrounding object identity',()=>{
 const original=reconcileDraftIdentity(null,goalGraph('∀ n : Nat, n = n'));
 const renamed=reconcileDraftIdentity(original,goalGraph('∀ k : Nat, k = k'));
 assert.equal(renamed.ids.get('context:0'),original.ids.get('context:0'));
 assert.equal(renamed.matches.get('context:0'),'context:0');
});
test('alpha-renaming a binder inside a context type preserves identity but a structural type change retires it',()=>{
 const original=reconcileDraftIdentity(null,goalGraph('R','∀ n : Nat, n = n'));
 const renamed=reconcileDraftIdentity(original,goalGraph('R','∀ k : Nat, k = k'));
 assert.equal(renamed.ids.get('context:0'),original.ids.get('context:0'));
 assert.equal(renamed.matches.get('context:0'),'context:0');
 const changed=reconcileDraftIdentity(original,goalGraph('R','∀ k : Nat, k + 1 = k'));
 assert.notEqual(changed.ids.get('context:0'),original.ids.get('context:0'));
 assert.equal(changed.matches.has('context:0'),false);
});
test('changing a bound goal proposition retires identities even when its binder is renamed',()=>{
 const original=reconcileDraftIdentity(null,goalGraph('∀ n : Nat, n = n'));
 const changed=reconcileDraftIdentity(original,goalGraph('∀ k : Nat, k + 1 = k'));
 assert.notEqual(changed.ids.get('context:0'),original.ids.get('context:0'));
 assert.equal(changed.matches.has('context:0'),false);
});

test('alpha-renamed nested goal scopes reconcile against their shared parent objects',()=>{
 const makeGraph=(goal,childGoal,scopeId)=>({
  schema:1,identity:'revision-local',goal,nodes:[
   {id:'context:0',kind:'context',name:'h',type:'Nat',ambiguousName:false},
   {id:'line:1',kind:'and-intro',origin:'and-intro',raw:'split conjunction',scopeRefs:[],dependencies:[],
    formula:{tree:{kind:'id',value:'P'}},value:null,alternatives:[],
    goalOperation:{kind:'conjunction-introduction',subgoals:[
     {id:'first',scopeId,goal:childGoal,contextDelta:[]}
    ]},
    subgoals:[{id:scopeId,key:'first',kind:'subgoal',goal:childGoal,dependencies:[],graph:{
     goal:childGoal,nodes:[{id:'context:0',kind:'context',name:'h',type:'Nat',ambiguousName:false}]
    }}]
   }
  ]
 });
 const original=reconcileDraftIdentity(null,makeGraph('∀ n : Nat, n = n','∀ n : Nat, n = n','root/subgoal:1:first'));
 const renamed=reconcileDraftIdentity(original,makeGraph('∀ k : Nat, k = k','∀ k : Nat, k = k','root/subgoal:1:first'));
 assert.equal(renamed.ids.get('context:0'),original.ids.get('context:0'));
 assert.equal(renamed.ids.get('root/subgoal:1:first'),original.ids.get('root/subgoal:1:first'));
});

test('renaming an operation-local assumption preserves its scoped object identity',()=>{
 const scope=['h'],facts=new Map([['h','¬ ¬ P']]);
 const source='classical reductio hnot\n  contradiction\n    $False$ | h hnot';
 const renamed=source.replaceAll('hnot','notP');
 const original=compileNaturalDraft(source,scope,facts,{goal:'P'});
 const edited=compileNaturalDraft(renamed,scope,facts,{goal:'P'});
 assert.equal(original.complete,true,JSON.stringify(original.rows,null,2));
 assert.equal(edited.complete,true,JSON.stringify(edited.rows,null,2));
 const before=reconcileDraftIdentity(null,original.graph);
 const after=reconcileDraftIdentity(before,edited.graph);
 const oldOperation=original.graph.nodes.find(node=>node.kind==='classical-reductio');
 const newOperation=edited.graph.nodes.find(node=>node.kind==='classical-reductio');
 const oldBinding=original.rows[0].subgoals[0].graph.nodes.find(node=>node.kind==='context'&&node.name==='hnot');
 const newBinding=edited.rows[0].subgoals[0].graph.nodes.find(node=>node.kind==='context'&&node.name==='notP');
 assert.ok(oldOperation&&newOperation&&oldBinding&&newBinding);
 assert.equal(after.ids.get(newOperation.id),before.ids.get(oldOperation.id));
 assert.equal(after.ids.get(newBinding.id),before.ids.get(oldBinding.id));
});
test('subgoal-local assumption identities survive unrelated source-line shifts',()=>{
 const scope=['h'],facts=new Map([['h','¬ ¬ P']]);
 const source='classical reductio hnot\n  contradiction\n    $False$ | h hnot';
 const original=compileNaturalDraft(source,scope,facts,{goal:'P'});
 assert.equal(original.complete,true,JSON.stringify(original.rows,null,2));
 const old=reconcileDraftIdentity(null,original.graph);
 const oldBinding=original.rows[0].subgoals[0].graph.nodes.find(node=>node.kind==='context'&&node.name==='hnot');
 assert.ok(oldBinding);
 const shifted=compileNaturalDraft('\n'+source,scope,facts,{goal:'P'});
 const current=reconcileDraftIdentity(old,shifted.graph);
 const newBinding=shifted.rows[0].subgoals[0].graph.nodes.find(node=>node.kind==='context'&&node.name==='hnot');
 assert.ok(newBinding);
 assert.notEqual(newBinding.id,oldBinding.id,'the source path shifts with the block');
 assert.equal(current.ids.get(newBinding.id),old.ids.get(oldBinding.id),
  'the same scoped assumption retains identity after a harmless line insertion');
});


test('renaming a universal-introduction variable preserves its object and dependent uses',()=>{
 const scope=['hall'],facts=new Map([['hall','∀ x : Nat, P x']]);
 const make=name=>compileNaturalDraft(`take ${name} : $Nat$\n$P(${name})$ | hall ${name}`,scope,facts,
  {goal:`∀ ${name} : Nat, P ${name}`});
 const original=make('n'),renamed=make('k');
 assert.equal(original.complete,true,JSON.stringify(original.rows,null,2));
 assert.equal(renamed.complete,true,JSON.stringify(renamed.rows,null,2));
 const before=reconcileDraftIdentity(null,original.graph);
 const after=reconcileDraftIdentity(before,renamed.graph);
 assert.equal(after.ids.get('line:1'),before.ids.get('line:1'),
  'the explicit universal binder keeps identity when its display name changes');
 assert.equal(after.ids.get('line:2'),before.ids.get('line:2'),
  'a later use follows the introduced object identity, not the old spelling');
});


test('a selected proof candidate follows uniquely matched local objects through alpha-renaming',()=>{
 const scope=['hall','hall2'];
 const facts=new Map([['hall','∀ x : Nat, P x'],['hall2','∀ x : Nat, P x']]);
 const make=name=>compileNaturalDraft(
  'take '+name+' : $Nat$\nTherefore $P('+name+')$',scope,facts,
  {goal:'∀ '+name+' : Nat, P '+name});
 const original=make('n'),renamed=make('k');
 const oldRow=original.graph.nodes.find(node=>node.id==='line:2');
 const newRow=renamed.graph.nodes.find(node=>node.id==='line:2');
 const oldCandidate=oldRow?.alternatives.find(candidate=>String(candidate.term).includes('hall n'));
 const newCandidate=newRow?.alternatives.find(candidate=>String(candidate.term).includes('hall k'));
 assert.ok(oldCandidate,JSON.stringify(original,null,2));
 assert.ok(newCandidate,JSON.stringify(renamed,null,2));
 const selected=new Map([[2,oldCandidate.choice??oldCandidate.term]]);
 const before=reconcileDraftIdentity(null,original.graph);
 const after=reconcileDraftIdentity(before,renamed.graph);
 assert.equal(after.ids.get('line:2'),before.ids.get('line:2'));
 assert.deepEqual([...migrateDraftChoices(before,after,selected)],[[2,newCandidate.choice??newCandidate.term]]);
});

test('alpha-renaming preserves a later use only when its cited premise identity is unchanged',()=>{
 const scope=['hall','hall2'],facts=new Map([['hall','∀ x : Nat, P x'],['hall2','∀ x : Nat, P x']]);
 const make=(name,premise='hall')=>compileNaturalDraft(`take ${name} : $Nat$\n$P(${name})$ | ${premise} ${name}`,scope,facts,
  {goal:`∀ ${name} : Nat, P ${name}`});
 const original=make('n'),renamed=make('k'),differentPremise=make('k','hall2');
 const before=reconcileDraftIdentity(null,original.graph);
 const alpha=reconcileDraftIdentity(before,renamed.graph);
 const changedRoute=reconcileDraftIdentity(before,differentPremise.graph);
 assert.equal(alpha.ids.get('line:1'),before.ids.get('line:1'));
 assert.equal(alpha.ids.get('line:2'),before.ids.get('line:2'));
 assert.notEqual(changedRoute.ids.get('line:2'),before.ids.get('line:2'),
  'a changed premise identity is not mistaken for alpha-renaming');
});
function contextRevision(entries){
 return {schema:1,identity:'revision-local',goal:'R',nodes:entries.map(([name,type,ambiguousName=false],index)=>({
  id:'context:'+index,kind:'context',name,type,ambiguousName
 }))};
}
test('reordering distinct typed root declarations preserves identity by unique signature',()=>{
 const original=reconcileDraftIdentity(null,contextRevision([['h','P'],['k','Q']]));
 const reordered=reconcileDraftIdentity(original,contextRevision([['k','Q'],['h','P']]));
 assert.equal(reordered.ids.get('context:0'),original.ids.get('context:1'));
 assert.equal(reordered.ids.get('context:1'),original.ids.get('context:0'));
 assert.equal(reordered.matches.get('context:0'),'context:1');
 assert.equal(reordered.matches.get('context:1'),'context:0');
});
test('context reorder does not guess identity for duplicate declaration signatures',()=>{
 const original=reconcileDraftIdentity(null,contextRevision([['x','Nat',true],['x','Nat',true],['h','Prop']]));
 const reordered=reconcileDraftIdentity(original,contextRevision([['h','Prop'],['x','Nat',true],['x','Nat',true]]));
 assert.equal(reordered.ids.get('context:0'),original.ids.get('context:2'));
 assert.notEqual(reordered.ids.get('context:1'),original.ids.get('context:0'));
 assert.notEqual(reordered.ids.get('context:1'),original.ids.get('context:1'));
 assert.notEqual(reordered.ids.get('context:2'),original.ids.get('context:0'));
 assert.notEqual(reordered.ids.get('context:2'),original.ids.get('context:1'));
});
test('a selected proof candidate follows typed context objects across a safe reorder',()=>{
 const source='establish hp : $P$ | from h\n$Q$ | from hp and f';
 const facts=new Map([['h','P ∧ P'],['f','P → Q']]);
 const make=scope=>draftProof(source,scope,facts,{choices:new Map([[1,'And.right h']])}).graph;
 const originalGraph=make(['h','f']);
 const original=reconcileDraftIdentity(null,originalGraph);
 const oldLine=originalGraph.nodes.find(node=>node.id==='line:2');
 const oldCandidate=oldLine?.alternatives.find(candidate=>
  String(candidate.term).includes('hp')&&String(candidate.term).includes('f'));
 assert.ok(oldCandidate,JSON.stringify(originalGraph,null,2));
 const selected=new Map([[2,oldCandidate.choice??oldCandidate.term]]);
 const reorderedGraph=make(['f','h']);
 const current=reconcileDraftIdentity(original,reorderedGraph);
 const newLine=reorderedGraph.nodes.find(node=>node.id==='line:2');
 const newCandidate=newLine?.alternatives.find(candidate=>
  String(candidate.term).includes('hp')&&String(candidate.term).includes('f'));
 assert.ok(newCandidate,JSON.stringify(reorderedGraph,null,2));
 assert.equal(current.ids.get('context:0'),original.ids.get('context:1'));
 assert.equal(current.ids.get('context:1'),original.ids.get('context:0'));
 assert.equal(current.ids.get('line:2'),original.ids.get('line:2'));
 assert.deepEqual([...migrateDraftChoices(original,current,selected)],
  [[2,newCandidate.choice??newCandidate.term]]);
});

test('dependent root declarations retain identity when reordered after their prerequisites',()=>{
 const typedFacts=new Map([['n','Nat'],['i','Fin n'],['z','Nat']]);
 const graphFor=names=>draftProof('',names,typedFacts).graph;
 const beforeGraph=graphFor(['n','i','z']);
 const before=reconcileDraftIdentity(null,beforeGraph);
 const afterGraph=graphFor(['z','n','i']);
 const after=reconcileDraftIdentity(before,afterGraph);
 const beforeN=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name==='n');
 const beforeI=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name==='i');
 const afterN=afterGraph.nodes.find(node=>node.kind==='context'&&node.name==='n');
 const afterI=afterGraph.nodes.find(node=>node.kind==='context'&&node.name==='i');
 assert.ok(beforeI.dependencies.includes(beforeN.id));
 assert.ok(afterI.dependencies.includes(afterN.id));
 assert.equal(after.ids.get(afterN.id),before.ids.get(beforeN.id));
 assert.equal(after.ids.get(afterI.id),before.ids.get(beforeI.id));
});

test('a dependent declaration moved before its prerequisite retires only the invalid dependent identity',()=>{
 const typedFacts=new Map([['n','Nat'],['i','Fin n']]);
 const graphFor=names=>draftProof('',names,typedFacts).graph;
 const beforeGraph=graphFor(['n','i']);
 const before=reconcileDraftIdentity(null,beforeGraph);
 const afterGraph=graphFor(['i','n']);
 const after=reconcileDraftIdentity(before,afterGraph);
 const oldN=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name==='n');
 const newN=afterGraph.nodes.find(node=>node.kind==='context'&&node.name==='n');
 const oldI=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name==='i');
 const newI=afterGraph.nodes.find(node=>node.kind==='context'&&node.name==='i');
 assert.equal(after.ids.get(newN.id),before.ids.get(oldN.id),
  'an unchanged prerequisite keeps its identity');
 assert.notEqual(after.ids.get(newI.id),before.ids.get(oldI.id),
  'the dependent object changes when its type reference becomes unresolved');
});


test('adding an unrelated root declaration preserves existing objects and a selected candidate',()=>{
 const selected=new Map([[1,'And.right h']]);
 const beforeScope=['h','f'];
 const afterScope=['h','f','r'];
 const beforeFacts=new Map([['h','P ∧ P'],['f','P → Q']]);
 const afterFacts=new Map([...beforeFacts,['r','Nat']]);
 const beforeGraph=draftProof(original,beforeScope,beforeFacts,{choices:selected}).graph;
 const before=reconcileDraftIdentity(null,beforeGraph);
 const afterGraph=draftProof(original,afterScope,afterFacts,{choices:selected}).graph;
 const after=reconcileDraftIdentity(before,afterGraph);
 for(const name of ['h','f']){
  const oldNode=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  const newNode=afterGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  assert.equal(after.ids.get(newNode.id),before.ids.get(oldNode.id));
 }
 assert.equal(after.ids.get('line:1'),before.ids.get('line:1'));
 const oldCandidate=beforeGraph.nodes.find(node=>node.id==='line:1')?.alternatives
  .find(candidate=>candidate.choice==='And.right h'||candidate.term==='And.right h');
 const newCandidate=afterGraph.nodes.find(node=>node.id==='line:1')?.alternatives
  .find(candidate=>candidate.choice==='And.right h'||candidate.term==='And.right h');
 assert.ok(oldCandidate,JSON.stringify(beforeGraph,null,2));
 assert.ok(newCandidate,JSON.stringify(afterGraph,null,2));
 assert.deepEqual([...migrateDraftChoices(before,after,selected)],
  [[1,newCandidate.choice??newCandidate.term]]);
});

test('removing an unrelated root declaration preserves remaining object identities',()=>{
 const beforeScope=['h','f','r'];
 const afterScope=['h','f'];
 const beforeFacts=new Map([['h','P ∧ P'],['f','P → Q'],['r','Nat']]);
 const afterFacts=new Map([['h','P ∧ P'],['f','P → Q']]);
 const beforeGraph=draftProof(original,beforeScope,beforeFacts).graph;
 const before=reconcileDraftIdentity(null,beforeGraph);
 const afterGraph=draftProof(original,afterScope,afterFacts).graph;
 const after=reconcileDraftIdentity(before,afterGraph);
 for(const name of ['h','f']){
  const oldNode=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  const newNode=afterGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  assert.equal(after.ids.get(newNode.id),before.ids.get(oldNode.id));
 }
 assert.equal(after.ids.get('line:2'),before.ids.get('line:2'));
});


test('ambiguous new context names invalidate unresolved type references without retiring unrelated identities',()=>{
 const sourceScope=['h','f','g'];
 const ambiguousScope=['h','f','g','P','P'];
 const sourceFacts=new Map([['h','P ∧ P'],['f','P → Q'],['g','R']]);
 const ambiguousFacts=new Map([...sourceFacts,['P','Prop']]);
 const beforeGraph=draftProof('',sourceScope,sourceFacts).graph;
 const before=reconcileDraftIdentity(null,beforeGraph);
 const afterGraph=draftProof('',ambiguousScope,ambiguousFacts).graph;
 const after=reconcileDraftIdentity(before,afterGraph);
 for(const name of ['h','f']){
  const oldNode=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  const newNode=afterGraph.nodes.find(node=>node.kind==='context'&&node.name===name);
  assert.notEqual(after.ids.get(newNode.id),before.ids.get(oldNode.id),
   'an unresolved free name that now collides with local declarations is not the same typed object');
 }
 const oldUnrelated=beforeGraph.nodes.find(node=>node.kind==='context'&&node.name==='g');
 const newUnrelated=afterGraph.nodes.find(node=>node.kind==='context'&&node.name==='g');
 assert.equal(after.ids.get(newUnrelated.id),before.ids.get(oldUnrelated.id),
  'a context whose unresolved names did not change keeps its identity');
});


test('named child facts keep identity through unrelated local proof insertions',()=>{
 const ctx=new Map([['P','Prop'],['h','P ∨ P']]),scope=[...ctx.keys()];
 const base='cases h, establish hR : $P$\n'+
  '  left case hp\n    establish ha : $P$ | hp\n    $P$ | ha\n'+
  '  right case hq\n    establish ha : $P$ | hq\n    $P$ | ha\n'+
  '$P$ | hR';
 const extended=base.replace('    establish ha : $P$ | hp\n',
  '    establish hb : $P$ | hp\n    establish ha : $P$ | hp\n');
 const evaluate=text=>compileNaturalDraft(text,scope,ctx,{goal:'P'});
 const beforeResult=evaluate(base),extendedResult=evaluate(extended);
 assert.equal(beforeResult.complete,true,JSON.stringify(beforeResult.rows,null,2));
 assert.equal(extendedResult.complete,true,JSON.stringify(extendedResult.rows,null,2));
 const before=reconcileDraftIdentity(null,beforeResult.graph);
 const withInsertion=reconcileDraftIdentity(before,extendedResult.graph);
 const cases=result=>result.graph.nodes.find(node=>node.kind==='cases');
 const branch=(result,constructor)=>cases(result).branches.find(item=>item.constructor===constructor).graph;
 const local=(graph,name)=>graph.nodes.find(node=>node.kind==='establish'&&node.name===name);
 const leftBefore=branch(beforeResult,'inl'),leftExtended=branch(extendedResult,'inl');
 const rightBefore=branch(beforeResult,'inr'),rightExtended=branch(extendedResult,'inr');
 const oldLeft=local(leftBefore,'ha'),newLeft=local(leftExtended,'ha');
 const oldRight=local(rightBefore,'ha'),newRight=local(rightExtended,'ha');
 assert.ok(oldLeft&&newLeft&&oldRight&&newRight,JSON.stringify({left:leftBefore.nodes,right:rightBefore.nodes},null,2));
 assert.notEqual(newLeft.id,oldLeft.id,'the physical child address shifts after insertion');
 assert.equal(withInsertion.ids.get(newLeft.id),before.ids.get(oldLeft.id),
  'the named left fact retains its identity after an unrelated local proof is inserted');
 assert.equal(withInsertion.ids.get(newRight.id),before.ids.get(oldRight.id),
  'the same display name in the sibling branch retains its separate identity');
 assert.notEqual(before.ids.get(oldLeft.id),before.ids.get(oldRight.id),
  'sibling facts with the same name and type remain different objects');
 const oldConclusion=leftBefore.nodes.find(node=>node.kind==='conclude'&&node.raw==='$P$ | ha');
 const newConclusion=leftExtended.nodes.find(node=>node.kind==='conclude'&&node.raw==='$P$ | ha');
 assert.ok(oldConclusion&&newConclusion);
 assert.equal(withInsertion.ids.get(newConclusion.id),before.ids.get(oldConclusion.id),
  'the branch conclusion keeps identity when its cited local fact is matched');
 const afterRemoval=reconcileDraftIdentity(withInsertion,beforeResult.graph);
 assert.equal(afterRemoval.ids.get(oldLeft.id),withInsertion.ids.get(newLeft.id),
  'the fact identity survives removing the unrelated local proof');
 assert.equal(afterRemoval.ids.get(oldConclusion.id),withInsertion.ids.get(newConclusion.id),
  'the dependent conclusion identity survives the reverse edit');
});

test('changing a named fact proof route updates premise edges and preserves a downstream choice',()=>{
 const scope=['P','hp','hq'];
 const facts=new Map([['P','Prop'],['hp','P'],['hq','P']]);
 const source=premise=>'establish ha : $P$ | '+premise+'\n$P$';
 const choices=new Map([[2,'ha']]);
 const beforeResult=draftProof(source('hp'),scope,facts,{goal:'P',choices});
 const afterResult=draftProof(source('hq'),scope,facts,{goal:'P'});
 assert.equal(beforeResult.complete,true,JSON.stringify(beforeResult.rows,null,2));
 assert.equal(afterResult.complete,true,JSON.stringify(afterResult.rows,null,2));
 const before=reconcileDraftIdentity(null,beforeResult.graph);
 const after=reconcileDraftIdentity(before,afterResult.graph);
 const beforeFact=beforeResult.graph.nodes.find(node=>node.kind==='establish'&&node.name==='ha');
 const afterFact=afterResult.graph.nodes.find(node=>node.kind==='establish'&&node.name==='ha');
 assert.ok(beforeFact&&afterFact);
 assert.equal(beforeFact.nameOrigin,'explicit');
 assert.equal(after.ids.get(afterFact.id),before.ids.get(beforeFact.id),
  'the same proposition keeps identity while its construction route changes');
 const oldHp=beforeResult.graph.nodes.find(node=>node.name==='hp'&&node.id.startsWith('context:'));
 const newHq=afterResult.graph.nodes.find(node=>node.name==='hq'&&node.id.startsWith('context:'));
 assert.ok(oldHp&&newHq,JSON.stringify(beforeResult.graph.nodes,null,2));
 assert.ok(beforeFact.dependencies.includes(oldHp.id));
 assert.ok(afterFact.dependencies.includes(newHq.id));
 assert.notDeepEqual(afterFact.dependencies,beforeFact.dependencies,
  'the graph replaces the proof dependency edge independently of object identity');
 assert.deepEqual([...migrateDraftChoices(before,after,choices)],[[2,'ha']],
  'the downstream choice follows ha because its selected premise identity is unchanged');
 const oldWithConclusion=draftProof('establish ha : $P$ | hp\n$P$ | ha',scope,facts,{goal:'P'});
 const otherFacts=new Map([...facts,['Q','Prop']]);
 const otherScope=[...scope,'Q'];
 const changedType=draftProof('establish ha : $Q$ | hq\n$P$ | hp',otherScope,otherFacts,{goal:'P'});
 const prior=reconcileDraftIdentity(null,oldWithConclusion.graph);
 const changed=reconcileDraftIdentity(prior,changedType.graph);
 const priorFact=oldWithConclusion.graph.nodes.find(node=>node.kind==='establish'&&node.name==='ha');
 const changedFact=changedType.graph.nodes.find(node=>node.kind==='establish'&&node.name==='ha');
 assert.notEqual(changed.ids.get(changedFact.id),prior.ids.get(priorFact.id),
  'a change to the proposition type retires the local fact identity');
});


test('changing a disjunction source retires its case and branch-local identities',()=>{
 const facts=new Map([['P','Prop'],['h','P ∨ P'],['j','P ∨ P']]);
 const scope=[...facts.keys()];
 const source='cases h, establish hR : $P$\n'+
  '  left case hp\n    $P$ | hp\n'+
  '  right case hq\n    $P$ | hq\n'+
  '$P$ | hR';
 const make=text=>compileNaturalDraft(text,scope,facts,{goal:'P'}).graph;
 const oldGraph=make(source),newGraph=make(source.replace('cases h,','cases j,'));
 const old=reconcileDraftIdentity(null,oldGraph);
 const current=reconcileDraftIdentity(old,newGraph);
 const oldCase=oldGraph.nodes.find(node=>node.kind==='cases');
 const newCase=newGraph.nodes.find(node=>node.kind==='cases');
 assert.ok(oldCase?.sourceRef&&newCase?.sourceRef);
 assert.notEqual(old.ids.get(oldCase.sourceRef),current.ids.get(newCase.sourceRef),
  'the branch context is rooted in a different parent object');
 assert.notEqual(current.ids.get(newCase.id),old.ids.get(oldCase.id),
  'same target and branch types do not make two case eliminations the same operation');
 assert.notEqual(current.ids.get(newCase.branches[0].binding.id),old.ids.get(oldCase.branches[0].binding.id),
  'branch-local assumptions follow their source elimination');
});


test('a nested case split records the locally shadowing source object',()=>{
 const facts=new Map([['P','Prop'],['h','(P ∨ P) ∨ (P ∨ P)']]);
 const scope=[...facts.keys()];
 const source=[
  'cases h, establish outer : $P$',
  '  left case h',
  '    cases h, establish inner : $P$',
  '      left case hx',
  '        $P$ | hx',
  '      right case hy',
  '        $P$ | hy',
  '    $P$ | inner',
  '  right case r',
  '    cases r, establish innerR : $P$',
  '      left case r1',
  '        $P$ | r1',
  '      right case r2',
  '        $P$ | r2',
  '    $P$ | innerR',
  '$P$ | outer'
 ].join('\n');
 const result=compileNaturalDraft(source,scope,facts,{goal:'P'});
 assert.equal(result.complete,true,JSON.stringify(result.rows,null,2));
 const outer=result.graph.nodes.find(node=>node.kind==='cases');
 const left=outer.branches.find(branch=>branch.constructor==='inl');
 const inner=left.graph.nodes.find(node=>node.kind==='cases');
 assert.ok(outer.sourceRef&&left.binding?.id&&inner);
 assert.equal(inner.sourceRef,left.binding.id,
  'the inner split uses the shadowing branch assumption, not the same-named root context');
 assert.notEqual(inner.sourceRef,outer.sourceRef);
});

function qualifiedRenameGraph(name,qualified){
 const formula=text=>({tree:compileFormula(text,{syntax:'lean'}).scoped,refs:[],unresolvedNames:[]});
 const goal=`∀ ${name} : Nat, Q`;
 const operation={
  kind:'universal-introduction',logic:'dependent-function',parentGoal:goal,
  subgoals:[{id:'body',goal:'Q',contextDelta:[{name,type:'Nat',kind:'universal-variable'}]}],
  closure:{kind:'binder-introduction',name}
 };
 return {schema:1,identity:'revision-local',goal:'P',nodes:[
  {id:'line:1',kind:'introduce',origin:'goal-operation',name,type:'Q',
   raw:`take ${name} : $Nat$`,formula:formula('Q'),goalOperation:operation,
   scopeRefs:[],dependencies:[]},
  {id:'line:2',kind:'establish',type:'Q',raw:`$Q$ | ${qualified} ${name}`,
   formula:formula('Q'),scopeRefs:['line:1'],dependencies:['line:1'],
   alternatives:[{schema:'application',term:`${qualified} ${name}`,
    choice:`choice:${name}`,dependencies:['line:1']}]}
 ]};
}
test('alpha-renaming local names leaves qualified theorem names untouched during choice migration',()=>{
 const originalGraph=qualifiedRenameGraph('image','Foo.image');
 const previous=reconcileDraftIdentity(null,originalGraph);
 const choice=new Map([[2,'choice:image']]);

 const sameTheorem=reconcileDraftIdentity(previous,qualifiedRenameGraph('compactProof','Foo.image'));
 assert.equal(sameTheorem.ids.get('line:1'),previous.ids.get('line:1'));
 assert.equal(sameTheorem.ids.get('line:2'),previous.ids.get('line:2'));
 assert.deepEqual([...migrateDraftChoices(previous,sameTheorem,choice)],[[2,'choice:compactProof']]);

 const changedTheorem=reconcileDraftIdentity(previous,qualifiedRenameGraph('compactProof','Foo.compactProof'));
 assert.equal(changedTheorem.ids.get('line:1'),previous.ids.get('line:1'));
 assert.notEqual(changedTheorem.ids.get('line:2'),previous.ids.get('line:2'));
 assert.deepEqual([...migrateDraftChoices(previous,changedTheorem,choice)],
  [],'a global declaration change must not be hidden by a coincident local rename');
});


test('moving independent proof rows preserves their identities and follows an explicit choice',()=>{
 const scope=['P','Q','R','h','q','r'];
 const facts=new Map([['P','Prop'],['Q','Prop'],['R','Prop'],['h','P ∧ P'],['q','Q'],['r','R']]);
 const source=[
  'establish hp : $P$ | from h',
  'establish hq : $Q$ | q',
  '$R$ | r'
 ].join('\n');
 const moved=[
  'establish hq : $Q$ | q',
  'establish hp : $P$ | from h',
  '$R$ | r'
 ].join('\n');
 const evaluate=text=>compileNaturalDraft(text,scope,facts,{goal:'R'});
 const original=evaluate(source);
 assert.equal(original.complete,true,JSON.stringify(original.rows,null,2));
 const old=reconcileDraftIdentity(null,original.graph);
 const oldHp=original.graph.nodes.find(node=>node.id==='line:1');
 const selectedCandidate=oldHp?.alternatives.find(candidate=>candidate.term==='And.right h');
 assert.ok(selectedCandidate,JSON.stringify(oldHp,null,2));
 const choices=new Map([[1,selectedCandidate.choice??selectedCandidate.term]]);

 const movedResult=evaluate(moved);
 assert.equal(movedResult.complete,true,JSON.stringify(movedResult.rows,null,2));
 const current=reconcileDraftIdentity(old,movedResult.graph);
 assert.equal(current.ids.get('line:1'),old.ids.get('line:2'),
  'the independently moved hq step follows its proposition object');
 assert.equal(current.ids.get('line:2'),old.ids.get('line:1'),
  'the independently moved hp step follows its proposition object');
 assert.equal(current.ids.get('line:3'),old.ids.get('line:3'),
  'an unchanged continuation keeps its identity');
 const movedHp=movedResult.graph.nodes.find(node=>node.id==='line:2');
 const movedCandidate=movedHp?.alternatives.find(candidate=>candidate.term==='And.right h');
 assert.ok(movedCandidate,JSON.stringify(movedHp,null,2));
 assert.deepEqual([...migrateDraftChoices(old,current,choices)],
  [[2,movedCandidate.choice??movedCandidate.term]],
  'the selected application follows hp to its new source line');
});
