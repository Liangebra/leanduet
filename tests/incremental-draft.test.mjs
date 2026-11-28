import test from 'node:test';
import assert from 'node:assert/strict';
import {draftProof,compileNaturalDraft,createDraftSession} from '../web/natural-draft.mjs';
const scope=['P','Q','R','h','f','g'];
const facts=new Map([['h','P ∧ P'],['f','P → Q'],['g','Q → R']]);
function same(session,input,sc=scope,ctx=facts,choices=new Map()){
 const incremental=session.evaluate(input,sc,ctx,{choices});
 const full=draftProof(input,sc,ctx,{choices});
 const {reusedRows,...rest}=incremental;
 const {reusedRows:unused,...reference}=full;
 assert.deepEqual(rest,reference);
 return incremental;
}
test('editing a later inference reuses the prefix, including open obligation state',()=>{
 const s=createDraftSession();
 const a='establish hp : $P$ | from h\nestablish hq : $Q$ | from hp and f\n$R$ | from hq and g';
 same(s,a);
 const r=same(s,a.replace('from hq and g','g hq'));
 assert.equal(r.reusedRows,2);
 assert.equal(r.rows[2].proofStatus,'depends-on-open');
});
test('candidate changes invalidate the affected suffix but not previous syntax',()=>{
 const s=createDraftSession();
 const input='establish hp : $P$ | from h\nestablish hq : $Q$ | from hp and f\n$R$ | from hq and g';
 same(s,input);
 const r=same(s,input,scope,facts,new Map([[1,'And.left h']]));
 assert.equal(r.reusedRows,0);assert.equal(r.complete,true);
 assert.equal(same(s,input,scope,facts,new Map([[1,'And.left h']])).reusedRows,3);
});
test('context, planned names, and changed conclusion roles invalidate safely',()=>{
 const s=createDraftSession();
 same(s,'$P$\n$Q$');
 assert.equal(same(s,'$P$\n$Q$\n$R$').reusedRows,1);
 assert.equal(same(s,'$P$\nestablish duet_h1 : $Q$\n$R$').reusedRows,0);
 assert.equal(same(s,'$P$\nestablish duet_h1 : $Q$\n$R$',scope,new Map([...facts,['h','P']])).reusedRows,0);
 s.reset();assert.equal(same(s,'$P$').reusedRows,0);
});
test('unresolved syntax is retained and cached without inventing a binding',()=>{
 const s=createDraftSession();
 same(s,'uniformly $P$\n$Q$');
 const r=same(s,'uniformly $P$\n$R$');
 assert.equal(r.reusedRows,1);assert.equal(r.term,null);
});

test('unchanged sibling proof rows are reused after an earlier branch edit and source-line shift',()=>{
 const facts=new Map([['P','Prop'],['h','P ∨ P'],['p','P'],['p2','P'],['q','P']]);
 const names=[...facts.keys()];
 const source=[
  'cases h, establish hr : $P$',
  '  left case hp',
  '    establish ha : $P$ | p',
  '    $P$ | ha',
  '  right case hq',
  '    establish hb : $P$ | q',
  '    $P$ | hb',
  '$P$ | hr'
 ].join('\\n');
 const session=createDraftSession();
 const original=session.evaluate(source,names,facts,{goal:'P'});
 assert.equal(original.complete,true);
 const edited='\\n'+source.replace('establish ha : $P$ | p','establish ha : $P$ | p2');
 const cached=session.evaluate(edited,names,facts,{goal:'P'});
 const cold=compileNaturalDraft(edited,names,facts,{goal:'P'});
 const stripReuse=({reusedRows,...result})=>result;
 assert.deepEqual(stripReuse(cached),stripReuse(cold),
  'rebased cached rows must have the same graph and source lines as a cold compile');
 assert.ok(cached.reusedRows>=2,
  'the unchanged right branch retains its local proof rows through the left edit and line shift');
});

test('same-typed disjunction sources have different branch cache scopes',()=>{
 const facts=new Map([['P','Prop'],['h','P ∨ P'],['j','P ∨ P']]);
 const names=[...facts.keys()];
 const source='cases h, establish hr : $P$\\n'+
  '  left case hp\\n    $P$ | hp\\n'+
  '  right case hq\\n    $P$ | hq\\n'+
  '$P$ | hr';
 const session=createDraftSession();
 const before=session.evaluate(source,names,facts,{goal:'P'});
 const changed=source.replace('cases h,','cases j,');
 const after=session.evaluate(changed,names,facts,{goal:'P'});
 const cold=compileNaturalDraft(changed,names,facts,{goal:'P'});
 const stripReuse=({reusedRows,...result})=>result;
 assert.deepEqual(stripReuse(after),stripReuse(cold));
 const beforeCase=before.graph.nodes.find(node=>node.kind==='cases');
 const afterCase=after.graph.nodes.find(node=>node.kind==='cases');
 assert.ok(beforeCase&&afterCase);
 assert.notEqual(beforeCase.branches[0].id,afterCase.branches[0].id,
  'the branch cache scope includes the resolved source object identity');
});

test('later target constraints invalidate cached element-operation candidates',()=>{
 const names=['hall','he'];
 const facts=new Map([['hall','∀ x : Nat, P x'],['he','∃ y : Nat, P y']]);
 const session=createDraftSession();
 const stripReuse=({reusedRows,...result})=>result;
 const evaluate=(input,goal)=>{
  const cached=session.evaluate(input,names,facts,{goal});
  const cold=compileNaturalDraft(input,names,facts,{goal});
  assert.deepEqual(stripReuse(cached),stripReuse(cold),
   'a cached operation interpretation must agree with a complete evaluation');
  return cached;
 };
 const universal=evaluate('take an element x satisfying $P(x)$\\n$P(x)$ | hall x','∀ x : Nat, P x');
 assert.equal(universal.rows[0].step.kind,'introduce');
 assert.equal(universal.rows[0].candidates[0].operation,'universal-introduction');
 const witness=evaluate('take an element x satisfying $P(x)$\\n$∀ y : Nat, P(y)$ | hall','∀ x : Nat, P x');
 assert.equal(witness.reusedRows,0,'a changed forward constraint invalidates the candidate-bearing prefix');
 assert.equal(witness.rows[0].step.kind,'obtain');
 assert.equal(witness.rows[0].candidates[0].operation,'existential-elimination');
 assert.equal(witness.rows[0].operationConstraint.status,'matched');
});

test('nested shadowed case sources preserve only semantically matching cached scopes',()=>{
 const facts=new Map([['P','Prop'],['h','(P ∨ P) ∨ (P ∨ P)'],['p','P']]);
 const names=[...facts.keys()];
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
 ].join('\\n');
 const session=createDraftSession();
 const before=session.evaluate(source,names,facts,{goal:'P'});
 assert.equal(before.complete,true,JSON.stringify(before.rows,null,2));
 const edited='\\n'+source.replace('        $P$ | hx','        $P$ | p');
 const cached=session.evaluate(edited,names,facts,{goal:'P'});
 const cold=compileNaturalDraft(edited,names,facts,{goal:'P'});
 const stripReuse=({reusedRows,...result})=>result;
 assert.deepEqual(stripReuse(cached),stripReuse(cold),
  'nested scoped identities and rebased source rows must match a cold compile');
 assert.ok(cached.reusedRows>=1,
  'an unchanged nested sibling or outer branch remains reusable after the local edit');
});