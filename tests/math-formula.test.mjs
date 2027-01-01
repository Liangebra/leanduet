import test from 'node:test';
import assert from 'node:assert/strict';
import {compileFormula,sameScopedFormula,toScopedSemantics,toScopedSemanticsInContext,toScopedSemanticsFromJudgment,reindexScopedSemanticsContext} from '../web/math-formula.mjs';
test('math expression grammar preserves precedence and binder structure',()=>{
 assert.equal(compileFormula(String.raw`$b = a$`).lean,'(b = a)');
 assert.equal(compileFormula(String.raw`P \land Q \to R`).lean,'((P ∧ Q) → R)');
 assert.equal(compileFormula(String.raw`\forall n : \mathbb{N}, P(n)`).lean,'(∀ n : Nat, (P n))');
 assert.equal(compileFormula(String.raw`\frac{a+b}{c} = d`).lean,'(((a + b) / c) = d)');
 assert.equal(compileFormula('f(g(x), y) = z').lean,'((f (g x) y) = z)');
});
test('Lean syntax accepts namespace-qualified references while presentation syntax stays narrow',()=>{
 assert.equal(compileFormula('P (Nat.succ n)',{syntax:'lean'}).lean,'(P (Nat.succ n))');
 assert.throws(()=>compileFormula('P (Nat.succ n)'));
});
test('unsupported, ambiguous and malformed formulas fail rather than guess',()=>{
 for(const t of ['2x','a < b < c',String.raw`\unknown{x}`,'a = (b','by exact h','a; b','x_{i}'])assert.throws(()=>compileFormula(t),undefined,t);
});

test('canonical scoped view is invariant under alpha-renaming but not capture',()=>{
 const a=compileFormula(String.raw`\forall x : \mathbb{N}, P(x)`).scoped;
 const b=compileFormula(String.raw`\forall y : \mathbb{N}, P(y)`).scoped;
 const c=compileFormula(String.raw`\forall y : \mathbb{N}, P(x)`).scoped;
 assert.deepEqual(a,b);assert.notDeepEqual(a,c);
 const nested=compileFormula(String.raw`\forall x : \mathbb{N}, \exists y : \mathbb{N}, x = y`).scoped;
 assert.equal(nested.body.body.left.index,1);assert.equal(nested.body.body.right.index,0);
});

test('the built-in Lean negation spelling has one scoped form',()=>{
 assert.equal(sameScopedFormula('Not P','¬ P'),true);
 assert.equal(sameScopedFormula('Not (P ∧ Q)','¬ (P ∧ Q)'),true);
 assert.equal(sameScopedFormula('P','False'),false);
});

test('Lean quantifier groups become nested binders with stable object references',()=>{
 const text='∀ (A : List Nat) (P : Nat → Prop), ∀ (x : Nat), x ∈ A → P x';
 const target=compileFormula(text,{syntax:'lean'});
 assert.equal(target.scoped.kind,'binder');
 assert.equal(target.scoped.body.kind,'binder');
 assert.equal(target.scoped.body.body.kind,'binder');
 const body=target.scoped.body.body.body;
 assert.equal(body.left.left.index,0,'x refers to the innermost binder');
 assert.equal(body.left.right.index,2,'A refers across x and P to the outer binder');
 assert.equal(body.right.fn.index,1,'P keeps a distinct binder identity from A and x');
 assert.deepEqual(compileFormula(target.lean,{syntax:'lean'}).scoped,target.scoped);
 assert.throws(()=>compileFormula(text),/(Expected|Unsupported)/,'presentation syntax does not accept Lean binder groups');
 const groupedNames=compileFormula('∀ (x y : Nat), R x y',{syntax:'lean'});
 assert.equal(groupedNames.scoped.body.kind,'binder');
 assert.equal(groupedNames.scoped.body.body.args[0].index,1);
 assert.equal(groupedNames.scoped.body.body.args[1].index,0);
 assert.throws(()=>compileFormula('∀ (x y : x), R x y',{syntax:'lean'}),/capture/);
 const untyped=compileFormula('∀ x y, R x y',{syntax:'lean'});
 assert.equal(untyped.scoped.body.body.args[0].index,1);
 assert.equal(untyped.scoped.body.body.args[1].index,0);
});
test('Lean targets accept Prop and Type as binder sorts without widening math input',()=>{
 const target=compileFormula('∀ (P : Nat → Prop), ∀ (x : Nat), P x',{syntax:'lean'});
 assert.equal(target.lean,'(∀ P : (Nat → Prop), (∀ x : Nat, (P x)))');
 assert.equal(target.scoped.domain.left.name,'Nat');
 assert.equal(target.scoped.domain.right.name,'Prop');
 assert.throws(()=>compileFormula('∀ (P : Nat → Prop), ∀ (x : Nat), P x'));
 assert.equal(compileFormula('∀ (α : Type), α → α',{syntax:'lean'}).lean,'(∀ α : Type, (α → α))');
});

test('bounded quantifiers preserve membership and reject capture',()=>{
 assert.equal(compileFormula('\\forall x \\in S, P(x)').lean,'(∀ x, (x ∈ S) → (P x))');
 assert.equal(compileFormula('\\exists x \\in S, P(x)').lean,'(∃ x, (x ∈ S) ∧ (P x))');
 assert.throws(()=>compileFormula('∀ x ∈ f(x), P(x)'));
});

test('set intersection and union bind inside membership and subset relations',()=>{
 const intersection=compileFormula(String.raw`x \in A \cap B`);
 assert.equal(intersection.lean,'(x ∈ (A ∩ B))');
 assert.deepEqual(intersection.scoped,{kind:'binary',op:'∈',left:{kind:'free',name:'x'},right:{kind:'binary',op:'∩',left:{kind:'free',name:'A'},right:{kind:'free',name:'B'}}});
 assert.equal(compileFormula(String.raw`A \cap B \subseteq C`).lean,'((A ∩ B) ⊆ C)');
 assert.equal(compileFormula(String.raw`A \cup B \cap C`).lean,'(A ∪ (B ∩ C))');
 assert.equal(compileFormula(String.raw`a + b \cap c`).lean,'(a + (b ∩ c))');
 assert.equal(compileFormula(String.raw`A \cup B + C`).lean,'((A ∪ B) + C)','equal-precedence Lean operators associate to the left');
 assert.equal(compileFormula(String.raw`a + b * c`).lean,'(a + (b * c))');
 for(const input of [String.raw`x \in A \cap B`,String.raw`A \cup B \subseteq C`])
  assert.deepEqual(compileFormula(compileFormula(input).lean,{syntax:'lean'}).scoped,compileFormula(input).scoped,input);
});

test('set difference in ordinary LaTeX maps to Lean set-difference notation',()=>{
 const difference=compileFormula(String.raw`(A \setminus B) \cap C`);
 assert.equal(difference.lean,'((A \\ B) ∩ C)');
 assert.equal(difference.scoped.op,'∩');
 assert.equal(difference.scoped.left.op,'\\');
 assert.deepEqual(compileFormula(difference.lean,{syntax:'lean'}).scoped,difference.scoped);
});

test('function composition follows Lean precedence and round-trips through the scoped AST',()=>{
 const composition=compileFormula('g ∘ f');
 assert.equal(composition.lean,'(g ∘ f)');
 assert.deepEqual(composition.scoped,{kind:'binary',op:'∘',left:{kind:'free',name:'g'},right:{kind:'free',name:'f'}});
 const nested=compileFormula('h ∘ g ∘ f');
 assert.equal(nested.lean,'(h ∘ (g ∘ f))','Lean composition is right-associative');
 assert.deepEqual(compileFormula(nested.lean,{syntax:'lean'}).scoped,nested.scoped);
 assert.equal(compileFormula('Continuous (g ∘ f)').lean,'(Continuous (g ∘ f))');
});

test('set image uses Lean precedence and retains its operation in the scoped tree',()=>{
 const image=compileFormula("f '' s");
 assert.equal(image.lean,"(f '' s)");
 assert.deepEqual(image.scoped,{kind:'binary',op:"''",left:{kind:'free',name:'f'},right:{kind:'free',name:'s'}});
 assert.equal(compileFormula("f '' s ∩ t").lean,"((f '' s) ∩ t)");
 assert.equal(compileFormula("f '' (s ∩ t)").lean,"(f '' (s ∩ t))");
 assert.equal(compileFormula("f' '' s").lean,"(f' '' s)",'prime-suffixed identifiers remain separate from the image token');
 assert.deepEqual(compileFormula(image.lean,{syntax:'lean'}).scoped,image.scoped);
});

test('Lean presentation round trips preserve application and binder structure',()=>{
 for(const input of ['P(x)','f(g(x), y)=z','f(x)(y)','∀ x : Nat, P(x)','∀ x ∈ S, P(x)','∃ x ∈ S, P(x)','∀ S : Set, ∀ x ∈ S, P(x)']){
  const math=compileFormula(input);
  assert.deepEqual(compileFormula(math.lean,{syntax:'lean'}).scoped,math.scoped,input);
 }
 assert.throws(()=>compileFormula('P x'));
 assert.throws(()=>compileFormula('f (x,y)',{syntax:'lean'}));
});


test('bounded scoped semantic projection retains typed constructors and bound identity',()=>{
 const projected=toScopedSemantics('∀ n : Nat, ∀ m : Nat, n + m = n + m');
 const v1={kind:'var',index:1},v0={kind:'var',index:0};
 const sum={kind:'add',left:v1,right:v0};
 assert.deepEqual(projected,{
  schema:'leanduet.scoped-semantics.formula',
  version:1,
  contextSize:0,
  formula:{kind:'all',body:{kind:'all',body:{kind:'equal',left:sum,right:sum}}}
 });
 const alpha=toScopedSemantics('∀ i : Nat, ∀ j : Nat, i + j = i + j');
 assert.deepEqual(projected,alpha);
 const shadow=toScopedSemantics('∀ n : Nat, ∀ n : Nat, n = n');
 const fresh=toScopedSemantics('∀ outer : Nat, ∀ inner : Nat, inner = inner');
 assert.deepEqual(shadow,fresh);
 assert.notDeepEqual(shadow,projected);
 const existential=toScopedSemantics('∃ n : Nat, n + 0 = n');
 assert.deepEqual(existential.formula,{
  kind:'exists',body:{kind:'equal',
   left:{kind:'add',left:{kind:'var',index:0},right:{kind:'zero'}},
   right:{kind:'var',index:0}}
 });
 const mixed=toScopedSemantics('∀ n : Nat, ∃ n : Nat, n = n');
 assert.deepEqual(mixed.formula,{kind:'all',body:{kind:'exists',body:{kind:'equal',
  left:{kind:'var',index:0},right:{kind:'var',index:0}}}});
});

test('typed projection supports disjunction, intuitionistic negation and equivalence',()=>{
 const closed=toScopedSemantics(String.raw`\forall n : \mathbb{N}, (n = 0 \lor n = n) \iff \neg (n = 0)`);
 const v={kind:'var',index:0},z={kind:'zero'};
 const eq0={kind:'equal',left:v,right:z};
 assert.deepEqual(closed.formula,{kind:'all',body:{kind:'equiv',
  left:{kind:'disj',left:eq0,right:{kind:'equal',left:v,right:v}},
  right:{kind:'neg',body:eq0}
 }});
 const notAlias=toScopedSemantics('∀ (n : Nat), Not (n = 0)',{syntax:'lean'});
 assert.deepEqual(notAlias.formula,{kind:'all',body:{kind:'neg',body:eq0}});
 const context=[{id:'object-x',name:'x',type:'Nat'}];
 const local=toScopedSemanticsInContext('(x = 0 ∨ x = x) ↔ ¬ (x = 0)',{context});
 assert.deepEqual(local.formula,{kind:'equiv',
  left:{kind:'disj',left:{kind:'equal',left:v,right:z},right:{kind:'equal',left:v,right:v}},
  right:{kind:'neg',body:{kind:'equal',left:v,right:z}}
 });
});

test('scoped semantic projection reports unsupported mathematics instead of guessing',()=>{
 const cases=[
  ['∀ n : Nat, P(n)','unsupported-predicate'],
  ['∀ n, n = n','missing-domain-annotation'],
  ['∃ n, n = n','missing-domain-annotation'],
  ['∀ n : Nat, n = 1','unsupported-literal'],
  ['∀ n : Int, n = n','unsupported-binder-domain'],
  ['∃ n : Int, n = n','unsupported-binder-domain']
 ];
 for(const [formula,code] of cases)
  assert.throws(()=>toScopedSemantics(formula),error=>error?.name==='ScopedSemanticsError'&&error.code===code,formula);
});


test('typed local contexts preserve object identity and use context-relative indices',()=>{
 const context=[
  {id:'object-x',name:'x',type:'Nat'},
  {id:'object-y',name:'y',type:'Nat'}
 ];
 const projected=toScopedSemanticsInContext('x + y = y + x',{context});
 assert.equal(projected.schema,'leanduet.scoped-semantics.formula-context');
 assert.equal(projected.version,1);
 assert.equal(projected.contextSize,2);
 assert.deepEqual(projected.context,context);
 assert.deepEqual(projected.formula,{
  kind:'equal',
  left:{kind:'add',left:{kind:'var',index:1},right:{kind:'var',index:0}},
  right:{kind:'add',left:{kind:'var',index:0},right:{kind:'var',index:1}}
 });
 const underBinder=toScopedSemanticsInContext('∀ x : Nat, x + y = y + x',{context});
 assert.deepEqual(underBinder.formula,{
  kind:'all',
  body:{
   kind:'equal',
   left:{kind:'add',left:{kind:'var',index:0},right:{kind:'var',index:1}},
   right:{kind:'add',left:{kind:'var',index:1},right:{kind:'var',index:0}}
  }
 });
});

test('typed local context separates stable ids from display names',()=>{
 const before=toScopedSemanticsInContext('x = x',{
  context:[{id:'same-object',name:'x',type:'Nat'}]
 });
 const after=toScopedSemanticsInContext('renamed = renamed',{
  context:[{id:'same-object',name:'renamed',type:'Nat'}]
 });
 assert.equal(before.context[0].id,after.context[0].id);
 assert.notEqual(before.context[0].name,after.context[0].name);
 assert.deepEqual(before.formula,after.formula);
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:[
  {id:'first-x',name:'x',type:'Nat'},
  {id:'second-x',name:'x',type:'Nat'}
 ]}),error=>error?.code==='ambiguous-context-name');
});

test('typed local context rejects missing identities and unsupported declarations',()=>{
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:[
  {id:'x',name:'x',type:'Int'}
 ]}),error=>error?.code==='unsupported-context-type');
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:[
  {id:'',name:'x',type:'Nat'}
 ]}),error=>error?.code==='invalid-context-entry');
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:[
  {id:'x',name:'x',type:'Nat'},
  {id:'x',name:'y',type:'Nat'}
 ]}),error=>error?.code==='duplicate-context-id');
 assert.throws(()=>toScopedSemanticsInContext('z = z',{context:[
  {id:'x',name:'x',type:'Nat'}
 ]}),error=>error?.code==='unresolved-free-name');
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:[
  {id:'nat-object',name:'Nat',type:'Nat'}
 ]}),error=>error?.code==='reserved-context-name');
});

const n=s=>[[],'str',s];
const checkedJudgment={schema:1,format:'leanduet.kernel-judgment',declaration:n('context_bridge'),path:'root/body/body',universes:[],judgment:{
 kind:'expression',
 context:[
  {slot:0,name:n('x'),display:'x',binder:'explicit',internal:false,type:['const',n('Nat'),[]],value:null},
  {slot:1,name:n('y'),display:'y',binder:'explicit',internal:false,type:['const',n('Nat'),[]],value:null}
 ],
 term:['local',1],type:['const',n('Nat'),[]],formula:null,
 roundTrip:{checked:true,shapePreserved:true,encodingPreserved:true,typeDefEq:true,freshContextChecked:true,mode:'same-environment-fresh-context'}
}};
test('a checked Lean judgment supplies the exact Nat context for browser projection',()=>{
 const projection=toScopedSemanticsFromJudgment('x + y = y + x',{leanIR:checkedJudgment});
 assert.equal(projection.schema,'leanduet.scoped-semantics.formula-context');
 assert.deepEqual(projection.context,[
  {id:'context_bridge:root/body/body:slot:0',name:'x',type:'Nat'},
  {id:'context_bridge:root/body/body:slot:1',name:'y',type:'Nat'}
 ]);
 assert.deepEqual(projection.formula,toScopedSemanticsInContext('x + y = y + x',{context:[
  {id:'x',name:'x',type:'Nat'},{id:'y',name:'y',type:'Nat'}
 ]}).formula);
 assert.equal(projection.formula.left.left.index,1);
 assert.equal(projection.formula.left.right.index,0);
});


test('context reindexing follows stable ids across reordering and display renaming',()=>{
 const originalContext=[
  {id:'object-x',name:'x',type:'Nat'},
  {id:'object-y',name:'y',type:'Nat'}
 ];
 const source=toScopedSemanticsInContext('x + y = x',{context:originalContext});
 const renamedReorderedContext=[
  {id:'object-y',name:'v',type:'Nat'},
  {id:'object-x',name:'u',type:'Nat'}
 ];
 const moved=reindexScopedSemanticsContext(source,{context:renamedReorderedContext});
 const parsedAgain=toScopedSemanticsInContext('u + v = u',{context:renamedReorderedContext});
 assert.deepEqual(moved,parsedAgain);
 assert.equal(source.formula.left.left.index,1);
 assert.equal(moved.formula.left.left.index,0);
 assert.equal(moved.context[0].id,'object-y');
});

test('context reindexing keeps binder indices fixed and shifts only outer context slots',()=>{
 const beforeContext=[
  {id:'object-x',name:'x',type:'Nat'},
  {id:'object-y',name:'y',type:'Nat'}
 ];
 const afterContext=[beforeContext[1],beforeContext[0]];
 const source=toScopedSemanticsInContext('∀ z : Nat, x + z = y',{context:beforeContext});
 const moved=reindexScopedSemanticsContext(source,{context:afterContext});
 const expected=toScopedSemanticsInContext('∀ z : Nat, x + z = y',{context:afterContext});
 assert.deepEqual(moved,expected);
 assert.equal(moved.formula.body.left.right.index,0,'the bound z stays at index zero');
 assert.equal(moved.formula.body.left.left.index,1,'the x context slot follows its stable id');
 assert.equal(moved.formula.body.right.index,2,'the y context slot is shifted across the binder');
});

test('context reindexing rejects changed identity sets, malformed projections, and unsupported types',()=>{
 const source=toScopedSemanticsInContext('x = x',{context:[{id:'object-x',name:'x',type:'Nat'}]});
 assert.throws(()=>reindexScopedSemanticsContext(source,{context:[{id:'object-y',name:'y',type:'Nat'}]}),
  error=>error?.name==='ScopedSemanticsError'&&error.code==='context-identity-mismatch');
 assert.throws(()=>reindexScopedSemanticsContext({...source,contextSize:0},{context:source.context}),
  error=>error?.name==='ScopedSemanticsError'&&error.code==='invalid-context-size');
 assert.throws(()=>reindexScopedSemanticsContext(source,{context:[{id:'object-x',name:'x',type:'Int'}]}),
  error=>error?.name==='ScopedSemanticsError'&&error.code==='unsupported-context-type');
 assert.throws(()=>reindexScopedSemanticsContext({...source,version:2},{context:source.context}),
  error=>error?.name==='ScopedSemanticsError'&&error.code==='unsupported-context-projection');
});

test('equivalence accepts relational propositions without accepting chained comparisons',()=>{
 const formula=compileFormula(String.raw`y \in S \iff \exists x : A, x \in T \land f(x) = y`,{syntax:'lean'});
 assert.equal(formula.ast.op,'↔');
 assert.equal(formula.ast.left.op,'∈');
 assert.equal(formula.ast.right.op,'∃');
 assert.deepEqual(compileFormula(formula.lean,{syntax:'lean'}).scoped,formula.scoped);
 assert.throws(()=>compileFormula('a < b < c'),/Chained relations/);
 assert.throws(()=>compileFormula('P ↔ Q ↔ R'),/Chained relations/);
});

test('typed contexts reject missing slots even when the formula does not reference them',()=>{
 const x={id:'object-x',name:'x',type:'Nat'};
 const sparse=[x,,];
 const invalid=error=>error?.name==='ScopedSemanticsError'&&error.code==='invalid-context-entry';
 assert.throws(()=>toScopedSemanticsInContext('True',{context:sparse}),invalid);
 assert.throws(()=>toScopedSemanticsInContext('x = x',{context:sparse}),invalid);
 const source=toScopedSemanticsInContext('True',{context:[x,{id:'object-y',name:'y',type:'Nat'}]});
 assert.throws(()=>reindexScopedSemanticsContext(source,{context:sparse}),invalid);
 assert.throws(()=>reindexScopedSemanticsContext({...source,context:sparse},{context:source.context}),invalid);
});

test('stable-ID reindexing is total on supported logical connectives under mixed binders',()=>{
 const context=[{id:'x',name:'x',type:'Nat'},{id:'y',name:'y',type:'Nat'}];
 const reversed=[{...context[1],name:'v'},{...context[0],name:'u'}];
 const input='∀ z : Nat, ∃ w : Nat, (x + z = y ∨ w = x) ↔ ¬ (y = z)';
 const source=toScopedSemanticsInContext(input,{context});
 const moved=reindexScopedSemanticsContext(source,{context:reversed});
 assert.deepEqual(moved,toScopedSemanticsInContext('∀ z : Nat, ∃ w : Nat, (u + z = v ∨ w = u) ↔ ¬ (v = z)',{context:reversed}));
 assert.deepEqual(reindexScopedSemanticsContext(moved,{context}),source);
 assert.deepEqual(reindexScopedSemanticsContext(source,{context}),source);
 const invalid=structuredClone(source);
 invalid.formula.body.body.right.body.left.index=99;
 assert.throws(()=>reindexScopedSemanticsContext(invalid,{context:reversed}),error=>error?.code==='invalid-context-index');
});
