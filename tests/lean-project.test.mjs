import test from 'node:test';
import assert from 'node:assert/strict';
import {findDeclarationRange,indexLeanProject,scanLeanFile} from '../web/lean-project.mjs';

function file(path,source){return {name:path.split('/').at(-1),webkitRelativePath:'sample/'+path,size:Buffer.byteLength(source),text:async()=>source};}

test('project scanner ignores nested comments and strings and distinguishes declaration roles',()=>{
 const source=`import Mathlib
/- theorem hidden : True := by trivial
   /- def alsoHidden := 2 -/
-/
namespace Topology
def marker := "theorem inString : True := by trivial"
theorem compact_thing (X : Type) : True := by
  trivial
axiom choice_assumption : True
theorem unfinished : True := by
  sorry
end Topology
`;
 const result=scanLeanFile(source,'src/Topology.lean');
 assert.equal(result.imports[0].module,'Mathlib');
 assert.deepEqual(result.declarations.map(row=>row.qualifiedName),['Topology.marker','Topology.compact_thing','Topology.choice_assumption','Topology.unfinished']);
 assert.deepEqual(result.declarations.map(row=>row.role),['definition','theorem','assumption','theorem']);
 assert.equal(result.declarations.at(-1).incomplete,true);
 assert.match(result.declarations[1].sourceStatus,/not Lean-checked/);
 const range=findDeclarationRange(source,result.declarations[1]);
 assert.ok(source.slice(range.start,range.end).startsWith('theorem compact_thing'));
 assert.ok(!source.slice(range.start,range.end).includes('axiom choice_assumption'));
});

test('folder indexing reads Lake metadata, resolves in-project imports and omits dependency caches',async()=>{
 const items=[
  file('lean-toolchain','leanprover/lean4:v4.37.0-rc1\n'),
  file('lakefile.toml','name = "sample"\n'),
  file('lake-manifest.json',JSON.stringify({packages:[{name:'mathlib',type:'git',url:'https://example.invalid/mathlib',rev:'abc123'}]})),
  file('src/Main.lean','import Sample.Core\ntheorem main_result : True := by\n  trivial\n'),
  file('src/Sample/Core.lean','namespace Sample\ndef helper := True\nend Sample\n'),
  file('.lake/packages/mathlib/Mathlib/Topology/Compact.lean','axiom cached : True'),
  file('README.md','# Sample project'),
 ];
 const progress=[];const result=await indexLeanProject(items,{onProgress:event=>progress.push(event)});
 assert.equal(result.rootName,'sample');
 assert.equal(result.metadata.toolchain,'leanprover/lean4:v4.37.0-rc1');
 assert.equal(result.metadata.lakefile,'lakefile.toml');
 assert.equal(result.metadata.dependencies[0].name,'mathlib');
 assert.equal(result.summary.leanFiles,2);
 assert.ok(result.tree.some(item=>item.path==='README.md'&&item.type==='file'));
 assert.ok(!result.leanPaths.some(path=>path.startsWith('.lake/')));
 const mainImport=result.imports.find(item=>item.module==='Sample.Core');
 assert.equal(mainImport.resolved,'src/Sample/Core.lean');
 assert.equal(result.declarations.find(row=>row.name==='main_result').role,'theorem');
 assert.equal(progress.length,2);
});

test('project scanner and index enforce file-size limits without reading truncated source',async()=>{
 const oversized=file('src/Large.lean','');oversized.size=9*1024*1024;oversized.text=async()=>{throw Error('must not read oversized source');};
 const result=await indexLeanProject([oversized]);
 assert.equal(result.summary.leanFiles,1);
 assert.deepEqual(result.declarations,[]);
 assert.match(result.fileSummaries[0].skipped,/8 MiB/);
});

test('scanning modern module imports and inline attributes preserves source coordinates',()=>{
 const source=[
  'module','public import Work.Shared','namespace Outer','section Local',
  '@[simp] @[deprecated other (since := "a ] in the string")] theorem inner : True := trivial',
  'end Local','theorem _root_.elsewhere : True := trivial','end',
  'public theorem noNamespace : True := trivial',
 ].join('\n');
 const result=scanLeanFile(source,'Work.lean');
 assert.deepEqual(result.imports,[{module:'Work.Shared',line:2}]);
 assert.deepEqual(result.declarations.map(row=>[row.qualifiedName,row.line]),[
  ['Outer.inner',5],['elsewhere',7],['noNamespace',9]
 ]);
 assert.match(source.slice(result.declarations[0].start),/^@\[simp\]/);
});

test('module imports separate direct and indirect paths even with cycles',async()=>{
 const {moduleDependencies}=await import('../web/lean-project.mjs');
 const imports=[['a','b'],['b','c'],['c','a'],['b','d'],['a','d']].map(([path,resolved])=>({path,resolved}));
 assert.deepEqual(moduleDependencies(imports,'a'),{direct:['b','d'],indirect:['c']});
});
