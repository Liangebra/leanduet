import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {lookupConceptResources} from '../web/typed-concept.mjs';
import {parseGFCitations} from '../web/gf-citations.mjs';
const resource=JSON.parse(fs.readFileSync(new URL('../integrations/mathgloss/reviewed.json',import.meta.url)));
test('MathGloss retains the source and does not invent an unavailable declaration',async()=>{
 const [c]=await lookupConceptResources(resource,'连续映射',async names=>{
  assert.deepEqual(names,['Continuous']);
  return {schema:1,format:'leanduet.declaration-signatures',entries:[{name:names[0],status:'missing'}]};
 });
 assert.equal(c.status,'unresolved');
 assert.equal(c.signature,null);
 assert.equal(c.entry.qid,'Q170058');
 assert.equal(c.revision,resource.revision);
 await assert.rejects(lookupConceptResources(resource,'连续映射',async()=>({entries:[]})),/mismatch/);
 assert.deepEqual(await lookupConceptResources(resource,'连续线性映射',assert.fail),[]);
});
test('GF retains competing readings and rejects expressions in premise slots',()=>{
 const read=(name,word)=>({name,args:[{name:'Named',args:[{name:JSON.stringify(word)}]}]});
 const grammar={concretes:{DuetChi:{parseString:()=>[
  read('LeftPart','h'),read('RightPart','h'),read('LeftPart','h a'),read('Unknown','h')]}}};
 assert.deepEqual(parseGFCitations(grammar,'zh','取 h 的一项'),[
  {rules:['And.left'],required:['h']},{rules:['And.right'],required:['h']}]);
});
