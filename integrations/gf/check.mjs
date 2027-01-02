import assert from 'node:assert/strict';
import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {renderGFCitation,parseGFCitations} from '../../web/gf-citations.mjs';
const {fromJSON}=await import(pathToFileURL(process.argv[2]));
const grammar=fromJSON(JSON.parse(fs.readFileSync(new URL('Duet.json',import.meta.url))));
for(const lang of ['zh','en']){
 for(const [rule,labels] of [['Or.inl', ['h']],['Or.inr', ['h']],['Iff.mp', ['h', 'k']],['Iff.mpr', ['h', 'k']],['False.elim', ['h']],['Continuous.comp', ['h', 'k']],['IsCompact.image', ['h', 'k']],['IsCompact.union', ['h', 'k']],['le_trans', ['h', 'k']],['Eq.trans',['hab','hbc']],['Eq.symm',['h']],['And.left',['h']],
    ['And.right',['h']],['And.intro',['h','h']]]){
  const text=renderGFCitation(grammar,lang,{rule,premises:labels.map(label=>({label}))});
  assert.deepEqual(parseGFCitations(grammar,lang,text),[{rules:[rule],required:labels}]);
  console.log(text);
 }
}
assert.deepEqual(parseGFCitations(grammar,'zh','取 h 的一项'),[{rules:['And.left','And.right'],required:['h']}]);
assert.deepEqual(parseGFCitations(grammar,'en','take a conjunct of h'),[{rules:['And.left','And.right'],required:['h']}]);
