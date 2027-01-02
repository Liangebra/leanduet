import fs from 'node:fs';
import assert from 'node:assert/strict';
import {proofParagraph,stageParagraph,verifyParagraph} from '../../web/proof-paragraph.mjs';
const {irs,after}=JSON.parse(fs.readFileSync(0,'utf8'));
const records=irs.map((ir,i)=>{
 const view=proofParagraph(ir);
 const lines=view.rows.map(r=>r.text);
 const candidate=stageParagraph(view,lines);
 const en=proofParagraph(ir,{lang:'en'});
 assert.equal(stageParagraph(en,en.rows.map(r=>r.text)).term,candidate.term);
 const result=after&&verifyParagraph(view,candidate,after[i]);
 if(after)assert.equal(result.routePreserved,true);
 return {name:ir.declaration[2],dependencies:view.dependencies,lines,zh:view.rows.map(r=>r.prose),
  term:candidate.term,replay:result};
});
console.log(JSON.stringify(records));
