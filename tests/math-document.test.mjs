import test from 'node:test';
import assert from 'node:assert/strict';
import {parseMathDocument,parseLatexPresentation,STARTER_DOCUMENT} from '../web/math-document.mjs';
import {parseLean,renderProse,EXAMPLES} from '../web/core.mjs';
import {snapshot,restore} from '../web/workspace.mjs';

test('Markdown and LaTeX document parser preserves the complete source and block order',()=>{
 const source='# Topology\n\n**Theorem.** A product $X_i$ is compact.\n\n$$\n\\prod_{i\\in I} X_i\n$$\n\n- arbitrary index set\n- compact factors\n';
 const doc=parseMathDocument(source);
 assert.equal(doc.source,source);
 assert.deepEqual(doc.blocks.map(block=>block.kind),['heading','paragraph','display-math','list']);
 assert.equal(doc.blocks[2].text,'\\prod_{i\\in I} X_i');
 assert.equal(doc.blocks[3].items.length,2);
});

test('inline display math at the start of a line is not dropped',()=>{
 const source='$$P \\to Q$$\n\n\\[R\\]\n\nText.';
 const doc=parseMathDocument(source);
 assert.equal(doc.blocks[0].text,'$$P \\to Q$$');
 assert.equal(doc.blocks[1].text,'\\[R\\]');
 assert.equal(doc.blocks[2].text,'Text.');
});
test('multiline display blocks retain their exact original delimiters and indentation',()=>{
 const source='  \\[\nP \\to Q\n  \\]  ';
 const block=parseMathDocument(source).blocks[0];
 assert.equal(block.kind,'display-math');
 assert.equal(block.open+block.text+block.close,source);
 assert.equal(block.open+'R'+block.close,'  \\[\nR\n  \\]  ');
});
test('an unclosed display delimiter remains visible as prose',()=>{
 const source='\\[\nP \\to Q';
 assert.equal(parseMathDocument(source).blocks[0].text,source);
});
test('Markdown parser keeps unsupported TeX as source instead of rejecting the document',()=>{
 const source='Let $\\mathcal{F}$ be a filter and $X_i$ a family.\n';
 const doc=parseMathDocument(source);
 assert.equal(doc.blocks[0].text,source.trimEnd());
});

test('presentation parser renders common topology notation without changing its authored source',()=>{
 const product=parseLatexPresentation('\\prod_{i\\in I} X_i');
 assert.equal(product.kind,'row');
 assert.deepEqual(product.children.map(node=>node.kind),['subscript','subscript']);
 assert.equal(product.children[0].base.text,'∏');
 assert.equal(product.children[0].sub.kind,'row');
 const family=parseLatexPresentation('\\mathcal{F}\\subseteq \\mathcal{P}(X)');
 assert.equal(family.kind,'row');
 assert.equal(family.children[0].kind,'styled');
 assert.equal(family.children[1].text,'⊆');
 const difference=parseLatexPresentation(String.raw`A \setminus B`);
 assert.equal(difference.children[1].text,'∖');
 assert.equal(parseLatexPresentation('\\frac{1}{n+1}').kind,'fraction');
 assert.equal(parseLatexPresentation('(X_i)^2').kind,'superscript');
 assert.throws(()=>parseLatexPresentation('\\begin{cases}x\\end{cases}'),/Unsupported LaTeX command/);
});

test('workspace round trip retains the authored math document independently of Lean drafts',()=>{
 const lean=EXAMPLES[0].source,prose=renderProse(parseLean(lean));
 const math='# A draft\n\n**Proof.** $$P \\to Q$$.\n';
 const data=snapshot({lean,prose},{lean,prose},'notes','draft',undefined,undefined,math);
 assert.equal(restore(JSON.parse(JSON.stringify(data))).mathDocument,math);
 assert.equal(restore({format:'leanduet-workspace',version:1,name:'old',base:{lean,prose},drafts:{lean,prose},notes:''}).mathDocument,undefined);
});

test('workspace rejects an oversized authored math document',()=>{
 const lean=EXAMPLES[0].source,prose=renderProse(parseLean(lean));
 const data=snapshot({lean,prose},{lean,prose},'','draft',undefined,undefined,'x'.repeat(262145));
 assert.throws(()=>restore(data),/oversized mathematical document/);
});
