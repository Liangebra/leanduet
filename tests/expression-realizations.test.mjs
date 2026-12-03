import test from 'node:test';
import assert from 'node:assert/strict';
import {compileFormula} from '../web/math-formula.mjs';
test('traditional preimage is explicit about its interpretation',()=>{
 const s='f^{-1}(A \\cap B) = f^{-1}(A) \\cap f^{-1}(B)';
 assert.throws(()=>compileFormula(s),/Ambiguous inverse/);
 const result=compileFormula(s,{preimageNotation:true});
 assert.equal(result.lean,"((f ⁻¹' (A ∩ B)) = ((f ⁻¹' A) ∩ (f ⁻¹' B)))");
 assert.deepEqual(compileFormula(result.lean,{syntax:'lean'}).scoped,result.scoped);
 assert.equal(compileFormula('f \\preimage (A \\cap B)').lean,"(f ⁻¹' (A ∩ B))");
 assert.equal(compileFormula('a^2').lean,'(a ^ 2)');
});
