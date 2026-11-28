import test from 'node:test';
import assert from 'node:assert/strict';
import {resolveIntent} from '../web/rule-intent.mjs';

test('submodule addition concept aliases map to one Mathlib declaration across languages',()=>{
  assert.equal(resolveIntent('submodule addition closure'),'Submodule.add_mem');
  assert.equal(resolveIntent('子模加法封闭性'),'Submodule.add_mem');
  assert.equal(resolveIntent('部分加群の加法に関する閉性'),'Submodule.add_mem');
});
