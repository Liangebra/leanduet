"""Native scope edits must agree with a fresh solver and preserve unrelated results."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
JS = r"""
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {nativeDocumentSession} from './web/native-document-session.mjs';
const python=process.argv[1];
const solve=plan=>{
 const p=spawnSync(python,['-c','import semantic,json,sys; print(json.dumps(semantic.draft_discourse(json.load(sys.stdin))))'],
  {input:JSON.stringify(plan),encoding:'utf8',maxBuffer:4*1024*1024});
 if(p.status!==0)throw Error(p.stderr||p.stdout||'Lean failed');
 return JSON.parse(p.stdout);
};
const s=nativeDocumentSession({environment:'pinned-ci-toolchain',solve});
const define=value=>({kind:'define',name:'n',type:'Nat',value});
const h={kind:'assume',name:'h',type:'0 = 0'};
const h1={kind:'assume',name:'h1',type:'n = 0'};
const h2={...h1,name:'h2'};
const set=bindings=>s.setScope('number',{bindings});
const make=(name,p)=>({name,imports:[],goal:p+' ∧ '+p,mode:'passage',
 request:{steps:[{rule:'And.intro',premises:[{kind:'formula',text:p},{kind:'formula',text:p}],conclusion:p+' ∧ '+p}]}});
const number=make('nativeDefinitionChange','n = 0');
const independent=make('nativeUnrelated','P');
s.setScope('independent',{bindings:[{kind:'given',name:'P',type:'Prop'},{kind:'assume',name:'hp',type:'P'}]});
set([define('0'),h]);s.setQuery('number','number',number);s.setQuery('independent','independent',independent);
const initial=await s.read('number');
assert.equal(initial.complete,true);assert.equal(initial.branch.steps[0].premiseDomains[0].length,1);
assert.ok(initial.candidates[0].context.find(d=>d.display==='n').value!==null);
const unchanged=await s.read('independent');
set([define('1'),h]);
const blocked=await s.read('number');
assert.equal(blocked.complete,false);assert.equal(blocked.branch.steps[0].premiseDomains[0].length,0);
assert.deepEqual(await s.read('independent'),unchanged);assert.equal(s.stats().started,3);
set([define('1'),h,h1]);
const recovered=await s.read('number');
assert.equal(recovered.complete,true);assert.equal(recovered.branch.steps[0].premiseDomains[0].length,1);
set([define('1'),h,h1,h2]);
const ambiguous=await s.read('number');
assert.equal(ambiguous.branch.steps[0].premiseDomains[0].length,2);
assert.ok(ambiguous.candidates.length>=2);
const cold=solve({...number,bindings:[define('1'),h,h1,h2]});
assert.deepEqual(ambiguous,cold);
assert.deepEqual(await s.read('independent'),unchanged);assert.equal(s.stats().started,5);
console.log('Native definition edits and negative premise lookups agree with cold replay; unrelated queries were reused.');
"""
subprocess.run(["node", "--input-type=module", "-e", JS, sys.executable], cwd=ROOT, check=True)
