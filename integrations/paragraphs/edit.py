"""Test document edits under the same pinned local Lean environment."""
import json
from pathlib import Path
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import semantic

start = monotonic()
definition = """**定义** originValue
定义类型：$Nat$。
定义值：$0$。
"""
use = """**定理** copyFact
给定 x：$Nat$。
假设 h：$x = originValue$。
证明目标：$x = originValue ∧ x = originValue$。

**证明**
应用 And.intro | | h h
"""
independent = """**定义** independent
定义类型：$Nat$。
定义值：$7$。
"""


def run(parts):
    src = '\n'.join(parts)
    plans = json.loads(subprocess.check_output(['node', '--input-type=module', '-e', """
import fs from 'node:fs';
import {nativeDocumentPlan} from './web/document-compiler.mjs';
console.log(JSON.stringify(nativeDocumentPlan(fs.readFileSync(0,'utf8')).plans));
"""], cwd=ROOT, text=True, input=src))
    result = semantic.draft_document(plans)
    statuses = [s['status'] for s in result['sections']]
    assert statuses == ['kernel-admitted'] * 3
    print(json.dumps(dict(input=src, output=[p['statement'] for p in plans], statuses=statuses),
                     ensure_ascii=False))
    return result['sections']


a = run([definition, use, independent])
b = run([definition, use.replace('x', 'point'), independent])
c = run([definition.replace('$0$', '$1$'), use.replace('x', 'point'), independent])
assert a[2] == b[2] == c[2]
assert a[0] == b[0] and b[0] != c[0]
assert a[1] != b[1]
print('Unrelated definition identical across all edits. Seconds:', round(monotonic()-start, 2))
