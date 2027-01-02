"""Run from a checkout with a matching Mathlib v4.19.0 Lake environment."""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = (HERE / 'Cases.lean').read_text()
CASES = SOURCE.strip().split('\n\n')
IMPORTS = CASES.pop(0)
DEPTHS = [5, 13, 7, 8, 8, 7]
start = monotonic()


def extract(cases, tmp):
    queries = []
    for case, depth in zip(cases, DEPTHS, strict=True):
        name = re.match(r'theorem (\w+)', case)[1]
        queries.append(f'#duet_proof_ir {name} "root{"/body" * depth}"')
    path = tmp / 'Read.lean'
    path.write_text('\n'.join(['import Lean', IMPORTS, *cases,
                    (ROOT / 'lean/Extract.lean').read_text(), *queries]))
    result = subprocess.run(['lake', 'env', 'lean', path], cwd=sys.argv[1],
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError('\n'.join(s for s in result.stdout.splitlines() if 'LEANDUET_JSON:' not in s))
    irs = [json.loads(s.split('LEANDUET_JSON:', 1)[1]) for s in result.stdout.splitlines()
           if 'LEANDUET_JSON:' in s]
    assert len(irs) == len(cases)
    return irs


def project(irs, after=None):
    return json.loads(subprocess.check_output(['node', HERE / 'replay.mjs'], text=True,
                      input=json.dumps(dict(irs=irs, after=after))))


with TemporaryDirectory() as directory:
    tmp = Path(directory)
    before = extract(CASES, tmp)
    rows = project(before)
    edited = [case.split(':=', 1)[0] + ':= ' + row['term']
              for case, row in zip(CASES, rows, strict=True)]
    records = project(before, extract(edited, tmp))
    print(json.dumps(dict(seconds=round(monotonic()-start, 2), records=records),
                     ensure_ascii=False, indent=2))
