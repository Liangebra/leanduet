"""Freeze provider-free evidence from a trusted, pinned Lake project."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from server import project_benchmark_evidence


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path)
    parser.add_argument('selectors', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.output.exists():
        parser.error('Choose a new output file to preserve the initial extraction.')
    project = args.project.resolve()
    cases = json.loads(args.selectors.read_bytes())
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    adapter_files = ['server.py', 'semantic.py', 'lean/Extract.lean',
                     'lean/InfoTreeTrace.lean', 'scripts/benchmark_evidence.py']
    provenance = {
        'revision': revision,
        'sha256': {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in adapter_files},
        'lean': subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=project, text=True).strip(),
        'profile': 'native-occurrences-v2',
        'channels': ['imported-term', 'source-infotree', 'original-identifiers'],
        'limits': {'identifierObservations': 2048, 'depth': 64, 'nodesPerProof': 384, 'encodingDepth': 96,
                   'termBudget': 96000, 'typeBudget': 24000, 'batchHeartbeats': 8000000,
                   'buildSecondsPerModule': 300, 'batchSeconds': 180, 'traceSeconds': 300,
                   'batchBytes': 16 * 1024**2, 'traceBytesPerCase': 2 * 1024**2},
    }
    result = project_benchmark_evidence(project, cases)
    data = json.dumps(dict(result, provenance=provenance), ensure_ascii=False,
                      sort_keys=True, separators=(',', ':')).encode() + b'\n'
    with args.output.open('xb') as out:
        out.write(data)
    print(hashlib.sha256(data).hexdigest(), args.output)


if __name__ == '__main__':
    main()
