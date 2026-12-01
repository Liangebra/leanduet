"""Compile ordinary Chinese through the deterministic browser module, then Lean."""
import json
from pathlib import Path
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import server

source = r"""**定理** 设 \(P,Q,R\) 为命题，已知 \(P\lor Q\)、\(P\implies R\) 和 \(Q\implies R\)。则 \(R\) 成立。

**证明** 由析取命题分两种情形。若 \(P\) 成立，由 \(P\implies R\) 得 \(R\)。若 \(Q\) 成立，由 \(Q\implies R\) 同样得 \(R\)。故无论哪种情形，\(R\) 均成立。"""
js = "import {compileMathDocument} from './web/document-compiler.mjs'; console.log(JSON.stringify(compileMathDocument(process.argv[1])));"
result = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", js, source], cwd=ROOT, text=True, encoding="utf-8"))
assert result["readyToLoad"], result
verified = server.check_source_with_axioms(result["candidateSource"], ["duet_document_theorem"])
assert verified["status"] == "passed", verified
print("Chinese proof compiled through the existing scoped graph and Lean, without a model.")
