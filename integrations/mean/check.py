"""Check an isolated Mean export, document projection and native replay."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
with TemporaryDirectory() as directory:
    path = Path(directory) / "MeanDocument.lean"
    source = (HERE / "MeanFragment.lean").read_text() + (HERE / "example.lean.txt").read_text()
    path.write_text(source)
    result = subprocess.check_output(["lean", path], cwd=ROOT, text=True)
    records = [json.loads(l.split("LEANDUET_JSON:")[1]) for l in result.splitlines()
               if l.startswith("LEANDUET_JSON:")]
    assert len(records) == 4
    docs = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", """
import {meanDocument} from './web/document-compiler.mjs';
import fs from 'node:fs';
console.log(JSON.stringify(meanDocument(JSON.parse(fs.readFileSync(0,'utf8')))));
"""], input=json.dumps(records), cwd=ROOT, text=True))
    output = [source, "namespace CheckedAgain"]
    for r, doc in zip(records, docs, strict=True):
        name = r["name"]
        if r["kind"] == "definition":
            output.extend([doc["document"]["plans"][0]["statement"],
                           f"example : {name} = _root_.{name} := rfl"])
        else:
            assert doc["obligation"] == name
            output.append(f"example : {doc['goal']} := _root_.{name}")
        print(doc["source"])
    path.write_text("\n".join(output + ["end CheckedAgain"]))
    subprocess.run(["lean", path], cwd=ROOT, check=True)
