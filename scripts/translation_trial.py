"""Run reproducible, opt-in translation trials with a real configured provider.

Generation never executes returned Lean. Verification is a separate command
after review; this tool is not a sandbox. Results stay on the local machine.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import semantic
import server


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def write_new(path, value):
    with path.open("x", encoding="utf-8") as handle:
        json.dump(value, handle, ensure_ascii=False, indent=2)
        handle.write("\n")


def discourse(source):
    module = (ROOT / "web" / "math-discourse.mjs").as_uri()
    js = (
        "import {readFileSync} from 'node:fs';"
        "const {analyzeMathDocument}=await import(process.argv[1]);"
        "const a=analyzeMathDocument(readFileSync(0,'utf8'));"
        "console.log(JSON.stringify(a));"
    )
    output = subprocess.run(["node", "--input-type=module", "-e", js, module],
                            input=source, capture_output=True, encoding="utf-8",
                            check=True, timeout=30)
    return json.loads(output.stdout)


def provider_info():
    model = os.getenv("LEANDUET_AI_MODEL")
    if not os.getenv("LEANDUET_AI_URL") or not model:
        raise ValueError("Configure LEANDUET_AI_URL and LEANDUET_AI_MODEL first.")
    return {"model": model, "kind": "configured-provider; identity not independently attested"}


def trial_base(kind, provider):
    return {"schema": 1, "kind": kind, "provider": provider,
            "fidelityStatus": "unreviewed", "manualReview": {
                "statement": None, "proofRoute": None,
                "assumptions": None, "intermediateInferences": None,
                "sourceCorrespondence": None, "notes": "",
            }}


def author_trial(document, project, output):
    provider = provider_info()
    # Decode bytes explicitly: do not normalize CRLF before computing offsets.
    source = document.read_bytes().decode("utf-8")
    analysis = discourse(source)
    started = time.monotonic()
    result = server.ai_formalize_math_document(source, analysis, project)
    candidate = result["candidateSource"]
    report = {**trial_base("prose-to-lean", provider), "source": source,
              "sourceSha256": digest(source), "candidateSha256": digest(candidate),
              "project": str(project) if project else None,
              "generationSeconds": round(time.monotonic() - started, 3),
              "result": result}
    write_new(output, report)
    return report


def reading_trial(project, path, declaration, output):
    provider = provider_info()
    raw = (project / path).read_bytes()
    source_hash = hashlib.sha256(raw).hexdigest()
    started = time.monotonic()
    context = semantic.project_narrative_context(project, path, declaration, source_hash)
    extraction_seconds = time.monotonic() - started
    started = time.monotonic()
    result = server.ai_project_narrative(context)
    report = {**trial_base("lean-to-prose", provider), "context": context,
              "extractionSeconds": round(extraction_seconds, 3),
              "generationSeconds": round(time.monotonic() - started, 3),
              "result": result}
    write_new(output, report)
    return report


def verify_trial(report_path, output, project):
    report = json.loads(report_path.read_text(encoding="utf-8"))
    if report.get("schema") != 1 or report.get("kind") != "prose-to-lean":
        raise ValueError("Expected an original prose-to-Lean trial report.")
    result = report["result"]
    candidate = result["candidateSource"]
    if digest(report["source"]) != report["sourceSha256"] or digest(candidate) != report["candidateSha256"]:
        raise ValueError("Trial input or candidate changed; preserve the original report.")
    if not result.get("readyToLoad") or not candidate.strip():
        raise ValueError("The original trial produced no loadable candidate.")
    names = semantic._project_declaration_names(candidate)
    if names != [item["name"] for item in result["declarations"]]:
        raise ValueError("The current candidate declaration list disagrees with its original audit list.")
    started = time.monotonic()
    verification = server.check_source_with_axioms(candidate, names, project)
    checked = {"schema": 1, "kind": "lean-verification",
               "sourceSha256": report["sourceSha256"], "candidateSha256": report["candidateSha256"],
               "project": str(project) if project else None,
               "verificationSeconds": round(time.monotonic() - started, 3),
               "verification": verification, "fidelityStatus": "unreviewed",
               "manualReview": report["manualReview"]}
    write_new(output, checked)
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    author = commands.add_parser("author")
    author.add_argument("document", type=Path)
    author.add_argument("--project", type=Path)
    read = commands.add_parser("read")
    read.add_argument("--project", type=Path, required=True)
    read.add_argument("--path", required=True)
    read.add_argument("--declaration", required=True)
    check = commands.add_parser("verify")
    check.add_argument("report", type=Path)
    check.add_argument("--project", type=Path)
    for command in (author, read, check):
        command.add_argument("--output", type=Path, required=True)
    for command in (author, read):
        command.add_argument("--send-to-provider", action="store_true", required=True,
                             help="Consent to send selected mathematical content to the configured provider.")
    check.add_argument("--allow-lean-execution", action="store_true", required=True,
                       help="Execute reviewed generated Lean locally; Lean is not a sandbox.")
    args = parser.parse_args()
    if args.output.exists():
        parser.error("Output already exists; choose a new report path.")
    project = args.project.resolve() if args.project else None
    if project is not None and not project.is_dir():
        parser.error("--project must identify an existing local Lean project.")
    if args.command == "author":
        result = author_trial(args.document, project, args.output)
    elif args.command == "read":
        result = reading_trial(project, args.path, args.declaration, args.output)
    else:
        result = verify_trial(args.report, args.output, project)
    print(f"Saved {result['kind']} trial to {args.output}; mathematical fidelity remains unreviewed.")


if __name__ == "__main__":
    main()
