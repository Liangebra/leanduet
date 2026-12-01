"""Run reproducible, opt-in translation trials with a real configured provider.

Generation never executes returned Lean. Verification is a separate command
after review; this tool is not a sandbox. Results stay on the local machine.
"""
import argparse
import base64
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
from scripts import fidelity, fidelity_alignment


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


def capture_provider(report):
    def record(raw):
        # Capture the exact bounded HTTP response, including malformed JSON.
        # This is local trial data, never added to a browser API response.
        report["providerResponse"] = {
            "encoding": "base64",
            "data": base64.b64encode(raw).decode("ascii"),
            "sha256": hashlib.sha256(raw).hexdigest(),
            "limitExceeded": len(raw) > 512 * 1024,
        }
    return record


def revision_info(project):
    root = project or ROOT
    info = {"environment": server._formalization_environment(project), "gitCommit": None,
            "trackedChanges": None, "manifestSha256": None}
    try:
        info["gitCommit"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True, stderr=subprocess.DEVNULL, timeout=10
        ).strip()
        info["trackedChanges"] = bool(subprocess.check_output(
            ["git", "status", "--porcelain", "--untracked-files=no"], cwd=root, text=True,
            stderr=subprocess.DEVNULL, timeout=10
        ).strip())
    except (OSError, subprocess.SubprocessError):
        pass
    try:
        manifest = root / "lake-manifest.json"
        with manifest.open("rb") as handle:
            raw = handle.read(512 * 1024 + 1)
        if len(raw) <= 512 * 1024:
            info["manifestSha256"] = hashlib.sha256(raw).hexdigest()
    except OSError:
        pass
    return info


def author_trial(document, project, output):
    provider = provider_info()
    # Decode bytes explicitly: do not normalize CRLF before computing offsets.
    source = document.read_bytes().decode("utf-8")
    analysis = discourse(source)
    report = {**trial_base("prose-to-lean", provider), "source": source,
              "sourceSha256": digest(source), "project": str(project) if project else None,
              "environment": revision_info(project)}
    started = time.monotonic()
    try:
        result = server.ai_formalize_math_document(source, analysis, project,
                                                     capture_response=capture_provider(report))
        report.update({"candidateSha256": digest(result["candidateSource"]), "result": result,
                       "generationStatus": "returned"})
    except Exception as exc:
        report.update({"generationStatus": "failed", "errorType": type(exc).__name__})
        # Do not record arbitrary exception text which may contain credentials.
        report["generationSeconds"] = round(time.monotonic() - started, 3)
        write_new(output, report)
        raise
    report["generationSeconds"] = round(time.monotonic() - started, 3)
    write_new(output, report)
    return report


def reading_trial(project, path, declaration, output):
    provider = provider_info()
    raw = (project / path).read_bytes()
    source_hash = hashlib.sha256(raw).hexdigest()
    started = time.monotonic()
    context = semantic.project_narrative_context(project, path, declaration, source_hash)
    extraction_seconds = time.monotonic() - started
    report = {**trial_base("lean-to-prose", provider), "context": context,
              "environment": revision_info(project), "extractionSeconds": round(extraction_seconds, 3)}
    started = time.monotonic()
    try:
        result = server.ai_project_narrative(context, capture_response=capture_provider(report))
        report.update({"result": result, "generationStatus": "returned"})
    except Exception as exc:
        report.update({"generationStatus": "failed", "errorType": type(exc).__name__})
        report["generationSeconds"] = round(time.monotonic() - started, 3)
        write_new(output, report)
        raise
    report["generationSeconds"] = round(time.monotonic() - started, 3)
    write_new(output, report)
    return report


def verify_trial(report_path, output, project, *, candidate_name=None, reference_name=None,
                 required_references=(), forbidden_references=(), inspect_step_alignment=False):
    report = json.loads(report_path.read_text(encoding="utf-8"))
    if report.get("schema") != 1 or report.get("kind") != "prose-to-lean":
        raise ValueError("Expected an original prose-to-Lean trial report.")
    if report.get("generationStatus") == "failed":
        raise ValueError("A failed generation report has no candidate to verify.")
    result = report["result"]
    candidate = result["candidateSource"]
    if digest(report["source"]) != report["sourceSha256"] or digest(candidate) != report["candidateSha256"]:
        raise ValueError("Trial input or candidate changed; preserve the original report.")
    if not result.get("readyToLoad") or not candidate.strip():
        raise ValueError("The original trial produced no loadable candidate.")
    names = semantic._project_declaration_names(candidate)
    if names != [item["name"] for item in result["declarations"]]:
        raise ValueError("The current candidate declaration list disagrees with its original audit list.")
    if bool(candidate_name) != bool(reference_name):
        raise ValueError("Specify both candidate and independent reference theorem for statement comparison.")
    if candidate_name and (candidate_name not in names or reference_name in names):
        raise ValueError("Choose an audited candidate and a reference outside the generated theorem list.")
    if any(not isinstance(name, str) or not fidelity.NAME.fullmatch(name)
           for name in [*required_references, *forbidden_references] +
                       ([candidate_name, reference_name] if candidate_name else [])):
        raise ValueError("Fidelity expectations require exact supported Lean declaration names.")
    environment = revision_info(project)
    if report.get("environment") is not None and report["environment"] != environment:
        raise ValueError("The recorded Lean environment changed; start a new trial rather than mixing results.")
    started = time.monotonic()
    verification = server.check_source_with_axioms(candidate, names, project)
    evidence = {"status": "not_available"}
    expectations = {"candidate": candidate_name, "reference": reference_name,
                    "requiredDirectReferences": list(required_references),
                    "forbiddenDirectReferences": list(forbidden_references)}
    observations = {"status": "not_available"}
    comparison = {"status": "not_requested" if not reference_name else "not_available"}
    if verification["status"] in {"passed", "passed_with_axioms"}:
        try:
            evidence = fidelity.audit_source(candidate, names, project)
            if required_references or forbidden_references:
                observations = fidelity.route_observations(
                    evidence, required=required_references, forbidden=forbidden_references)
        except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
            evidence = {"status": "failed", "errorType": type(exc).__name__}
        if reference_name:
            try:
                comparison = fidelity.compare_statement(candidate, candidate_name, reference_name, project)
            except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
                comparison = {"status": "failed", "errorType": type(exc).__name__}
    alignment = {"status": "not_requested" if not inspect_step_alignment else "not_available"}
    if inspect_step_alignment and verification["status"] in {"passed", "passed_with_axioms"}:
        try:
            alignment = fidelity_alignment.inspect_alignment(candidate, result["steps"], names, project)
        except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
            alignment = {"status": "failed", "errorType": type(exc).__name__}
    checked = {"schema": 1, "kind": "lean-verification",
               "sourceSha256": report["sourceSha256"], "candidateSha256": report["candidateSha256"],
               "project": str(project) if project else None, "environment": environment,
               "verificationSeconds": round(time.monotonic() - started, 3),
               "verification": verification, "kernelFidelityEvidence": evidence,
               "reviewerExpectations": expectations, "routeObservations": observations,
               "statementComparison": comparison, "stepAlignment": alignment, "fidelityStatus": "unreviewed",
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
    check.add_argument("--candidate", help="Audited candidate theorem for type comparison")
    check.add_argument("--reference", help="Independent reference already available from trusted imports")
    check.add_argument("--require-reference", action="append", default=[],
                       help="Expected direct constant occurrence; repeat as needed")
    check.add_argument("--forbid-reference", action="append", default=[],
                       help="Forbidden direct shortcut occurrence; repeat as needed")
    for command in (author, read, check):
        command.add_argument("--output", type=Path, required=True)
    for command in (author, read):
        command.add_argument("--send-to-provider", action="store_true", required=True,
                             help="Consent to send selected mathematical content to the configured provider.")
    check.add_argument("--inspect-step-alignment", action="store_true",
                       help="Re-elaborate up to four declarations to inspect local tactic evidence")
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
        result = verify_trial(args.report, args.output, project, candidate_name=args.candidate,
                              reference_name=args.reference,
                              required_references=args.require_reference,
                              forbidden_references=args.forbid_reference,
                              inspect_step_alignment=args.inspect_step_alignment)
    print(f"Saved {result['kind']} trial to {args.output}; mathematical fidelity remains unreviewed.")


if __name__ == "__main__":
    main()
