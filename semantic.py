Warning: truncated output (original token count: 16237)
Total output lines: 1190

"""Opt-in local semantic tools. Execute trusted Lean sources only."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
NAME = re.compile(r"(?m)^(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\s")
MAX_OUTPUT = 512 * 1024
PROJECT_DECLARATION = re.compile(
    r"(?m)^[\t ]*((?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*)"
    r"(?:theorem|lemma)\s+([\w'.]+)", re.UNICODE
)
PROJECT_SCOPE = re.compile(r"(?m)^[\t ]*(namespace|end)\s+([\w'.]+)[\t ]*$", re.UNICODE)
LEAN_MODULE = re.compile(r"^[\w']+(?:\.[\w']+)*$", re.UNICODE)
LEAN_DECLARATION = re.compile(r"^[\w']+(?:\.[\w']+)*$", re.UNICODE)
AXIOM_LINE = re.compile(
    r"(?m)^\s*(?:info:\s*)?'?([^'\s]+)'?\s+"
    r"(?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)\s*$"
)


def _axiom_audit_name(name):
    """Normalize Lean's printed constant name for exact audit matching."""
    return name.removeprefix("_root_.").strip("'")

def _name(source):
    names = NAME.findall(source)
    if len(names) != 1:
        raise ValueError("Semantic extraction currently requires one ASCII-named theorem or lemma.")
    return names[0]

def _run_lean(text, project=None, marker=None, trace=False, *, allow_sorry_output=False,
              include_output=False, timeout_seconds=45, max_output_bytes=MAX_OUTPUT):
    command = ["lake", "env", "lean"] if project else ["lean"]
    if not shutil.which(command[0]):
        raise ValueError("Lean toolchain not available.")
    with tempfile.TemporaryDirectory(prefix="leanduet-structure-") as directory:
        path = Path(directory) / "Inspect.lean"
        path.write_text(text, encoding="utf-8")
        r = subprocess.run(command + [str(path)], cwd=project or ROOT, capture_output=True,
                           text=True, encoding="utf-8", errors="replace", timeout=timeout_seconds)
    out = r.stdout + r.stderr
    if r.returncode or (not allow_sorry_output and re.search(r"\bsorry\b", out)):
        raise ValueError("Lean semantic check failed:\n" + (out if len(out)<=8000 else out[:4000]+"\n…\n"+out[-4000:]))
    if marker:
        if marker not in out:
            raise ValueError("Lean did not confirm the required check.")
        return out
    for line in out.splitlines():
        if "LEANDUET_JSON:" in line:
            raw = line.split("LEANDUET_JSON:", 1)[1]
            if len(raw.encode()) > max_output_bytes:
                raise ValueError("Proof tree exceeds the current inspection limit.")
            result = json.loads(raw)
            if trace:
                result['bindings'] = [json.loads(line.split('LEANDUET_BINDING:',1)[1])
                                      for line in out.splitlines() if 'LEANDUET_BINDING:' in line]
            if include_output:
                result['_leanOutput'] = out
            return result
    raise ValueError("No semantic result was produced.")


def _project_module_candidates(relative_path):
    """Return conventional Lake module names for a project-relative source path.

    Lake's configurable `srcDir` is not represented in the browser's lexical
    index. `src/` and package-root layouts are common; trying both is safe
    because module strings are validated before they reach Lean syntax.
    """
    path = PurePosixPath(relative_path)
    without_suffix = str(path.with_suffix(""))
    candidates = []
    if path.parts and path.parts[0] == "src" and len(path.parts) > 1:
        candidates.append(".".join(path.parts[1:]).removesuffix(".lean"))
    candidates.append(without_suffix.replace("/", "."))
    result = []
    for candidate in candidates:
        if LEAN_MODULE.fullmatch(candidate) and candidate not in result:
            result.append(candidate)
    if not result:
        raise ValueError("Could not derive a Lean module name from this file path.")
    return result


def _mask_project_comments_and_strings(source):
    """Blank comments and strings so declaration names come from Lean syntax."""
    chars = list(source)
    i = 0
    depth = 0
    in_string = False
    in_line_comment = False

    def blank(at):
        if chars[at] not in "\r\n":
            chars[at] = " "

    while i < len(source):
        char = source[i]
        nxt = source[i + 1] if i + 1 < len(source) else ""
        if in_line_comment:
            blank(i)
            if char == "\n":
                in_line_comment = False
            i += 1
            continue
        if in_string:
            blank(i)
            if char == "\\":
                if i + 1 < len(source):
                    blank(i + 1)
                i += 2
                continue
            if char == '"':
                in_string = False
            i += 1
            continue
        if depth:
            if char == "/" and nxt == "-":
                blank(i); blank(i + 1); depth += 1; i += 2
                continue
            if char == "-" and nxt == "/":
                blank(i); blank(i + 1); depth -= 1; i += 2
                continue
            blank(i); i += 1
            continue
        if char == "-" and nxt == "-":
            blank(i); blank(i + 1); in_line_comment = True; i += 2
            continue
        if char == "/" and nxt == "-":
            blank(i); blank(i + 1); depth = 1; i += 2
            continue
        if char == '"':
            blank(i); in_string = True; i += 1
            continue
        i += 1
    return "".join(chars)


def _project_declaration_names(source):
    """Mirror the browser's namespace-qualified names for theorem declarations."""
    return [name for _, name in _project_declaration_records(source)]


def _project_declaration_records(source):
    """Return source offsets and namespace-qualified theorem names."""
    masked = _mask_project_comments_and_strings(source)
    events = []
    for match in PROJECT_SCOPE.finditer(masked):
        events.append((match.start(), "scope", match.group(1), match.group(2), None))
    for match in PROJECT_DECLARATION.finditer(masked):
        events.append((match.start(), "declaration", None, match.group(2), match.group(1)))
    events.sort(key=lambda event: event[0])
    scopes = []
    declarations = []
    for offset, kind, operation, name, modifiers in events:
        if kind == "scope":
            if operation == "namespace":
                scopes.append(name)
            else:
                found = next((index for index in range(len(scopes) - 1, -1, -1)
                              if scopes[index] == name or ".".join(scopes[index:]) == name), -1)
                if found >= 0:
                    del scopes[found:]
            continue
        if not re.search(r"(?:^|\s)private(?:\s|$)", modifiers):
            declarations.append((offset, ".".join([*scopes, name])))
    return declarations


def _build_project_module(project, module):
    """Build one module and its dependency closure, never the whole project."""
    if not shutil.which("lake"):
        raise ValueError("Lake is not available on PATH. Install the project's pinned Lean toolchain.")
    command = ["lake", "build", "+" + module]
    try:
        result = subprocess.run(command, cwd=project, capture_output=True, text=True,
                                encoding="utf-8", errors="replace", timeout=300, check=False)
    except subprocess.TimeoutExpired:
        raise
    output = result.stdout + result.stderr
    if result.returncode:
        detail = output if len(output) <= 8000 else output[:4000] + "\n…\n" + output[-4000:]
        raise ValueError("Lake could not build selected module " + module + ":\n" + detail)


def _read_project_declaration(project, relative_path, declaration, expected_sha256):
    if project is None:
        raise ValueError("Start the local server with --project /path/to/project to inspect imported declarations.")
    if not isinstance(relative_path, str) or len(relative_path) > 512 or "\\" in relative_path or "\x00" in relative_path:
        raise ValueError("Project source path must be a normalized relative .lean path.")
    pure = PurePosixPath(relative_path)
    if str(pure) != relative_path or pure.is_absolute() or not pure.parts or any(part in {"", ".", ".."} for part in pure.parts) or pure.suffix != ".lean":
        raise ValueError("Project source path must be a normalized relative .lean path.")
    if not isinstance(declaration, str) or len(declaration) > 512 or not LEAN_DECLARATION.fullmatch(declaration):
        raise ValueError("Declaration must be a fully qualified Lean identifier.")
    if not isinstance(expected_sha256, str) or not re.fullmatch(r"[0-9a-fA-F]{64}", expected_sha256):
        raise ValueError("A SHA-256 digest for the selected source file is required.")

    root = Path(project).resolve(strict=True)
    try:
        target = (root / Path(*pure.parts)).resolve(strict=True)
    except OSError as exc:
        raise ValueError("Selected Lean source file does not exist in the configured project.") from exc
    try:
        target.relative_to(root)
    except ValueError as exc:
        raise ValueError("Selected source resolves outside the configured Lean project.") from exc
    if not target.is_file():
        raise ValueError("Selected project source is not a regular file.")
    if target.stat().st_size > 8 * 1024 * 1024:
        raise ValueError("Selected source exceeds the 8 MiB declaration extraction limit.")
    source = target.read_bytes()
    actual_sha256 = hashlib.sha256(source).hexdigest()
    if actual_sha256.lower() != expected_sha256.lower():
        raise ProjectSourceMismatch("The browser-selected project file does not match the local --project file. Open the same project folder in both places.")
    decoded = source.decode("utf-8", errors="strict")
    matching_declarations = _project_declaration_names(decoded)
    if declaration not in matching_declarations:
        same_basename = declaration.split(".")[-1] in {name.split(".")[-1] for name in matching_declarations}
        if same_basename:
            raise ValueError("The selected theorem's namespace-qualified name does not match this source file.")
        private_match = any(
            declaration.split(".")[-1] == match.group(2).split(".")[-1]
            and "private" in match.group(1).split()
            for match in PROJECT_DECLARATION.finditer(_mask_project_comments_and_strings(decoded))
        )
        if private_match:
            raise ValueError("Private theorem names are file-local and cannot be imported by this reader yet.")
        raise ValueError("The selected file does not contain the requested theorem or lemma name.")
    return target, source, _project_module_candidates(relative_path)


class ProjectSourceMismatch(ValueError):
    """The browser's selected file differs from the configured local project."""


def extract_project_declaration(project, relative_path, declaration, expected_sha256):
    """Read one imported theorem through the configured Lake environment.

    Only the configured local project is read. Browser-supplied source is
    never evaluated. The returned proof tree is generated from Lean's
    elaborated theorem value, and its transitive axioms are audited separately.
    """
    target, _, modules = _read_project_declaration(project, relative_path, declaration, expected_sha256)
    adapter = _adapter()
    failures = []
    for module in modules:
        if not LEAN_MODULE.fullmatch(module):
            continue
        try:
            _build_project_module(project, module)
        except ValueError as exc:
            failures.append(str(exc))
            if "unknown module" not in str(exc).lower() and "unknown target" not in str(exc).lower():
                raise
            continue
        current_sha256 = hashlib.sha256(target.read_bytes()).hexdigest()
        if current_sha256.lower() != expected_sha256.lower():
            raise ProjectSourceMismatch("The selected source changed while Lake was building it. Reopen the folder and retry.")
        text = "import Lean\nimport " + module + "\n\n" + adapter + \
            "\n#duet_extract_fast " + declaration + "\n#print axioms " + declaration + "\n"
        try:
            result = _run_lean(text, project, allow_sorry_output=True, include_output=True,
                               timeout_seconds=180, max_output_bytes=2 * 1024 * 1024)
            current_sha256 = hashlib.sha256(target.read_bytes()).hexdigest()
            if current_sha256.lower() != expected_sha256.lower():
                raise ProjectSourceMismatch("The selected source changed during Lean inspection. Reopen the folder and retry.")
            output = result.pop("_leanOutput", "")
            audits = [match for match in AXIOM_LINE.finditer(output)
                      if _axiom_audit_name(match.group(1)) == _axiom_audit_name(declaration)]
            if len(audits) != 1:
                audit_output = "\n".join(
                    line.strip() for line in output.splitlines() if "axiom" in line.lower()
                )[-1000:]
                raise ValueError(
                    f"Lean extracted {declaration} but did not emit exactly one transitive axiom audit. "
                    f"Axiom output: {audit_output or '<none>'}"
                )
            raw_axioms = audits[0].group(2)
            axioms = [item.strip() for item in raw_axioms.split(",") if item.strip()] if raw_axioms else []
            has_sorry = "sorryAx" in axioms
            result["proofStatus"] = (
                "contains_sorryAx" if has_sorry
                else "lean_checked_with_axioms" if axioms
                else "lean_checked_no_axioms"
            )
            result["axioms"] = axioms
            result["source"] = {"path": relative_path, "sha256": expected_sha256.lower(), "module": module}
            result["proofSourceMapping"] = "declaration-level only; imported elaborated terms do not provide reliable tactic-to-paragraph source ranges"
            return result
        except ValueError as exc:
            failures.append(str(exc))
            # Only try another conventional module name when Lean failed to
            # resolve/import the candidate; proof extraction errors should be
            # reported as-is rather than hidden behind another import attempt.
            message = str(exc)
            if "unknown module" not in message.lower() and "failed to import" not in message.lower() and "unknown identifier" not in message.lower():
                raise
    raise ValueError("Could not import the selected project file. Tried: " + ", ".join(modules) + ". " + (failures[-1] if failures else ""))


def _project_header_end(source):
    """Find the end of Lean's file header without moving any original command."""
    masked = _mask_project_comments_and_strings(source)
    offset = 0
    header_end = 0
    for original_line, masked_line in zip(source.splitlines(keepends=True), masked.splitlines(keepends=True)):
        command = masked_line.strip()
        line_end = offset + len(original_line)
        if not command:
            offset = line_end
            continue
        if command == "prelude" or command == "module" or re.match(r"(?:(?:public|meta|all)\s+)*import\s+", command):
            header_end = line_end
            offset = line_end
            continue
        break
    return header_end


def _source_position(source_bytes, byte_index):
    prefix = source_bytes[:byte_index]
    line = prefix.count(b"\n") + 1
    line_start = prefix.rfind(b"\n") + 1
    column = len(prefix[line_start:].decode("utf-8", errors="strict"))
    return {"line": line, "column": column}


def _remap_project_trace_ranges(trace_result, source, header_end, inserted_bytes, declaration_start, wrapper_bytes):
    """Map transformed-file ranges back through the import prelude and command wrapper."""
    original = source.encode("utf-8")
    synthetic_start = header_end
    synthetic_end = header_end + inserted_bytes
    wrapped_start = declaration_start + inserted_bytes
    wrapped_end = wrapped_start + wrapper_bytes

    def remap(index):
        if index < synthetic_start:
            return index
        if index < synthetic_end:
            return None
        if index < wrapped_start:
            return index - inserted_bytes
        if index < wrapped_end:
            return None
        return index - inserted_bytes - wrapper_bytes

    for tactic in trace_result.get("tactics", []):
        status = "mapped_to_original_source"
        for range_key in ("sourceRange", "opaqueRange"):
            source_range = tactic.get(range_key)
            if source_range is None:
                continue
            start = remap(source_range.get("startByte", -1))
            end = remap(source_range.get("endByte", -1))
            if start is None or end is None or start < 0 or end < start or end > len(original):
                tactic[range_key] = None
                status = "synthetic_or_unmapped_range"
                continue
            source_range["startByte"] = start
            source_range["endByte"] = end
            source_range["start"] = _source_position(original, start)
            source_range["end"] = _source_position(original, end)
        tactic["sourceMappingStatus"] = status
    trace_result["sourceEncoding"] = "UTF-8"
    trace_result["rangeConvention"] = "half-open UTF-8 byte offsets; 1-based lines; 0-based Unicode-scalar columns"
    return trace_result


def _run_project_source(project, parent, source, marker, timeout_seconds=300, max_output_bytes=2 * 1024 * 1024):
    """Elaborate a temporary source copy using the configured Lake environment."""
    descriptor, raw_path = tempfile.mkstemp(prefix=".leanduet-trace-", suffix=".lean", dir=parent)
    os.close(descriptor)
    path = Path(raw_path)
    try:
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", str(path)], cwd=project, capture_output=True,
            text=True, encoding="utf-8", errors="replace", timeout=timeout_seconds,
            check=False,
        )
    finally:
        path.unlink(missing_ok=True)
    output = result.stdout + result.stderr
    if result.returncode:
        detail = output if len(output.encode("utf-8")) <= 8000 else output[:4000] + "\n…\n" + output[-4000:]
        raise ValueError("Lean could not re-elaborate the selected project source for tracing:\n" + detail)
    encoded = [line.split(marker, 1)[1] for line in output.splitlines() if marker in line]
    if len(encoded) != 1:
        raise ValueError("Lean did not produce exactly one project source trace.")
    if len(encoded[0].encode("utf-8")) > max_output_bytes:
        raise ValueError("Project source trace exceeds the current inspection limit.")
    try:
        return json.loads(encoded[0])
    except json.JSONDecodeError as exc:
        raise ValueError("Lean returned malformed project source trace data.") from exc


def trace_project_declaration(project, relative_path, declaration, expected_sha256):
    """Re-elaborate one declaration in its original file context and map InfoTree ranges.

    Unlike imported proof-term extraction, this path runs a temporary copy of the
    selected source module with one command wrapped in `#duet_trace`. It keeps all
    preceding source commands, namespace/section state, notation, and imports.
    """
    target, source_bytes, modules = _read_project_declaration(
        project, relative_path, declaration, expected_sha256
    )
    source = source_bytes.decode("utf-8", errors="strict")
    records = _project_declaration_records(source)
    match = next((record for record in records if record[1] == declaration), None)
    if match is None:
        raise ValueError("The selected theorem or lemma has no traceable source command.")
    declaration_start = len(source[:match[0]].encode("utf-8"))
    header_end_char = _project_header_end(source)
    header_end = len(source[:header_end_char].encode("utf-8"))
    adapter = _trace_adapter(meta_helpers=_project_supports_meta_definitions(project))
    adapter_block = "\nimport Lean\n" + adapter + "\n"
    wrapper = "#duet_trace "
    adapter_bytes = len(adapter_block.encode("utf-8"))
    wrapper_bytes = len(wrapper.encode("utf-8"))
    transformed = (
        source[:header_end_char] + adapter_block +
        source[header_end_char:match[0]] + wrapper + source[match[0]:]
    )
    failures = []
    for module in modules:
        try:
            _build_project_module(project, module)
        except ValueError as exc:
            failures.append(str(exc))
            message = str(exc).lower()
            if "unknown module" not in message and "unknown target" not in message:
                raise
            continue
        if hashlib.sha256(target.read_bytes()).hexdigest() != expected_sha256.lower():
            raise ProjectSourceMismatch("The selected source changed while Lake was building it. Reopen the folder and retry.")
        result = _run_project_source(
            Path(project), target.parent, transformed, "LEANDUET_TRACE_JSON:"
        )
        if hashlib.sha256(target.read_bytes()).hexdigest() != expected_sha256.lower():
            raise ProjectSourceMismatch("The selected source changed during Lean source tracing. Reopen the folder and retry.")
        if result.get("schema") != 1 or not isinstance(result.get("tactics"), list):
            raise ValueError("Lean returned an unsupported project source trace schema.")
        result = _remap_project_trace_ranges(
            result, source, header_end, adapter_bytes, declaration_start, wrapper_bytes
        )
        result["tactics"] = _coalesce_trace_observations(result.get("tactics", []))
        result["tacticObservationCount"] = len(result["tactics"])
        result["declaration"] = declaration
        result["source"] = {
            "path": relative_path,
            "sha256": expected_sha256.lower(),
            "module": module,
        }
        imported = extract_project_declaration(
            project, relative_path, declaration, expected_sha256
        )
        result["traceStatus"] = "source_reelaborated"
        result["proofStatus"] = imported["proofStatus"]
        result["axioms"] = imported["axioms"]
        result["proofSourceMapping"] = "Lean InfoTree tactic ranges re-elaborated from the selected source file and mapped back to its original UTF-8 offsets"
        return result
    raise ValueError("Could not build selected project module. Tried: " + ", ".join(modules) + ". " + (failures[-1] if failures else ""))

def _project_supports_meta_definitions(project):
    """Whether the project's Lean parser supports `meta` declaration modifiers.

    Lean 4.19 projects use the older command syntax. Lean 4.22 added the
    modifier needed by command elaborators in newer toolchains. Prefer the
    project's pinned toolchain file; query Lake only for non-versioned names.
    """
    project = Path(project)
    toolchain = project / "lean-toolchain"
    version = toolchain.read_text(encoding="utf-8").strip() if toolchain.is_file() else ""
    match = re.search(r"(?:^|:)v?(\d+)\.(\d+)(?:\.\d+)?(?:[-+][\w.-]+)?$", version)
    if match:
        return (int(match.group(1)), int(match.group(2))) >= (4, 22)
    try:
        result = subprocess.run(
            ["lake", "env", "lean", "--version"], cwd=project,
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=20, check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError("Could not determine the selected project's Lean toolchain version.") from exc
    match = re.search(r"\bLean \(version (\d+)\.(\d+)", result.stdout + result.stderr)
    if result.returncode or not match:
        raise ValueError("Could not determine the selected project's Lean toolchain version.")
    return (int(match.group(1)), int(match.group(2))) >= (4, 22)


def _trace…4237 tokens truncated…ce(child_steps, list) and child_steps else None
                    closes_annotated_goal = (
                        isinstance(last_child, dict) and last_child.get("type") == subgoal["goal"] and
                        last_child.get("kind") in (
                            "conclude", "and-intro", "iff-intro", "exists-intro",
                            "classical-reductio", "nat-induction"
                        )
                    )
                    if closes_annotated_goal:
                        return body, body_trace
                    opening = "  " * child_depth + "show " + subgoal["goal"]
                    return [opening] + body, [opening] + body_trace

                add("show " + ty)
                if kind in ("and-intro", "iff-intro"):
                    add("constructor")
                    for subgoal in subgoals:
                        add("·")
                        body, body_trace = child_proof(subgoal, known, depth + 1)
                        lines_out.extend(body)
                        trace_out.extend(body_trace)
                elif kind == "exists-intro":
                    witness = step.get("witness")
                    if not isinstance(witness, str) or not re.fullmatch(_SIMPLE, witness) or operation.get("witness") != witness:
                        raise ValueError("Existential introduction needs the planned simple witness name.")
                    add("refine ⟨" + witness + ", ?_⟩")
                    add("·")
                    body, body_trace = child_proof(subgoals[0], known, depth + 1)
                    lines_out.extend(body)
                    trace_out.extend(body_trace)
                elif kind == "classical-reductio":
                    delta = planned[0].get("contextDelta")
                    assumption = step.get("assumptionName")
                    assumption_type = step.get("assumptionType")
                    if (not isinstance(delta, list) or len(delta) != 1 or
                        not isinstance(delta[0], dict) or
                        not isinstance(assumption, str) or not re.fullmatch(_SIMPLE, assumption) or
                        delta[0].get("name") != assumption or delta[0].get("type") != assumption_type or
                        delta[0].get("kind") != "classical-assumption"):
                        raise ValueError("Classical reductio needs its planned local negation assumption.")
                    annotation(assumption_type, "the temporary negation type")
                    add("apply Classical.byContradiction")
                    add("intro " + assumption)
                    add("change " + assumption_type + " at " + assumption)
                    body, body_trace = child_proof(subgoals[0], known | {assumption}, depth)
                    lines_out.extend(body)
                    trace_out.extend(body_trace)
                else:  # natural-number induction
                    induction_variable = step.get("inductionVariable")
                    step_name = operation.get("stepName")
                    hypothesis_name = operation.get("inductionHypothesisName")
                    delta = planned[1].get("contextDelta")
                    if (not isinstance(induction_variable, str) or not re.fullmatch(_SIMPLE, induction_variable) or
                        operation.get("inductionVariable") != induction_variable or
                        not isinstance(step_name, str) or not re.fullmatch(_SIMPLE, step_name) or
                        not isinstance(hypothesis_name, str) or not re.fullmatch(_SIMPLE, hypothesis_name) or
                        step_name == hypothesis_name or planned[0].get("contextDelta") != [] or
                        not isinstance(delta, list) or len(delta) != 2 or
                        not isinstance(delta[0], dict) or not isinstance(delta[1], dict) or
                        delta[0].get("name") != step_name or delta[0].get("type") != "Nat" or
                        delta[0].get("kind") != "induction-variable" or
                        delta[1].get("name") != hypothesis_name or
                        delta[1].get("kind") != "induction-hypothesis" or
                        not isinstance(delta[1].get("type"), str)):
                        raise ValueError("Natural induction needs its planned variable and induction hypothesis.")
                    induction_hypothesis_type = delta[1]["type"]
                    annotation(induction_hypothesis_type, "a single induction-hypothesis type")
                    add("intro " + induction_variable)
                    add("induction " + induction_variable + " with")
                    add("| zero =>")
                    body, body_trace = child_proof(subgoals[0], known, depth + 1)
                    lines_out.extend(body)
                    trace_out.extend(body_trace)
                    add("| succ " + step_name + " " + hypothesis_name + " =>")
                    # Check the claimed context extension against the actual
                    # induction hypothesis produced by Lean's recursor.
                    add("  change " + induction_hypothesis_type + " at " + hypothesis_name)
                    body, body_trace = child_proof(subgoals[1], known | {step_name, hypothesis_name}, depth + 1)
                    lines_out.extend(body)
                    trace_out.extend(body_trace)
                continue
            if last:
                raise ValueError("The chain must conclude exactly once, at its last step.")
            if kind=="cases":
                # Constructor binders live only in their case arm. Reusing a
                # visible spelling is lexical shadowing, not identity reuse;
                # Lean elaboration below checks the actual branch term.
                if case_depth>=8:
                    raise ValueError("Nested disjunction scope is limited to eight levels.")
                h,source,ty=step.get("name"),step.get("source"),step.get("type")
                if not isinstance(h,str) or not re.fullmatch(_SIMPLE,h) or h in known:
                    raise ValueError("Invalid or repeated case result name.")
                if not isinstance(source,str) or not re.fullmatch(_SIMPLE,source):
                    raise ValueError("A case split must cite a simple local premise name.")
                annotation(ty,"a single case result proposition")
                branches=step.get("branches")
                if not isinstance(branches,list) or len(branches)!=2 or [b.get("constructor") for b in branches if isinstance(b,dict)]!=["inl","inr"]:
                    raise ValueError("A disjunction split needs one inl and one inr branch.")
                branch_lines=[pad+"have "+h+" : "+ty+" := by",pad+"  cases "+source+" with"]
                branch_trace=list(branch_lines)
                for branch in branches:
                    binder,branch_type=branch.get("name"),branch.get("type")
                    if not isinstance(binder,str) or not re.fullmatch(_SIMPLE,binder):
                        raise ValueError("Invalid or repeated branch-local name.")
                    annotation(branch_type,"a single branch assumption type")
                    if branch.get("goal")!=ty:
                        raise ValueError("Both case branches must prove the declared common result.")
                    constructor=branch["constructor"]
                    arm_pad=pad+"  "
                    branch_lines.append(arm_pad+"| "+constructor+" "+binder+" =>")
                    branch_trace.append(arm_pad+"| "+constructor+" "+binder+" =>")
                    change=arm_pad+"  change "+branch_type+" at "+binder
                    branch_lines.append(change)
                    branch_trace.append(change)
                    body,body_trace,_=emit_sequence(branch.get("steps"),known|{binder},depth+2,False,case_depth+1)
                    branch_lines.extend(body)
                    branch_trace.extend(body_trace)
                lines_out.extend(branch_lines)
                trace_out.extend(branch_trace)
                known.add(h)
                introduced.append(h)
                if trace_scope:
                    trace_out.append(pad+"duet_trace "+h)
                continue
            if kind=="local-lemma":
                h,ty=step.get("name"),step.get("type")
                if not isinstance(h,str) or not re.fullmatch(_SIMPLE,h) or h in known:
                    raise ValueError("Invalid or repeated local lemma name.")
                annotation(ty,"a local lemma proposition")
                subgoals=step.get("subgoals")
                if (not isinstance(subgoals,list) or len(subgoals)!=1 or
                    not isinstance(subgoals[0],dict) or subgoals[0].get("id")!="proof" or
                    subgoals[0].get("goal")!=ty):
                    raise ValueError("A local lemma needs one proof subgoal matching its statement.")
                block=[pad+"have "+h+" : "+ty+" := by"]
                body,body_trace,_=emit_sequence(subgoals[0].get("steps"),known,depth+1,False,case_depth)
                lines_out.extend(block);trace_out.extend(block)
                lines_out.extend(body);trace_out.extend(body_trace)
                known.add(h);introduced.append(h)
                if trace_scope:
                    trace_out.append(pad+"duet_trace "+h)
                continue
            if kind=="obtain":
                h,evidence,copy,premise=(step.get(k) for k in ("name","evidenceName","copy","source"))
                if any(not isinstance(n,str) or not re.fullmatch(_SIMPLE,n) for n in (h,evidence,copy,premise)):
                    raise ValueError("Expected simple existential binding names.")
                if len({h,evidence,copy,premise})!=4 or any(n in known for n in (h,evidence,copy)):
                    raise ValueError("Existential binding names must be fresh and distinct.")
                ty,evidence_ty=step.get("type"),step.get("evidenceType")
                annotation(ty,"a restricted existential witness type")
                annotation(evidence_ty,"a restricted existential evidence type")
                block=["have "+copy+" := "+premise,"rcases "+copy+" with ⟨"+h+", "+evidence+"⟩",
                       "change "+ty+" at "+h,"change "+evidence_ty+" at "+evidence]
                for line in block:
                    lines_out.append(pad+line);trace_out.append(pad+line)
                if trace_scope:
                    trace_out.extend([pad+"duet_trace_object "+h,pad+"duet_trace "+evidence])
                known.update((h,evidence));introduced.extend((h,evidence))
                continue
            if kind in ("introduce","assume"):
                # `intro` opens a child goal scope. An existing local with the
                # same display name must remain a distinct outer identity.
                h,ty=step.get("name"),step.get("type")
                if not isinstance(h,str) or not re.fullmatch(_SIMPLE,h):
                    raise ValueError("Invalid introduction name.")
                annotation(ty,"an introduction type")
                block=["intro "+h,"change "+ty+" at "+h]
                for line in block:
                    lines_out.append(pad+line);trace_out.append(pad+line)
                if trace_scope:
                    trace_out.append(pad+("duet_trace " if kind=="assume" else "duet_trace_object ")+h)
                known.add(h);introduced.append(h)
                continue
            if kind=="define":
                h,ty,value=step.get("name"),step.get("type"),step.get("value")
                if not isinstance(h,str) or not re.fullmatch(_SIMPLE,h) or h in known:
                    raise ValueError("Invalid or repeated local definition name.")
                for expression in (ty,value):
                    if (not isinstance(expression,str) or not expression.strip() or len(expression)>2000 or
                        not re.fullmatch(r"[\w'().,: +*/^=<>∀∃∈⊆↔→∧∨¬≤≥≠\-]+",expression) or
                        re.search(r"/-|--|:=|\b(?:by|sorry|admit|sorryAx|let|have|fun|match|do|where|import|theorem|def)\b",expression)):
                        raise ValueError("Expected a restricted local definition expression.")
                add("let "+h+" : "+ty+" := "+value)
                if trace_scope:
                    trace_out.append(pad+"duet_trace_object "+h)
                known.add(h);introduced.append(h)
                continue
            if kind=="establish":
                h,ty,app=step.get("name"),step.get("type"),step.get("application")
                if not isinstance(h,str) or not re.fullmatch(_SIMPLE,h) or h in known:
                    raise ValueError("Invalid or repeated intermediate name.")
                annotation(ty,"a single proposition annotation or an inferred type",optional=True)
                if not _ordered_application(app):
                    raise ValueError("Expected an ordered application of a named rule.")
                if app=="?" and ty is None:
                    raise ValueError("An intermediate proof hole requires an explicit proposition.")
                line="have "+h+(" : "+ty if ty is not None else "")+" := "+("by exact?" if app=="?" else app)
                add(line)
                if trace_scope:
                    trace_out.append(pad+"duet_trace "+h)
                known.add(h);introduced.append(h)
                continue
            raise ValueError("The chain must conclude exactly once, at its last step.")
        return lines_out,trace_out,introduced

    if not isinstance(steps,list) or not 1<=len(steps)<=16:
        raise ValueError("Use 1–16 proof steps.")
    emitted,emitted_trace,names=emit_sequence(steps,set(),1)
    lines=["by"]+emitted
    traced=["by"]+emitted_trace
    term=_safe_proof("\n".join(lines))
    instrumented=_safe_proof("\n".join(traced))
    args=" ".join(json.dumps(x,ensure_ascii=False) for x in (path,instrumented))
    result=_run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                     "\n#duet_patch "+name+" "+args+"\n",project,trace=True)
    bindings=result["bindings"]
    if [b.get("name") for b in bindings]!=names:
        raise ValueError("Lean did not return the expected ordered intermediate bindings.")
    return {"term":term,"bindings":bindings,"goal":result["localType"],"status":"inferred",
            "note":"Local elaboration and rebuilt expression checked; export still requires independent validation."}

def abstract_preview(source, path, project=None):
    """Abstract the selected proof and independently check its standalone export."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    args=json.dumps(path,ensure_ascii=False)
    adapter=_adapter()
    result=_run_lean("import Lean\n"+source.rstrip()+"\n\n"+adapter+"\n#duet_abstract "+name+" "+args+"\n",project)
    result["standaloneChecked"]=False
    result["exportShapePreserved"]=False
    result["source"]=None
    prelude=source[:NAME.search(source).start()]
    if result.get("universes"):
        result["exportNote"]="Closed proof checked. Standalone universe-polymorphic export is not supported yet."
        return result
    if any(line.strip() and not re.fullmatch(r"import\s+\S.*",line) for line in prelude.splitlines()):
        result["exportNote"]="Closed proof checked. Standalone export requires an imports-only prelude."
        return result
    other="LeanDuetExtractedLemma"
    if re.search(r"\b"+other+r"\b",source):
        result["exportNote"]="Closed proof checked. Preview declaration name collides with source."
        return result
    candidate=_candidate(other,result["type"],result["term"],prelude)
    try:
        _run_lean(candidate+'\n#eval "LEANDUET_EXPORT_OK"\n',project,"LEANDUET_EXPORT_OK")
        result["standaloneChecked"]=True
        renamed=_candidate(other,result["type"],result["term"],"")
        _run_lean("import Lean\n"+source.rstrip()+"\n\n"+renamed+"\n"+adapter+
                  "\n#duet_compare_abstraction "+name+" "+other+" "+args+"\n",project,"LEANDUET_ABSTRACTION_MATCH")
    except ValueError as exc:
        result["exportNote"]="Closed proof checked, but standalone structural export was not certified: "+str(exc)
        return result
    result["source"]=candidate
    result["exportShapePreserved"]=True
    result["exportNote"]="Standalone theorem compiled and its elaborated proof shape matches the abstraction."
    return result

def factor_preview(source, path, project=None):
    """Produce a separately compiled two-theorem refactoring preview, never mutate input."""
    name=_name(source)
    result=abstract_preview(source,path,project)
    if not result["exportShapePreserved"] or not result["source"]:
        raise ValueError("Factoring requires a certified standalone lemma. "+result["exportNote"])
    lemma="LeanDuetExtractedLemma"
    other="LeanDuetFactoredPreview"
    if re.search(r"\b"+other+r"\b",source):
        raise ValueError("Reserved factored preview name.")
    prelude=source[:NAME.search(source).start()]
    lemma_body=_candidate(lemma,result["type"],result["term"],"")
    adapter=_adapter()
    args=json.dumps(path,ensure_ascii=False)
    prefix="import Lean\n"+source.rstrip()+"\n\n"+lemma_body+"\n"
    factored=_run_lean(prefix+adapter+"\n#duet_factor "+name+" "+lemma+" "+args+"\n",project)
    candidate=_safe_proof(prelude+lemma_body+"\n"+_candidate(name,factored["type"],factored["term"],""))
    _run_lean(candidate+'\n#eval "LEANDUET_FACTOR_EXPORT_OK"\n',project,"LEANDUET_FACTOR_EXPORT_OK")
    compare=_candidate(other,factored["type"],factored["term"],"")
    _run_lean(prefix+compare+"\n"+adapter+"\n#duet_compare_factor "+name+" "+other+" "+lemma+" "+args+"\n",project,"LEANDUET_FACTOR_MATCH")
    return {"source":candidate,"lemma":lemma,"path":path,"statementDefEq":True,
            "proofComplementPreserved":True,"lemmaShapePreserved":True,"standaloneChecked":True,
            "note":"Both declarations compiled independently; the original proof complement and extracted call match the expected structural edit."}

def inspect_ir(source, path, formula="", project=None):
    """Export a revision-local typed judgment as structural kernel syntax."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(formula,str) or len(formula)>4000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit)\b",formula):
        raise ValueError("Expected a single formula expression.")
    args=" ".join(json.dumps(x,ensure_ascii=False) for x in (path,formula))
    result=_run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+"\n#duet_ir "+name+" "+args+"\n",project)
    if result.get("format")!="leanduet.kernel-judgment" or result.get("schema")!=1:
        raise ValueError("Unexpected semantic IR format.")
    return result

def search(source, path, rule="", project=None, required=None, formula=""):
    """Discover locally closed proof candidates from Lean's loaded environment."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(rule, str) or (rule and not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]{0,159}", rule)):
        raise ValueError("Use an exact declaration name or automatic type search.")
    required = [] if required is None else required
    if not isinstance(required,list) or len(required)>8 or any(
        not isinstance(n,str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']{0,63}",n)
        for n in required
    ) or len(set(required))!=len(required):
        raise ValueError("Specify at most eight distinct, simple local premise names.")
    if not isinstance(formula,str) or len(formula)>4000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit)\b",formula):
        raise ValueError("Expected a single formula expression.")
    args = " ".join(json.dumps(x,ensure_ascii=False) for x in (path,rule,",".join(required),formula))
    return _run_lean("import Lean\n" + source.rstrip() + "\n\n" + _adapter() +
                     "\n#duet_search " + name + " " + args + "\n", project)

def interpret(source,path,alternatives,project=None):
    """Bounded batch of local candidate checks; no source mutation or AI execution."""
    name=_name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(alternatives,list) or not 1<=len(alternatives)<=8:
        raise ValueError("Use 1–8 interpretations.")
    rows=[]
    for a in alternatives:
        if not isinstance(a,dict):
            raise ValueError("Invalid interpretation.")
        f,r,t=a.get("formula",""),a.get("rule",""),a.get("term","")
        p=a.get("required",[])
        if not isinstance(f,str) or len(f)>4000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit)\b",f):
            raise ValueError("Invalid formula.")
        if not isinstance(r,str) or (r and not re.fullmatch(_RULE,r)):
            raise ValueError("Invalid rule.")
        if not isinstance(p,list) or len(p)>8 or any(not isinstance(x,str) or not re.fullmatch(_SIMPLE,x) for x in p) or len(set(p))!=len(p):
            raise ValueError("Invalid premises.")
        # This endpoint is deliberately limited to simple explicit applications.
        # Arbitrary Lean fragments remain in the user-initiated patch editor.
        if not isinstance(t,str) or (t and (not re.fullmatch(_RULE+r"(?: "+_SIMPLE+r"){0,8}",t) or re.search(r"\b(?:sorry|admit|sorryAx|by)\b",t))) or (t and r):
            raise ValueError("Invalid explicit application.")
        rows.append({"formula":f,"rule":r,"required":",".join(p),"term":t})
    args=" ".join(json.dumps(x,ensure_ascii=False) for x in (path,json.dumps(rows,ensure_ascii=False)))
    return _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+"\n#duet_interpret "+name+" "+args+"\n",project)

def informath(source, project=None):
    """Reuse the upstream CLI as an external, separately installed tool."""
    root = os.environ.get("LEANDUET_INFORMATH_ROOT")
    executable = os.environ.get("LEANDUET_INFORMATH_BIN", "RunInformath")
    if not root or not Path(root).is_dir() or not shutil.which(executable):
        raise ValueError("Install Informath separately and set LEANDUET_INFORMATH_ROOT and optionally LEANDUET_INFORMATH_BIN.")
    if project:
        raise ValueError("Informath project-mode interoperability is not yet implemented. Use a standalone proof.")
    # Upstream's current Lean exporter targets a newer Lean version. The user
    # must provide a compatible upstream installation and toolchain.
    with tempfile.TemporaryDirectory(prefix="leanduet-informath-") as directory:
        path = Path(directory) / "Proof.lean"
        path.write_text(source, encoding="utf-8")
        env = os.environ.copy()
        if os.environ.get("LEANDUET_INFORMATH_TOOLCHAIN"):
            env["ELAN_TOOLCHAIN"] = os.environ["LEANDUET_INFORMATH_TOOLCHAIN"]
        r = subprocess.run([executable, "-from-formalism=lean", "-proof-text", str(path)],
                           cwd=Path(root).resolve(), env=env, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=90)
    if r.returncode:
        raise ValueError("Informath failed:\n" + r.stderr[-3000:])
    if not r.stdout.strip() or len(r.stdout.encode()) > MAX_OUTPUT:
        raise ValueError("Informath returned empty or oversized output.")
    return {"narrative": r.stdout, "provider": "Informath", "verifiedAlignment": False}
