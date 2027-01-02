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
MAX_NARRATIVE_CONTEXT_BYTES = 96 * 1024
PROJECT_DECLARATION = re.compile(
    r"(?m)^[\t ]*((?:(?:public|private|protected|noncomputable|unsafe|partial|local|scoped|meta)\s+)*)"
    r"(?:theorem|lemma)\s+([\w'.]+)", re.UNICODE
)
PROJECT_SCOPE = re.compile(r"(?m)^[\t ]*(?:(?:public|private|noncomputable)[\t ]+)*(namespace|section|end)(?:[\t ]+([\w'.]+))?[\t ]*$", re.UNICODE)
LEAN_MODULE = re.compile(r"^[\w']+(?:\.[\w']+)*$", re.UNICODE)
LEAN_DECLARATION = re.compile(r"^[\w']+(?:\.[\w']+)*$", re.UNICODE)
AXIOM_LINE = re.compile(
    r"(?m)^\s*(?:info:\s*)?'?([^'\s]+)'?\s+"
    r"(?:depends on axioms:\s*\[(.*?)\]|does not depend on any axioms)\s*$"
)


def _axiom_audit_name(name):
    """Normalize Lean's printed constant name for exact audit matching."""
    return name.removeprefix("_root_.").strip("'")

# A policy projection, not an additional proof checker. Only exact names
# reported by Lean can qualify for the default classical foundation.
STANDARD_FOUNDATION_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def axiom_policy_report(axioms, *, complete=True, allowed=STANDARD_FOUNDATION_AXIOMS):
    """Separate native acceptance from the selected foundational policy."""
    observed = sorted(set(axioms))
    allowed = set(allowed) - {"sorryAx"}
    extra = sorted(set(observed) - allowed - {"sorryAx"})
    unfinished = "sorryAx" in observed
    status = ("unfinished" if unfinished else "audit_incomplete" if not complete
              else "additional_axioms" if extra else "within_foundation")
    return {"schema": 1, "status": status, "complete": complete,
            "observedAxioms": observed, "allowedAxioms": sorted(allowed),
            "additionalAxioms": extra, "containsSorryAx": unfinished,
            "policySatisfied": complete and not unfinished and not extra}


# An observed configuration is deliberately weaker than the identity of
# the imported Lean environment. Do not use it as a proof cache key.
_ENVIRONMENT_FILES = ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")
_ENVIRONMENT_VARIABLES = ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN")
_ENVIRONMENT_FILE_LIMIT = 2 * 1024 * 1024


def _runtime_lean_version(project=None, *, working_directory=None):
    command = ["lake", "env", "lean"] if project else ["lean"]
    if not shutil.which(command[0]):
        return None
    try:
        result = subprocess.run(command + ["--version"],
                                cwd=project or working_directory or ROOT,
                                capture_output=True, text=True, encoding="utf-8",
                                errors="replace", timeout=15, check=False)
    except (OSError, subprocess.TimeoutExpired):
        return None
    version = result.stdout.strip()
    # Only a normal Lean version line is exposed. Do not expose paths,
    # arbitrary diagnostics, or the values of environment variables.
    if result.returncode or len(version) > 256 or not re.fullmatch(
            r"Lean \(version [A-Za-z0-9 .,_+()-]+\)", version):
        return None
    return version


def environment_configuration(project=None, *, working_directory=None):
    """Observe runtime version and bounded configuration inputs, not .olean contents."""
    root = Path(project or working_directory or ROOT)
    # Resolve the runtime first: elan/Lake may initialize local configuration
    # while selecting a toolchain. Snapshot the files after that resolution.
    version = _runtime_lean_version(project, working_directory=working_directory)
    files = {}
    for name in _ENVIRONMENT_FILES:
        try:
            with (root / name).open("rb") as handle:
                raw = handle.read(_ENVIRONMENT_FILE_LIMIT + 1)
            files[name] = ({"status": "too_large"} if len(raw) > _ENVIRONMENT_FILE_LIMIT
                           else {"status": "observed", "sha256": hashlib.sha256(raw).hexdigest()})
        except FileNotFoundError:
            files[name] = {"status": "absent"}
        except OSError:
            files[name] = {"status": "unreadable"}
    variables = {name: hashlib.sha256(os.environ[name].encode("utf-8", errors="surrogatepass")).hexdigest()
                 if name in os.environ else None for name in _ENVIRONMENT_VARIABLES}
    return {"schema": 1, "mode": "lake" if project else "lean",
            "runtimeVersion": version, "files": files, "environmentVariableDigests": variables}


def compare_environment_configuration(before, after):
    """Only stable observations receive a configuration digest.

    Even matching digests cannot establish identical dependency contents.
    """
    comparable = all(snapshot["runtimeVersion"] is not None and
                     all(item["status"] in ("observed", "absent") for item in snapshot["files"].values())
                     for snapshot in (before, after))
    # Missing observations are not evidence of a stable environment.
    status = ("changed" if before != after else "stable_observed_configuration"
              if comparable else "incomplete_observation")
    fingerprint = None
    if status == "stable_observed_configuration":
        payload = json.dumps(before, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
        fingerprint = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    changed_inputs = []
    if before["runtimeVersion"] != after["runtimeVersion"]:
        changed_inputs.append("runtimeVersion")
    if before["mode"] != after["mode"]:
        changed_inputs.append("mode")
    for name in sorted(set(before["files"]) | set(after["files"])):
        if before["files"].get(name) != after["files"].get(name):
            changed_inputs.append("file:" + name)
    for name in sorted(set(before["environmentVariableDigests"]) | set(after["environmentVariableDigests"])):
        if before["environmentVariableDigests"].get(name) != after["environmentVariableDigests"].get(name):
            changed_inputs.append("env:" + name)
    return {"schema": 1, "status": status, "configurationFingerprint": fingerprint,
            "changedInputs": changed_inputs,
            "observedConfiguration": before,
            "environmentFingerprint": None, "dependencyClosureVerified": False,
            "portableCertificate": False}


def _name(source):
    names = NAME.findall(source)
    if len(names) != 1:
        raise ValueError("Semantic extraction currently requires one ASCII-named theorem or lemma.")
    return names[0]

def _run_lean(text, project=None, marker=None, trace=False, *, allow_sorry_output=False,
              include_output=False, timeout_seconds=45, max_output_bytes=MAX_OUTPUT, working_directory=None):
    command = ["lake", "env", "lean"] if project else ["lean"]
    if not shutil.which(command[0]):
        raise ValueError("Lean toolchain not available.")
    with tempfile.TemporaryDirectory(prefix="leanduet-structure-") as directory:
        path = Path(directory) / "Inspect.lean"
        path.write_text(text, encoding="utf-8")
        r = subprocess.run(command + [str(path)], cwd=project or working_directory or ROOT, capture_output=True,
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


def _mask_project_attributes(masked):
    """Preserve offsets while hiding bracketed declaration attributes."""
    output = list(masked)
    for match in re.finditer(r"(?m)^[\t ]*@\[", masked):
        start = match.start()
        index = match.end()
        while True:
            depth = 1
            while index < len(masked) and depth:
                ch = masked[index]
                depth += (ch == "[") - (ch == "]")
                index += 1
            if depth:
                break
            for at in range(start, index):
                if output[at] not in "\n\r":
                    output[at] = " "
            following = re.match(r"[\t ]*@\[", masked[index:])
            if not following:
                break
            start = index
            index += following.end()
    return "".join(output)


def _project_declaration_names(source):
    """Mirror the browser's namespace-qualified names for theorem declarations."""
    return [name for _, name in _project_declaration_records(source)]


def _project_declaration_records(source):
    """Return source offsets and namespace-qualified theorem names."""
    masked = _mask_project_attributes(_mask_project_comments_and_strings(source))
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
            if operation in {"namespace", "section"}:
                scopes.append((operation, name))
            elif not name and scopes:
                scopes.pop()
            else:
                for index in range(len(scopes) - 1, -1, -1):
                    _, current = scopes[index]
                    suffix = ".".join(n for op, n in scopes[index:] if op == "namespace" and n)
                    if name == current or name == suffix:
                        del scopes[index:]
                        break
            continue
        if "private" not in modifiers.split():
            qualified = (name.removeprefix("_root_.") if name.startswith("_root_.")
                         else ".".join([*(n for op, n in scopes if op == "namespace" and n), name]))
            declarations.append((offset, qualified))
    return declarations


def _preceding_doc_comment(source, declaration_start):
    """Return an immediately preceding Lean doc comment without parsing strings as comments."""
    comment_range = _preceding_doc_comment_range(source, declaration_start)
    return source[comment_range[0]:comment_range[1]] if comment_range else ""


def _preceding_doc_comment_range(source, declaration_start):
    """Locate a doc comment immediately attached to a declaration."""
    comments = []
    index = 0
    while index < declaration_start:
        if source.startswith("--", index):
            newline = source.find("\n", index + 2, declaration_start)
            index = declaration_start if newline < 0 else newline + 1
            continue
        if source[index] == '"':
            index += 1
            while index < declaration_start:
                if source[index] == "\\":
                    index += 2
                    continue
                if source[index] == '"':
                    index += 1
                    break
                index += 1
            continue
        if not source.startswith("/-", index):
            index += 1
            continue
        start = index
        is_doc = source.startswith("/--", index) or source.startswith("/-!", index)
        depth = 1
        index += 2
        while index < declaration_start and depth:
            if source.startswith("/-", index):
                depth += 1
                index += 2
            elif source.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                index += 1
        if depth == 0 and is_doc:
            comments.append((start, index))
    for start, end in reversed(comments):
        if not source[end:declaration_start].strip():
            return start, end
    return None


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
            for match in PROJECT_DECLARATION.finditer(_mask_project_attributes(_mask_project_comments_and_strings(decoded)))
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
    adapter = _reading_adapter(project)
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
        before = environment_configuration(project)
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
            environment = compare_environment_configuration(before, environment_configuration(project))
            if environment["status"] == "changed":
                raise ProjectSourceMismatch("Observed Lean environment configuration changed during inspection. Retry.")
            result["axiomPolicy"] = axiom_policy_report(axioms)
            result["environmentConfiguration"] = environment
            result["source"] = {"path": relative_path, "sha256": expected_sha256.lower(), "module": module}
            result["proofSourceMapping"] = "declaration-level only; imported elaborated terms do not provide reliable tactic-to-paragraph source ranges"
            return result
        except ProjectSourceMismatch:
            # Preserve the HTTP 409 revision-conflict contract; this is not a Lean failure.
            raise
        except ValueError as exc:
            failures.append(str(exc))
            # Only try another conventional module name when Lean failed to
            # resolve/import the candidate; proof extraction errors should be
            # reported as-is rather than hidden behind another import attempt.
            raise ValueError(f"Lean inspection of built module {module} failed: {exc}") from exc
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

    # The wrapped command itself has a parser-provided range. Unlike a
    # lexical search for the next theorem, this excludes later definitions,
    # namespace commands, and unrelated comments from provider requests.
    command_range = trace_result.get("declarationRange")
    if isinstance(command_range, dict):
        start = remap(command_range.get("startByte", -1))
        end = remap(command_range.get("endByte", -1))
        if start is None or end is None or not (0 <= start < end <= len(original)):
            trace_result["declarationRange"] = None
        else:
            trace_result["declarationRange"] = {
                "startByte": start, "endByte": end,
                "start": _source_position(original, start),
                "end": _source_position(original, end),
            }
    spans = []
    for tactic in trace_result.get("tactics", []) + trace_result.get("identifierRefs", []):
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
            spans.append(source_range)
        tactic["sourceMappingStatus"] = status

    # Walk the original text once, even with thousands of identifier ranges.
    cursor, line, column = 0, 1, 0
    positions = {}
    offsets = {s[k] for s in spans for k in ("startByte", "endByte")}
    for offset in sorted(offsets):
        segment = original[cursor:offset].decode("utf-8", errors="strict")
        breaks = segment.count("\n")
        line += breaks
        column = len(segment.rsplit("\n", 1)[1]) if breaks else column + len(segment)
        positions[offset] = {"line": line, "column": column}
        cursor = offset
    for span in spans:
        span["start"] = positions[span["startByte"]]
        span["end"] = positions[span["endByte"]]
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
        trace = json.loads(encoded[0])
    except json.JSONDecodeError as exc:
        raise ValueError("Lean returned malformed project source trace data.") from exc
    if 'identifierRefs' in trace:
        _stable_trace_names(trace, path.stem)
    return trace


def _stable_trace_names(trace, stem):
    """Strip only this run's temporary module component in hygienic display names."""
    for tactic in trace['tactics']:
        locals_ = list(tactic.get('referencedLocals', []))
        for field in ('goalsBefore', 'goalsAfter'):
            for goal in tactic.get(field, []):
                locals_.extend(goal.get('localContext', []))
        for local in locals_:
            name = local.get('name', '')
            if '._@.' in name:
                local['name'] = name.replace(stem + '._hyg.', '.leanduet-trace._hyg.')


def _trace_command_start(source, declaration_start):
    """Include attached attributes and the declaration doc comment in the wrapper."""
    masked = _mask_project_comments_and_strings(source)
    start = declaration_start
    while True:
        end = start
        while end > 0 and masked[end - 1].isspace():
            end -= 1
        if not end or masked[end - 1] != "]":
            break
        depth = 1
        opening = end - 1
        while opening > 0 and depth:
            opening -= 1
            if masked[opening] == "]":
                depth += 1
            elif masked[opening] == "[":
                depth -= 1
        if depth or not opening or masked[opening - 1] != "@":
            break
        start = opening - 1
    doc_comment = _preceding_doc_comment_range(source, start)
    return doc_comment[0] if doc_comment else start


def trace_project_declaration(project, relative_path, declaration, expected_sha256, *, include_proof_tree=False, _built_module=None):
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
    header_end_char = _project_header_end(source)
    header_end = len(source[:header_end_char].encode("utf-8"))
    adapter = _trace_adapter(meta_helpers=_project_supports_meta_definitions(project))
    adapter_block = "\nimport Lean\n" + adapter + "\n"
    wrapper = "#duet_trace + " if _built_module is not None else "#duet_trace "
    wrapper_start_char = _trace_command_start(source, match[0])
    wrapper_start = len(source[:wrapper_start_char].encode("utf-8"))
    adapter_bytes = len(adapter_block.encode("utf-8"))
    wrapper_bytes = len(wrapper.encode("utf-8"))
    transformed = (
        source[:header_end_char] + adapter_block +
        source[header_end_char:wrapper_start_char] + wrapper + source[wrapper_start_char:]
    )
    failures = []
    for module in modules:
        try:
            if _built_module is None:
                _build_project_module(project, module)
            elif module != _built_module:
                continue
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
            result, source, header_end, adapter_bytes, wrapper_start, wrapper_bytes
        )
        if _built_module is not None:
            # Keep raw observations, including opaque wrappers and repeated ranges.
            result["source"] = {"path": relative_path, "sha256": expected_sha256.lower(), "module": module}
            result["traceStatus"] = "source_reelaborated"
            return result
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
        if include_proof_tree:
            result["proofTree"] = imported["tree"]
        result["proofSourceMapping"] = "Lean InfoTree tactic ranges re-elaborated from the selected source file and mapped back to its original UTF-8 offsets"
        return result
    raise ValueError("Could not build selected project module. Tried: " + ", ".join(modules) + ". " + (failures[-1] if failures else ""))


def _bounded_text(value, limit):
    text = value if isinstance(value, str) else ""
    if len(text) <= limit:
        return text
    return text[:limit] + " …[truncated]"


def _narrative_term_nodes(root, limit=192):
    nodes = []
    stack = [root]
    while stack and len(nodes) < limit:
        node = stack.pop()
        if not isinstance(node, dict):
            continue
        path = node.get("path")
        if isinstance(path, str):
            scope = [local for local in node.get("scope", []) if isinstance(local, dict)]
            # Prioritize the dependency closure but preserve local telescope order.
            selected = sorted(range(len(scope)), key=lambda i: (not scope[i].get("neededForContext", False), i))[:16]
            selected.sort()
            scoped = []
            for i in selected:
                local = scope[i]
                scoped.append({
                    "name": _bounded_text(local.get("name"), 128),
                    "contextIndex": local.get("contextIndex"),
                    "type": _bounded_text(local.get("type"), 400),
                    "dependsOnType": local.get("dependsOnType", [])[:16],
                    "dependsOnValue": local.get("dependsOnValue", [])[:16],
                    "hiddenDependencies": local.get("hiddenDependencies", 0),
                    "usedInTerm": bool(local.get("usedInTerm")),
                    "usedInType": bool(local.get("usedInType")),
                    "neededForContext": bool(local.get("neededForContext")),
                })
            scope_partial = len(scope) > len(scoped) or any(
                local.get("hiddenDependencies", 0) or len(local.get("dependsOnType", [])) > 16
                or len(local.get("dependsOnValue", [])) > 16 for local in scope
            )
            nodes.append({
                "id": "term:" + path,
                "path": path,
                "kind": _bounded_text(node.get("kind"), 80),
                "reference": _bounded_text(node.get("reference"), 256) or None,
                "referenceType": _bounded_text(node.get("referenceType"), 1000) or None,
                "binderInfo": node.get("binderInfo"),
                "scope": scoped,
                "scopePartial": bool(scope_partial),
                "binder": _bounded_text(node.get("binder"), 128) or None,
                "binderType": _bounded_text(node.get("binderType"), 600) or None,
                "term": _bounded_text(node.get("term"), 800),
                "type": _bounded_text(node.get("type"), 800),
                "truncated": bool(node.get("truncated")),
                "omittedProofArguments": int(node.get("omittedProofArguments", 0) or 0),
            })
        children = node.get("children", [])
        if isinstance(children, list):
            stack.extend(reversed(children))
    return nodes, bool(stack)


def _narrative_tactic_nodes(tactics, limit=192):
    nodes = []
    for index, tactic in enumerate(tactics[:limit]):
        if not isinstance(tactic, dict):
            continue
        goals = {}
        for key in ("goalsBefore", "goalsAfter"):
            values = tactic.get(key, [])
            goals[key] = [
                {
                    "target": _bounded_text(item.get("target"), 400),
                    "context": [
                        {"name": _bounded_text(local.get("name"), 128),
                         "contextIndex": local.get("contextIndex"),
                         "type": _bounded_text(local.get("type"), 240)}
                        for local in item.get("localContext", [])[:12]
                        if isinstance(local, dict)
                    ],
                }
                for item in values[:2] if isinstance(item, dict)
            ] if isinstance(values, list) else []
        source_range = tactic.get("sourceRange")
        nodes.append({
            "id": f"source:{index}",
            "syntax": _bounded_text(tactic.get("syntax"), 500),
            "sourceRange": source_range,
            "sourceMappingStatus": tactic.get("sourceMappingStatus"),
            "goals": goals,
            "referencedDeclarations": [
                _bounded_text(name, 256) for name in tactic.get("referencedDeclarations", [])[:16]
                if isinstance(name, str)
            ],
            "referencedLocals": [
                {"name": _bounded_text(local.get("name"), 128), "contextIndex": local.get("contextIndex")}
                for local in tactic.get("referencedLocals", [])[:16]
                if isinstance(local, dict)
            ],
            "opaque": bool(tactic.get("opaque")),
        })
    return nodes, max(0, len(tactics) - len(nodes))


def _bound_narrative_context(context):
    """Keep the cited Lean evidence packet within a predictable model budget."""
    evidence = context["evidence"]
    removed_terms = 0
    removed_observations = 0
    source_was_truncated = bool(context["coverage"]["selectedSourceTruncated"])
    context["coverage"]["contextBytes"] = 0

    def encoded_size():
        return len(json.dumps(context, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))

    while encoded_size() + 32 > MAX_NARRATIVE_CONTEXT_BYTES:
        observation_index = next(
            (index for index in range(len(evidence) - 1, 0, -1)
             if str(evidence[index].get("id", "")).startswith("source:")),
            None,
        )
        if observation_index is not None:
            evidence.pop(observation_index)
            removed_observations += 1
            continue

        term_indexes = [
            index for index, item in enumerate(evidence[1:], start=1)
            if str(item.get("id", "")).startswith("term:")
        ]
        if len(term_indexes) > 1:
            evidence.pop(term_indexes[-1])
            removed_terms += 1
            continue

        declaration = evidence[0] if evidence and evidence[0].get("id") == "declaration" else None
        source_text = declaration.get("source") if declaration else None
        if isinstance(source_text, str) and len(source_text) > 1024:
            keep = max(1024, len(source_text) // 2)
            half = keep // 2
            declaration["source"] = (
                source_text[:half] + "\n-- [selected source excerpt shortened for context budget] --\n"
                + source_text[-half:]
            )
            source_was_truncated = True
            continue
        raise ValueError("Lean evidence exceeds the bounded Chinese-reading context limit.")

    term_count = sum(str(item.get("id", "")).startswith("term:") for item in evidence)
    observation_count = sum(str(item.get("id", "")).startswith("source:") for item in evidence)
    context["coverage"].update({
        "proofTermNodesIncluded": term_count,
        "proofTermNodesTruncated": bool(context["coverage"]["proofTermNodesTruncated"] or removed_terms),
        "sourceObservationsIncluded": observation_count,
        "sourceObservationsOmitted": context["coverage"]["sourceObservationsOmitted"] + removed_observations,
        "selectedSourceTruncated": source_was_truncated,
        "partial": bool(
            context["coverage"]["partial"] or removed_terms or removed_observations or source_was_truncated
        ),
    })
    context_bytes = encoded_size()
    for _ in range(4):
        context["coverage"]["contextBytes"] = context_bytes
        next_size = encoded_size()
        if next_size == context_bytes:
            break
        context_bytes = next_size
    context["coverage"]["contextBytes"] = context_bytes
    return context


def project_narrative_context(project, relative_path, declaration, expected_sha256):
    """Return bounded evidence from Lean's imported term and source InfoTree.

    This is evidence for a human-reviewed language-model draft, not a proof of
    the generated prose. The source snippet is the selected declaration only.
    """
    traced = trace_project_declaration(
        project, relative_path, declaration, expected_sha256, include_proof_tree=True
    )
    tree = traced.pop("proofTree", None)
    if not isinstance(tree, dict):
        raise ValueError("Lean did not return the selected declaration's proof term.")
    target, source_bytes, _ = _read_project_declaration(
        project, relative_path, declaration, expected_sha256
    )
    source = source_bytes.decode("utf-8", errors="strict")
    records = _project_declaration_records(source)
    declaration_start = next((offset for offset, name in records if name == declaration), None)
    if declaration_start is None:
        raise ValueError("The selected theorem has no source range for a narrative draft.")
    source_range = traced.get("declarationRange")
    if not isinstance(source_range, dict):
        raise ValueError("Lean did not provide a mapped command range; no source will be sent to the narrative provider.")
    start_byte, end_byte = source_range.get("startByte"), source_range.get("endByte")
    if not isinstance(start_byte, int) or not isinstance(end_byte, int) or not (0 <= start_byte < end_byte <= len(source_bytes)):
        raise ValueError("Lean returned an invalid selected command range.")
    declaration_byte = len(source[:declaration_start].encode("utf-8"))
    # The parser may start at the first non-whitespace token.
    if start_byte > declaration_byte and source_bytes[declaration_byte:start_byte].strip():
        raise ValueError("The mapped command range does not contain the selected theorem header.")
    if end_byte <= declaration_byte:
        raise ValueError("The mapped command range ends before the selected theorem header.")
    snippet = source_bytes[start_byte:end_byte].decode("utf-8", errors="strict")
    source_truncated = len(snippet) > 32000
    if source_truncated:
        snippet = snippet[:16000] + "\n-- [middle of selected declaration omitted] --\n" + snippet[-16000:]
    source_range = {
        "startByte": start_byte,
        "endByte": end_byte,
        "start": _source_position(source_bytes, start_byte),
        "end": _source_position(source_bytes, end_byte),
    }
    terms, terms_truncated = _narrative_term_nodes(tree)
    raw_tactics = traced.get("tactics", [])
    tactics, tactics_omitted = _narrative_tactic_nodes(raw_tactics)
    # A bounded traversal can be incomplete even when its node count fits.
    # Record hidden proof arguments and clipped fields/context explicitly.
    def clipped(value):
        if isinstance(value, str):
            return value.endswith(" …[truncated]")
        if isinstance(value, dict):
            return any(clipped(item) for item in value.values())
        if isinstance(value, list):
            return any(clipped(item) for item in value)
        return False
    term_details_partial = any(node.get("truncated") or node.get("omittedProofArguments") or node.get("scopePartial") or clipped(node) for node in terms)
    tactic_details_partial = any(clipped(node) for node in tactics) or any(
        len(t.get("referencedDeclarations", [])) > 16 or len(t.get("referencedLocals", [])) > 16 or
        any(len(t.get(key, [])) > 2 or any(len(goal.get("localContext", [])) > 12 for goal in t.get(key, []))
            for key in ("goalsBefore", "goalsAfter"))
        for t in raw_tactics if isinstance(t, dict)
    )
    evidence = [{
        "id": "declaration",
        "kind": "selected-source",
        "path": relative_path,
        "sourceRange": source_range,
        "startByte": start_byte,
        "endByte": end_byte,
        "source": snippet,
    }, *terms, *tactics]
    context = {
        "schema": 1,
        "declaration": declaration,
        "source": {"path": relative_path, "module": traced.get("source", {}).get("module"),
                   "sha256": expected_sha256.lower(), "range": source_range},
        "proofStatus": traced.get("proofStatus"),
        "axioms": traced.get("axioms", []),
        "evidence": evidence,
        "coverage": {
            "proofTermNodesIncluded": len(terms),
            "proofTermNodesTruncated": terms_truncated,
            "proofTermDetailsPartial": term_details_partial,
            "sourceObservationDetailsPartial": tactic_details_partial,
            "sourceObservationsIncluded": len(tactics),
            "sourceObservationsOmitted": tactics_omitted,
            "selectedSourceTruncated": source_truncated,
            "partial": bool(terms_truncated or tactics_omitted or source_truncated or term_details_partial or tactic_details_partial),
        },
        "sourceTraceStatus": traced.get("traceStatus"),
        "proofSourceMapping": traced.get("proofSourceMapping"),
    }
    return _bound_narrative_context(context)

def _benchmark_occurrences(projection):
    """Resolve native local slots only inside their owning binder stack."""
    nodes, bindings = [], []
    if 'unavailable' in projection:
        return nodes, bindings

    def visit(node, scope, definition=None):
        path, kind, j = node['path'], node['kind'], node['judgment']
        eid = 'term:' + path
        edges = node['edges']
        ports = [{'role': edge['role'], 'index': edge.get('index'),
                  'producer': 'term:' + edge['node']['path']} for edge in edges]
        by_role = {(port['role'], port['index']): port['producer'] for port in ports}
        slot = node['binderSlot']
        binder = j['binder']
        if binder is not None:
            if slot is None or slot in scope:
                raise ValueError('Invalid binder extension in recursive projection.')
            if kind == 'let':
                definition = by_role.get(('value', None))
            binder = {**binder, 'id': 'bind:' + path, 'slot': slot, 'owner': eid,
                      'definition': definition, 'kind': 'definition' if definition or kind == 'let' else 'parameter'}
            bindings.append(binder)
        nodes.append({
            'id': eid, 'kind': kind, 'path': path, 'inputs': ports,
            'type': j['display'], 'claim': j['claim'], 'reference': j['globalHead'],
            'localHead': scope[j['localHead']] if j['localHead'] is not None else None,
            'scopeIds': list(scope.values()), 'introduces': binder['id'] if binder else None,
            'termUses': [scope[i] for i in j['termSlots']],
            'typeUses': [scope[i] for i in j['typeSlots']],
            'proofLet': j['proofLet'], 'opaque': kind == 'opaque',
            'sourceRange': None, 'granularity': 'unavailable',
            'reason': 'No checked term-to-source alignment',
        })
        for edge in edges:
            child_scope = scope
            value = None
            if edge['role'] == 'body':
                child_scope = {**scope, slot: binder['id']}
            # Lean validated the letFun encoding using propositionLetParts?.
            if j['proofLet'] and edge['role'] == 'argument' and edge['index'] == 3:
                value = by_role[('argument', 2)]
            visit(edge['node'], child_scope, value)

    visit(projection['root'], {})
    return nodes, bindings


def _identifier_evidence(trace, raw, lo, hi, declaration):
    """One record per original token. Preserve conflicts and wrapper counts."""
    grouped = {}
    omitted = 0
    for observation in trace.get('identifierRefs', []):
        ref = observation['reference']
        if ref == declaration:
            continue  # TermInfo may include the theorem's own header.
        span = observation.get('sourceRange')
        if not span or not lo <= span['startByte'] < span['endByte'] <= hi:
            omitted += 1
            continue
        key = span['startByte'], span['endByte']
        token = grouped.setdefault(key, {'sourceRange': span, 'heads': set(), 'observations': 0})
        token['heads'].add(ref)
        token['observations'] += 1
    result = []
    for i, ((a, b), token) in enumerate(sorted(grouped.items())):
        result.append({'id': f'identifier:{i}', 'kind': 'original-identifier',
                       'heads': sorted(token['heads']), 'observations': token['observations'],
                       'sourceRange': token['sourceRange'], 'spelling': raw[a:b].decode('utf-8'),
                       'granularity': 'identifier', 'alignment': 'unknown'})
    return result, omitted


def _benchmark_context(case, imported, trace, raw):
    """Keep the native complement and the complete, separate InfoTree channel."""
    name = case['declaration']
    decl = trace['declarationRange']
    records = _project_declaration_records(raw.decode())
    starts = [len(raw.decode()[:i].encode()) for i, n in records if n == name]
    if not decl or len(starts) != 1:
        raise ValueError('Missing or ambiguous benchmark declaration range.')
    lo, hi = decl['startByte'], decl['endByte']
    if not 0 <= lo < hi <= len(raw) or hi <= starts[0] or raw[starts[0]:lo].strip():
        raise ValueError('Wrong command range for selected declaration.')
    evidence = [{'id': 'declaration', 'kind': 'selected-source', 'sourceRange': decl,
                 'source': raw[lo:hi].decode()}]
    projection = imported['projection']
    nodes, bindings = _benchmark_occurrences(projection)
    evidence.extend(nodes)
    blocks = {}
    for i, tactic in enumerate(trace['tactics']):
        span = tactic.get('sourceRange')
        if span:
            a, b = span['startByte'], span['endByte']
            if not lo <= a < b <= hi:
                span = None
            else:
                raw[a:b].decode('utf-8', 'strict')
        block = None
        if span:
            block = blocks.setdefault((a, b), f'block:{len(blocks)}')
        evidence.append({**tactic, 'id': f'source:{i}', 'sourceRange': span,
                         'sourceMappingStatus': 'mapped_to_original_source' if span else 'unavailable',
                         'blockId': block, 'granularity': 'block' if block else 'unavailable',
                         'alignment': 'unknown'})
    tokens, omitted = _identifier_evidence(trace, raw, lo, hi, name)
    evidence.extend(tokens)
    token_partial = bool(omitted or trace.get('identifierRefsTruncated', True))
    axioms = imported['axioms']
    opaque = sum(n['opaque'] for n in nodes)
    partial = bool(token_partial or not nodes or opaque or 'sorryAx' in axioms or not blocks or
                   any(t.get('opaque') or not t.get('sourceRange') or not t.get('contextAvailable')
                       or (t.get('assignedProofTermCount') and not t.get('assignedProofTermsClosed'))
                       for t in evidence if t['id'].startswith('source:')))
    return {
        'schema': 2, 'declaration': name, 'source': {**trace['source'], 'range': decl},
        'proofStatus': ('contains_sorryAx' if 'sorryAx' in axioms else
                        'lean_checked_with_axioms' if axioms else 'lean_checked_no_axioms'),
        'axioms': axioms, 'universes': imported['universes'], 'statement': imported['statement'],
        'term': projection.get('term'), 'bindings': bindings, 'evidence': evidence,
        'coverage': {'partial': partial, 'proofTermNodesIncluded': len(nodes),
                     'projectionFailure': projection.get('unavailable'), 'opaqueTerms': opaque,
                     'sourceObservationsIncluded': len(trace['tactics']), 'sourceBlocks': len(blocks),
                     'identifierTokens': len(tokens), 'identifierUnmapped': omitted,
                     'identifierRefsTruncated': trace.get('identifierRefsTruncated', True),
                     'assertionAlignment': 'unresolved'},
        'sourceTraceStatus': trace['traceStatus'],
    }


def project_benchmark_contexts(project, cases):
    """Build once per module, audit and compare in one imported environment."""
    def read(c):
        return _read_project_declaration(project, c['path'], c['declaration'], c['sha256'])

    selected = [read(c) for c in cases]
    modules, built = [], set()
    for _, _, candidates in selected:
        for module in candidates:
            if module not in built:
                try:
                    _build_project_module(project, module)
                except ValueError as err:
                    if module != candidates[-1] and re.search('unknown (module|target)', str(err), re.I):
                        continue
                    raise
                built.add(module)
            modules.append(module)
            break
    source = 'import Lean\n' + ''.join('import ' + m + '\n' for m in sorted(built))
    source += '\n' + _proof_adapter() + '\nset_option maxHeartbeats 8000000 in\n#duet_benchmark '
    source += ', '.join(c['declaration'] for c in cases) + '\n'
    native = _run_lean(source, project, timeout_seconds=180, max_output_bytes=16 * 1024**2,
                       allow_sorry_output=True)
    if native.get('schema') != 1 or len(native.get('cases', [])) != len(cases):
        raise ValueError('Missing native benchmark results.')
    pairs = [(a, b) for i, a in enumerate(cases) for b in cases[i+1:]]
    if len(native.get('pairs', [])) != len(pairs):
        raise ValueError('Missing statement comparisons.')
    for (a, b), pair in zip(pairs, native['pairs']):
        if (pair.get('left') != a['declaration'] or pair.get('right') != b['declaration']
                or not isinstance(pair.get('statementDefEq'), bool)):
            raise ValueError('Unexpected statement comparison.')
        pair['labels'] = [a['label'], b['label']]
    contexts = []
    for c, module, imported in zip(cases, modules, native['cases']):
        if imported.get('module') != module or imported.get('declaration') != c['declaration']:
            raise ValueError('Imported theorem does not belong to the selected module.')
        trace = trace_project_declaration(project, c['path'], c['declaration'], c['sha256'],
                                          _built_module=module)
        contexts.append(_benchmark_context(c, imported, trace, read(c)[1]))
    for c in cases:
        read(c)
    return contexts, native['pairs']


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


def _trace_adapter(*, meta_helpers=False):
    """Load the InfoTree command, adapting helper visibility to Lean's toolchain."""
    adapter = (ROOT / "lean" / "InfoTreeTrace.lean").read_text(encoding="utf-8")
    if meta_helpers:
        replacements = (
            ("private def mergeTermReferences", "private meta def mergeTermReferences"),
            ("private partial def expressionDeclarations", "private meta partial def expressionDeclarations"),
            ("private def referencesFromTerm", "private meta def referencesFromTerm"),
            ("private partial def collectTermReferences", "private meta partial def collectTermReferences"),
            ("private def traceLocalContext", "private meta def traceLocalContext"),
            ("private def traceGoalJson", "private meta def traceGoalJson"),
            ("private def traceGoalsJson", "private meta def traceGoalsJson"),
            ("private def tracePositionJson", "private meta def tracePositionJson"),
            ("private def traceRangeJson", "private meta def traceRangeJson"),
            ("private partial def countTacticNodes", "private meta partial def countTacticNodes"),
            ("private def goalChanges", "private meta def goalChanges"),
            ("private def traceTacticJson", "private meta def traceTacticJson"),
            ("private def referencesFromAssignedGoals", "private meta def referencesFromAssignedGoals"),
            ("private partial def collectIdentifierRefs", "private meta partial def collectIdentifierRefs"),
            ("private partial def collectTacticTrace", "private meta partial def collectTacticTrace")
        )
        for marker, replacement in replacements:
            if adapter.count(marker) != 1:
                raise ValueError("InfoTree trace adapter helper declaration has changed unexpectedly.")
            adapter = adapter.replace(marker, replacement, 1)
    return adapter


def _proof_adapter():
    return (ROOT / "lean" / "Extract.lean").read_text(encoding="utf-8")


def _reading_adapter(project=None):
    """Use the native proof reader without unrelated editing/elaboration commands."""
    adapter = _proof_adapter()
    boundary = "/-- Rebuild exactly one expression path, elaborating the replacement in its actual scope. -/"
    if boundary not in adapter:
        raise ValueError("Native reading adapter boundary changed.")
    return adapter.split(boundary, 1)[0] + "\nend LeanDuetExtract\n"


def _adapter():
    return _proof_adapter() + "\n" + _trace_adapter()


def extract_file_readings(source, declarations, project=None, *, relative_path=None,
                          expected_sha256=None, working_directory=None):
    """Inspect a small batch in one Lean context with per-declaration axiom audits."""
    if (not isinstance(declarations, list) or not 1 <= len(declarations) <= 8
            or any(not isinstance(name, str) or len(name) > 512
                   or not LEAN_DECLARATION.fullmatch(name) for name in declarations)
            or len(set(declarations)) != len(declarations)):
        raise ValueError("Choose 1–8 distinct theorem or lemma names.")
    present = set(_project_declaration_names(source))
    if any(name not in present for name in declarations):
        raise ValueError("Choose named public theorems or lemmas from this file.")

    header = _project_header_end(source)
    prefix = source[:header] + "\nimport Lean\n\n" + source[header:].rstrip()
    if relative_path is not None:
        _, _, modules = _read_project_declaration(project, relative_path, declarations[0], expected_sha256)
        for module in modules:
            if not LEAN_MODULE.fullmatch(module):
                continue
            try:
                _build_project_module(project, module)
            except ValueError as error:
                message = str(error).lower()
                if "unknown module" not in message and "unknown target" not in message:
                    raise
            else:
                prefix = f"import Lean\nimport {module}"
                break

    commands = "\n".join(f"#duet_extract_fast {name}\n#print axioms {name}" for name in declarations)
    marker = "LEANDUET_FILE_READINGS_BEGIN"
    text = prefix + "\n\n" + _reading_adapter(project) + f'\n#eval IO.println "{marker}"\n' + commands + "\n"
    output = _run_lean(text, project, marker=marker, allow_sorry_output=True,
                       timeout_seconds=180, working_directory=working_directory)
    lines = output.splitlines()
    markers = [index for index, line in enumerate(lines)
               if line.strip() == marker or line.rstrip().endswith(" info: " + marker)]
    if len(markers) != 1:
        raise ValueError("Lean did not return one file reading audit boundary.")
    output = "\n".join(lines[markers[0] + 1:])
    if len(output.encode("utf-8")) > 12 * 1024 * 1024:
        raise ValueError("Proof reading batch exceeds the inspection limit.")
    results = {}
    for line in output.splitlines():
        if "LEANDUET_JSON:" not in line:
            continue
        payload = line.split("LEANDUET_JSON:", 1)[1]
        item = json.loads(payload)
        name = item.get("declaration")
        if name not in declarations or name in results:
            raise ValueError("Lean returned unexpected or duplicate proof evidence.")
        results[name] = (item if len(payload.encode("utf-8")) <= 2 * 1024 * 1024
                         else {"declaration": name, "error": "Proof tree exceeds the current inspection limit."})
    audits = {}
    for match in AXIOM_LINE.finditer(output):
        name = _axiom_audit_name(match.group(1))
        if name not in declarations:
            continue
        if name in audits:
            raise ValueError("Lean returned duplicate axiom evidence.")
        audits[name] = [item.strip() for item in (match.group(2) or "").split(",") if item.strip()]
    if set(results) != set(declarations) or set(audits) != set(declarations):
        raise ValueError("Lean did not return a proof and axiom audit for every selected declaration.")
    return [{**results[name], "axioms": audits[name],
             "axiomPolicy": axiom_policy_report(audits[name])} for name in declarations]


def extract(source, project=None, *, reading_only=False):
    name = _name(source)
    if re.search(r"\b(?:sorry|admit|sorryAx)\b", source):
        raise ValueError("Incomplete proofs cannot be inspected as verified derivations.")
    return _run_lean("import Lean\n" + source.rstrip() + "\n\n" + _adapter() +
                     ("\n#duet_extract_fast " if reading_only else "\n#duet_extract ") + name + "\n", project, timeout_seconds=180)



def _coalesce_trace_observations(tactics):
    """Collapse repeated InfoTree wrappers for one source/goal observation.

    Distinct source ranges or goal states remain distinct. The raw node
    multiplicity is retained in infoNodeCount; counts from duplicate wrappers
    are not added as if they were independent proof occurrences.
    """
    groups = {}
    order = []
    for index, tactic in enumerate(tactics):
        source_range = tactic.get("sourceRange")
        if source_range is None:
            key = "unranged:" + str(index)
        else:
            key = json.dumps([
                tactic.get("syntax"), source_range, tactic.get("contextAvailable"),
                tactic.get("goalsBefore"), tactic.get("goalsAfter")
            ], ensure_ascii=False, sort_keys=True)
        if key not in groups:
            groups[key] = {
                "record": dict(tactic),
                "declarations": list(tactic.get("referencedDeclarations", [])),
                "declaration_set": set(tactic.get("referencedDeclarations", [])),
                "locals": list(tactic.get("referencedLocals", [])),
                "local_set": {
                    (local.get("name"), local.get("contextIndex"))
                    for local in tactic.get("referencedLocals", [])
                },
                "info_node_count": 1,
                "term_info_count": tactic.get("termInfoCount", 0),
                "assigned_count": tactic.get("assignedProofTermCount", 0),
                "saw_assignment": tactic.get("assignedProofTermCount", 0) > 0,
                "assignments_closed": (
                    tactic.get("assignedProofTermCount", 0) == 0
                    or tactic.get("assignedProofTermsClosed", False)
                ),
            }
            order.append(key)
            continue
        group = groups[key]
        # Wrappers may disagree about the assigned goals. Never choose
        # one set of edges on the basis of source order.
        if group["record"].get("goalChanges") != tactic.get("goalChanges"):
            group["record"]["goalChanges"] = None
        group["info_node_count"] += 1
        group["term_info_count"] = max(
            group["term_info_count"], tactic.get("termInfoCount", 0)
        )
        group["assigned_count"] = max(
            group["assigned_count"], tactic.get("assignedProofTermCount", 0)
        )
        if tactic.get("assignedProofTermCount", 0) > 0:
            group["saw_assignment"] = True
            group["assignments_closed"] = (
                group["assignments_closed"]
                and tactic.get("assignedProofTermsClosed", False)
            )
        for name in tactic.get("referencedDeclarations", []):
            if name not in group["declaration_set"]:
                group["declaration_set"].add(name)
                group["declarations"].append(name)
        for local in tactic.get("referencedLocals", []):
            local_key = (local.get("name"), local.get("contextIndex"))
            if local_key not in group["local_set"]:
                group["local_set"].add(local_key)
                group["locals"].append(local)
    result = []
    for key in order:
        group = groups[key]
        record = group["record"]
        record["infoNodeCount"] = group["info_node_count"]
        record["termInfoCount"] = group["term_info_count"]
        record["assignedProofTermCount"] = group["assigned_count"]
        record["assignedProofTermsClosed"] = (
            group["saw_assignment"] and group["assignments_closed"]
        )
        record["referencedDeclarations"] = group["declarations"]
        record["referencedLocals"] = group["locals"]
        record["opaque"] = record["termInfoCount"] == 0
        record["opaqueRange"] = record["sourceRange"] if record["opaque"] else None
        record["opaqueMapping"] = (
            "No child TermInfo expression was recorded; opaque tactic syntax maps to sourceRange. References may still be observed from assigned goals."
            if record["opaque"] else None
        )
        result.append(record)
    return result


def trace(source, project=None):
    """Capture tactic ranges and goal/context snapshots from Lean's InfoTree.

    The initial adapter accepts one declaration preceded only by imports. It
    never treats indentation as proof dependency information.
    """
    name = _name(source)
    match = NAME.search(source)
    prelude = source[:match.start()]
    for line in prelude.splitlines():
        if line.strip() and not line.lstrip().startswith("import "):
            raise ValueError("InfoTree tracing accepts only imports before the declaration.")
    declaration = source[match.start():].strip()
    if re.search(r"\b(?:sorry|admit|sorryAx)\b", declaration):
        raise ValueError("Incomplete proofs cannot be traced as verified derivations.")
    adapter = _adapter()
    prefix = "import Lean\n" + prelude + adapter + "\n#duet_trace\n"
    output = _run_lean(prefix + declaration + "\n", project, "LEANDUET_TRACE_JSON:")
    marker = "LEANDUET_TRACE_JSON:"
    encoded = [line.split(marker, 1)[1] for line in output.splitlines() if marker in line]
    if len(encoded) != 1:
        raise ValueError("Lean did not produce exactly one InfoTree trace.")
    if len(encoded[0].encode("utf-8")) > MAX_OUTPUT:
        raise ValueError("InfoTree trace exceeds the current inspection limit.")
    result = json.loads(encoded[0])
    if result.get("schema") != 1:
        raise ValueError("Unsupported InfoTree trace schema.")
    byte_delta = len(prefix.encode("utf-8")) - len(prelude.encode("utf-8"))
    line_delta = prefix.count("\n") - prelude.count("\n")
    for tactic in result.get("tactics", []):
        for range_key in ("sourceRange", "opaqueRange"):
            source_range = tactic.get(range_key)
            if source_range is None:
                continue
            source_range["startByte"] -= byte_delta
            source_range["endByte"] -= byte_delta
            source_range["start"]["line"] -= line_delta
            source_range["end"]["line"] -= line_delta
            if source_range["startByte"] < 0 or source_range["endByte"] > len(source.encode("utf-8")):
                raise ValueError("InfoTree source range lies outside the supplied declaration.")
    raw_tactics = result.get("tactics", [])
    result["tactics"] = _coalesce_trace_observations(raw_tactics)
    result["tacticObservationCount"] = len(result["tactics"])
    result["declaration"] = name
    result["sourceEncoding"] = "UTF-8"
    result["rangeConvention"] = "half-open UTF-8 byte offsets; 1-based lines; 0-based Unicode-scalar columns"
    return result

def _safe_proof(source):
    if re.search(r"\b(?:sorry|admit|sorryAx)\b", source):
        raise ValueError("Incomplete proofs cannot be used in a typed replacement.")
    return source

def _candidate(name, type_text, term_text, prelude):
    def indent(s):
        return "\n".join("    " + line if line.strip() else "" for line in s.splitlines())
    return (prelude + "theorem " + name + " :\n" + indent(type_text) +
            " := by\n  exact (\n" + indent(term_text) + "\n  )\n")

def patch(source, path, replacement, project=None):
    """Check a replacement preview, never mutate the original source."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(replacement, str) or not replacement.strip() or len(replacement) > 16000:
        raise ValueError("Replacement must be a nonempty Lean term of at most 16000 characters.")
    _safe_proof(replacement)
    prelude = source[:NAME.search(source).start()]
    if any(line.strip() and not re.fullmatch(r"import\s+\S.*", line) for line in prelude.splitlines()):
        raise ValueError("Typed export currently supports only imports before the theorem.")
    adapter = _adapter()
    args = " ".join(json.dumps(x,ensure_ascii=False) for x in (path,replacement))
    result = _run_lean("import Lean\n" + source.rstrip() + "\n\n" + adapter +
                       "\n#duet_patch " + name + " " + args + "\n", project, timeout_seconds=180)
    unchanged = result.get("unchanged") is True
    candidate = source if unchanged else _safe_proof(_candidate(name, result["type"], result["term"], prelude))
    _run_lean(candidate + '\n#eval "LEANDUET_EXPORT_OK"\n', project, "LEANDUET_EXPORT_OK")
    if unchanged:
        return {"source":source, "path":path, "localType":result["localType"],
                "oldTerm":result["oldTerm"], "status":"checked", "statementDefEq":True,
                "proofShapePreserved":True, "surfaceHeaderChanged":False, "unchanged":True}
    other = "LeanDuetReplacementPreview"
    if name == other or re.search(r"\b" + other + r"\b", source):
        raise ValueError("Reserved preview declaration name.")
    renamed = _candidate(other, result["type"], result["term"], "")
    _run_lean("import Lean\n" + source.rstrip() + "\n\n" + renamed + "\n" + adapter +
              "\n#duet_compare " + name + " " + other + " " + args + "\n", project, "LEANDUET_TYPE_AND_SHAPE_MATCH", timeout_seconds=180)
    return {"source":candidate, "path":path, "localType":result["localType"],
            "oldTerm":result["oldTerm"], "status":"checked",
            "statementDefEq":True, "proofShapePreserved":True, "surfaceHeaderChanged":True, "unchanged":False}


_SIMPLE = r"[A-Za-z_][A-Za-z0-9_']{0,63}"
_RULE = r"[A-Za-z_][A-Za-z0-9_'.]{0,159}"

def _ordered_application(app):
    """Restricted named applications with bounded parenthesized arguments."""
    if not isinstance(app, str) or len(app) > 2000:
        return False
    if app == "?":
        return True
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*|[()]|[ \t]+", app)
    if "".join(tokens) != app:
        return False
    tokens = [t for t in tokens if not t.isspace()]
    forbidden = {"by", "fun", "match", "let", "have", "show", "do", "if", "then", "else", "where", "sorry", "admit", "sorryAx"}
    if len(tokens) > 80 or any(t in forbidden for t in tokens):
        return False
    pos = 0
    def parse(depth):
        nonlocal pos
        if depth > 8 or pos >= len(tokens) or not re.fullmatch(_RULE, tokens[pos]):
            return False
        pos += 1
        argc = 0
        while pos < len(tokens) and tokens[pos] != ")":
            argc += 1
            if argc > 8:
                return False
            if tokens[pos] == "(":
                pos += 1
                if not parse(depth + 1) or pos >= len(tokens) or tokens[pos] != ")":
                    return False
                pos += 1
            elif re.fullmatch(_SIMPLE, tokens[pos]):
                pos += 1
            else:
                return False
        return True
    return parse(0) and pos == len(tokens)

def infer_chain(source, path, steps, project=None):
    """Elaborate an ordered chain at the selected occurrence; never edit source."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    def annotation(value, label, *, optional=False):
        if optional and value is None:
            return
        if (not isinstance(value,str) or not value.strip() or len(value)>2000 or
            re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b",value)):
            raise ValueError("Expected "+label+".")

    emitted_steps=[0]
    def emit_sequence(sequence, inherited, depth=1, trace_scope=True, case_depth=0):
        if not isinstance(sequence,list) or not 1<=len(sequence)<=16 or depth>20:
            raise ValueError("Each proof scope needs 1–16 steps and nesting is bounded.")
        known=set(inherited)
        lines_out=[]
        trace_out=[]
        introduced=[]
        pad="  "*depth
        def add(line):
            lines_out.append(pad+line)
            trace_out.append(pad+line)
        for i,step in enumerate(sequence):
            emitted_steps[0]+=1
            if emitted_steps[0]>128:
                raise ValueError("The nested proof exceeds the 128-step elaboration budget.")
            if not isinstance(step,dict):
                raise ValueError("Expected a structured proof step.")
            kind=step.get("kind")
            last=i==len(sequence)-1
            if kind=="conclude" and last:
                app=step.get("application")
                if not _ordered_application(app):
                    raise ValueError("Expected an ordered application of a named rule.")
                ty=step.get("type")
                annotation(ty,"a single conclusion proposition",optional=True)
                if ty is not None:
                    add("show "+ty)
                add("exact?" if app=="?" else "exact "+app)
                continue
            goal_operation_specs = {
                "and-intro": ("conjunction-introduction", "intuitionistic", ("first", "second"), "constructor", "And.intro"),
                "iff-intro": ("iff-introduction", "intuitionistic", ("forward", "reverse"), "constructor", "Iff.intro"),
                "exists-intro": ("existential-introduction", "dependent-function", ("witness-property",), "constructor", "Exists.intro"),
                "classical-reductio": ("classical-reductio", "classical", ("contradiction",), "classical-principle", "Classical.byContradiction"),
                "nat-induction": ("nat-induction", "inductive", ("base", "successor"), "recursor", "Nat.rec"),
            }
            if kind in goal_operation_specs:
                if not last:
                    raise ValueError("A goal operation closes the current proof and must be its final step.")
                operation_kind, logic, expected_ids, closure_kind, closure_name = goal_operation_specs[kind]
                ty = step.get("type")
                annotation(ty, "a single goal-operation target")
                operation = step.get("goalOperation")
                if (not isinstance(operation, dict) or operation.get("kind") != operation_kind or
                    operation.get("parentGoal") != ty or operation.get("logic") != logic):
                    raise ValueError("The goal operation is missing its matching semantic plan.")
                closure = operation.get("closure")
                if not isinstance(closure, dict) or (closure.get("kind"), closure.get("name")) != (closure_kind, closure_name):
                    raise ValueError("The goal operation has an inconsistent closure.")
                planned = operation.get("subgoals")
                subgoals = step.get("subgoals")
                if (not isinstance(planned, list) or not isinstance(subgoals, list) or
                    tuple(item.get("id") for item in planned if isinstance(item, dict)) != expected_ids or
                    len(planned) != len(expected_ids) or len(subgoals) != len(expected_ids)):
                    raise ValueError("The goal operation has the wrong ordered subgoals.")
                for expected, subgoal in zip(planned, subgoals):
                    if (not isinstance(subgoal, dict) or subgoal.get("id") != expected.get("id") or
                        subgoal.get("goal") != expected.get("goal")):
                        raise ValueError("The child proof does not match its planned goal.")
                    annotation(subgoal.get("goal"), "a single subgoal proposition")
                if kind in ("and-intro", "iff-intro", "exists-intro") and any(
                    item.get("contextDelta") != [] for item in planned
                ):
                    raise ValueError("This goal operation does not introduce child-local objects.")
                def child_proof(subgoal, inherited_names, child_depth):
                    child_steps = subgoal.get("steps")
                    body, body_trace, _ = emit_sequence(
                        child_steps, inherited_names, child_depth, False, case_depth
                    )
                    last_child = child_steps[-1] if isinstance(child_steps, list) and child_steps else None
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

def declaration_signatures(names, imports=(), project=None, *, source=None, trusted_definition_source=False):
    """Inspect exact declarations in a trusted Lean environment; no proof search.

    The signature is the existing checked kernel judgment for a constant with
    rigid universe parameters. Binder roles are observations from Lean's actual
    telescope, not guessed from names or the printed type.
    """
    pattern = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
    if (not isinstance(names, (list, tuple)) or not 1 <= len(names) <= 16
            or any(not isinstance(n, str) or len(n) > 200 or not pattern.fullmatch(n) for n in names)
            or len(set(names)) != len(names)):
        raise ValueError("Request one to sixteen distinct exact ASCII Lean declaration names.")
    if (not isinstance(imports, (list, tuple)) or len(imports) > 16
            or any(not isinstance(m, str) or len(m) > 200 or not pattern.fullmatch(m) for m in imports)):
        raise ValueError("Use at most sixteen exact trusted Lean module names.")
    header = "\n".join("import " + m for m in dict.fromkeys(("Lean", *imports)))
    if source is not None:
        if trusted_definition_source:
            # The caller is the explicit trusted-source definition reader,
            # not the proof-patching endpoint. Preserve the original source.
            if not isinstance(source, str) or not source.strip() or len(source.encode("utf-8")) > 128 * 1024:
                raise ValueError("Choose a trusted Lean source of at most 128 KiB.")
        else:
            _name(source)
            _safe_proof(source)
        if imports:
            raise ValueError("Use imports in the selected source revision.")
        header = "import Lean\n" + source.rstrip()
    adapter = (ROOT / "lean" / "Extract.lean").read_text(encoding="utf-8")
    result = _run_lean(header + "\n\n" + adapter + "\n#duet_signatures " +
                       json.dumps(",".join(names)) + "\n", project, timeout_seconds=120)
    if (result.get("schema") != 1 or result.get("format") != "leanduet.declaration-signatures"
            or [entry.get("name") for entry in result.get("entries", [])] != list(names)):
        raise ValueError("Unexpected declaration signature inventory.")
    return result



def _validated_declaration_plan(plan, path):
    if not isinstance(plan, dict) or plan.get("schema") != 1 or plan.get("format") != "leanduet.declaration-application-plan":
        raise ValueError("Invalid declaration application plan.")
    rule = plan.get("rule")
    if not isinstance(rule, str) or len(rule) > 200 or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", rule):
        raise ValueError("Expected an exact declaration name.")
    rows = plan.get("arguments")
    if plan.get("path") != path or not isinstance(plan.get("goal"), list) or not isinstance(rows, list) or len(rows) > 128:
        raise ValueError("Invalid goal or telescope.")
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or row.get("index") != i or row.get("kind") not in ("local", "infer", "instance", "proof", "hole"):
            raise ValueError("Invalid binder assignment.")
        if row["kind"] == "local" and (type(row.get("slot")) is not int or row["slot"] < 0 or not isinstance(row.get("name"), list) or not isinstance(row.get("type"), list)):
            raise ValueError("Invalid local identity.")
        if row["kind"] == "proof" and (not isinstance(row.get("term"), list) or not isinstance(row.get("context"), list) or len(row["context"]) > 128):
            raise ValueError("Expected a structural subproof term and target context.")
        if row["kind"] == "proof" and "substitution" in row:
            p = row["substitution"]
            if (not isinstance(p, dict) or p.get("schema") != 1 or p.get("format") != "leanduet.dependent-proof-substitution"
                    or not isinstance(p.get("source"), dict) or not isinstance(p["source"].get("context"), list)
                    or not isinstance(p.get("assignments"), list) or len(p["assignments"]) > 128
                    or p.get("targetContext") != row["context"] or p.get("term") != row["term"]):
                raise ValueError("Invalid dependent proof substitution.")
    mode, allow_holes = plan.get("mode", "check"), plan.get("allowHoles", False)
    if mode not in ("check", "infer") or type(allow_holes) is not bool or (not allow_holes and any(r["kind"] == "hole" for r in rows)):
        raise ValueError("Invalid application mode or proof obligation.")
    return {"rule": rule, "goal": plan["goal"], "arguments": rows, "mode": mode, "allowHoles": allow_holes}


def check_open_context(source, path, plan, project=None):
    """Check a context morphism, not the open term or any proof obligation."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if (not isinstance(plan, dict) or plan.get("schema") != 1
            or plan.get("format") != "leanduet.open-context-substitution"
            or plan.get("status") != "requires-native-check" or plan.get("targetPath") != path):
        raise ValueError("Expected an open context substitution plan for this path.")
    payload = {key: plan.get(key) for key in ("sourceContext", "targetContext", "assignments")}
    if any(not isinstance(v, list) or len(v) > 128 for v in payload.values()):
        raise ValueError("Invalid substitution telescope.")
    encoded = json.dumps(payload, ensure_ascii=False)
    if len(encoded.encode("utf-8")) > 200000:
        raise ValueError("Context substitution exceeds size limit.")
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, encoded))
    result = _run_lean("import Lean\n" + source.rstrip() + "\n\n" + _adapter() +
                       "\n#duet_check_open_context " + name + " " + args + "\n", project)
    if result != {"schema": 1, "format": "leanduet.open-context-check",
                  "status": "context-checked", "proofChecked": False}:
        raise ValueError("Unexpected native context check result.")
    return result


def rebuild_open_occurrence(source, path, plan, project=None):
    """Reconstruct named metavariables in one live target context, never close a proof."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if (not isinstance(plan, dict) or plan.get("schema") != 1
            or plan.get("format") != "leanduet.open-context-substitution"
            or plan.get("status") != "requires-native-check" or plan.get("targetPath") != path):
        raise ValueError("Expected an open context substitution plan for this path.")
    payload = {key: plan.get(key) for key in ("sourceContext", "targetContext", "assignments",
        "occurrences", "term", "type", "sourceTerm", "sourceType")}
    if any(not isinstance(payload[k], list) or len(payload[k]) > 128
           for k in ("sourceContext", "targetContext", "assignments", "occurrences")):
        raise ValueError("Invalid open occurrence telescope.")
    if "solutions" in plan:
        solutions = plan["solutions"]
        if not isinstance(solutions, list) or len(solutions) > 128 or any(not isinstance(row, dict) or not isinstance(row.get("id"), str) for row in solutions):
            raise ValueError("Invalid explicit solutions.")
        payload.update(solutions=solutions, resolvedTerm=plan.get("resolvedTerm"), resolvedType=plan.get("resolvedType"))
    encoded = json.dumps(payload, ensure_ascii=False)
    if len(encoded.encode("utf-8")) > 200000:
        raise ValueError("Open occurrence plan exceeds size limit.")
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, encoded))
    result = _run_lean("import Lean\n" + source.rstrip() + "\n\n" + _adapter() +
                       "\n#duet_rebuild_open_occurrence " + name + " " + args + "\n", project)
    solved = {row["id"] for row in payload.get("solutions", [])}
    residual = [row.get("id") for row in payload["occurrences"] if row.get("id") not in solved]
    if (result.get("schema") != 1 or result.get("format") != "leanduet.open-occurrence-check"
            or result.get("status") != ("open-checked" if residual else "closed-term-checked") or result.get("proofChecked") is not False
            or result.get("holes") != residual
            or result.get("term") != (payload.get("resolvedTerm") if solved else payload["term"]) or result.get("type") != (payload.get("resolvedType") if solved else payload["type"])):
        raise ValueError("Unexpected native open occurrence check result.")
    return result


def apply_declaration_plans(source, path, plans, project=None):
    """Check alternatives independently in one native context; never rank by truth alone."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(plans, list) or not 1 <= len(plans) <= 8:
        raise ValueError("Use one to eight declaration application plans.")
    rows = [_validated_declaration_plan(plan, path) for plan in plans]
    payload = json.dumps(rows, ensure_ascii=False)
    if len(payload.encode("utf-8")) > 200000:
        raise ValueError("Declaration application batch exceeds size limit.")
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, payload))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_apply_plans "+name+" "+args+"\n", project, timeout_seconds=180)
    if (result.get("schema") != 1 or result.get("format") != "leanduet.declaration-application-results"
            or [(row.get("index"), row.get("rule")) for row in result.get("results", [])]
               != [(i, row["rule"]) for i, row in enumerate(rows)]):
        raise ValueError("Unexpected declaration application results.")
    return result


def apply_declaration_plan(source, path, plan, project=None):
    """Check a positional application; no arbitrary term text is accepted."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    validated = _validated_declaration_plan(plan, path)
    if validated["mode"] != "check" or validated["allowHoles"]:
        raise ValueError("Use batched application for inference or open obligations.")
    rule, rows = validated["rule"], validated["arguments"]
    payload = json.dumps({"goal": plan["goal"], "arguments": rows}, ensure_ascii=False)
    if len(payload.encode("utf-8")) > 200000:
        raise ValueError("Declaration application plan exceeds size limit.")
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, rule, payload))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_apply_plan "+name+" "+args+"\n", project)
    if result.get("format") != "leanduet.kernel-judgment" or result.get("schema") != 1:
        raise ValueError("Unexpected declaration application result.")
    return result


def inspect_recursive_proof(source, path, project=None):
    """Read a bounded recursive proof projection in one native Lean session."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_proof_ir "+name+" "+json.dumps(path)+"\n",project, timeout_seconds=180, max_output_bytes=2 * 1024 * 1024)
    if result.get("schema")!=1 or result.get("format")!="leanduet.recursive-proof-ir" or result.get("selectedPath")!=path:
        raise ValueError("Unexpected recursive proof IR.")
    return result


def inspect_ir(source, path, formula="", project=None):
    """Export a revision-local typed judgment as structural kernel syntax."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(formula,str) or len(formula)>4000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit)\b",formula):
        raise ValueError("Expected a single formula expression.")
    args=" ".join(json.dumps(x,ensure_ascii=False) for x in (path,formula))
    result=_run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+"\n#duet_ir "+name+" "+args+"\n",project, timeout_seconds=180)
    if result.get("format")!="leanduet.kernel-judgment" or result.get("schema")!=1:
        raise ValueError("Unexpected semantic IR format.")
    return result

def object_obligations(source, path, rule, expected, objects, proofs=None, project=None):
    """Check a data-valued declaration and expose its missing proof conditions."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(rule, str) or len(rule) > 160 or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", rule):
        raise ValueError("Expected an exact declaration name.")
    if not isinstance(expected, str) or not expected.strip() or len(expected)>3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b", expected):
        raise ValueError("Expected a single object type expression.")
    proofs = [] if proofs is None else proofs
    for values, allow_hole in [(objects, False), (proofs, True)]:
        if not isinstance(values, list) or len(values)>8 or any(not isinstance(x,str) or not (re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']{0,63}",x) or (allow_hole and x=="?")) for x in values):
            raise ValueError("Use up to eight local argument names; ? marks a missing proof.")
    payload = json.dumps(dict(rule=rule, expected=expected, objects=objects, proofs=proofs), ensure_ascii=False)
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, payload))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_object_obligations "+name+" "+args+"\n", project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.object-obligations":
        raise ValueError("Unexpected object construction result.")
    return result


def _validated_discourse_steps(steps):
    if not isinstance(steps, list) or not 1 <= len(steps) <= 3:
        raise ValueError("Expected one to three discourse steps.")
    def formula(f):
        if not isinstance(f, str) or not f.strip() or len(f) > 3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b", f):
            raise ValueError("Expected a mathematical proposition.")
        return f
    payload = []
    for i, step in enumerate(steps):
        if not isinstance(step, dict) or not isinstance(step.get("premises"), list) or not 1 <= len(step["premises"]) <= 3:
            raise ValueError("Invalid discourse step.")
        premises = []
        for p in step["premises"]:
            if not isinstance(p, dict):
                raise ValueError("Invalid discourse premise.")
            if p.get("kind") == "previous-conclusion" and i > 0:
                premises.append({"kind": "previous-conclusion"})
            elif p.get("kind") == "formula":
                premises.append({"kind": "formula", "text": formula(p.get("text"))})
            else:
                raise ValueError("Unresolved discourse reference.")
        if i and sum(p["kind"] == "previous-conclusion" for p in premises) != 1:
            raise ValueError("Each continuation must reference the preceding conclusion exactly once.")
        row = {"premises": premises, "conclusion": formula(step.get("conclusion"))}
        if "rule" in step or "objects" in step:
            rule, objects = step.get("rule"), step.get("objects", [])
            if not isinstance(rule,str) or len(rule)>160 or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",rule):
                raise ValueError("Expected exact declaration name.")
            if not isinstance(objects,list) or len(objects)>8 or any(not isinstance(x,str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']{0,63}",x) for x in objects):
                raise ValueError("Expected explicit local object names.")
            row.update(rule=rule,objects=objects)
        payload.append(row)
    return payload


def discourse_passage(source, path, steps, project=None):
    """Validate ordered discourse with explicit preceding-proof dependencies."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    payload = _validated_discourse_steps(steps)
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, json.dumps(payload, ensure_ascii=False)))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_discourse_passage "+name+" "+args+"\n", project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.discourse-passage-results":
        raise ValueError("Unexpected discourse passage result.")
    return result


def _validated_intro_request(request):
    if not isinstance(request,dict) or not isinstance(request.get("introductions"),list) or not 1 <= len(request["introductions"]) <= 3:
        raise ValueError("Expected one to three introductions.")
    introductions = []
    for row in request["introductions"]:
        if not isinstance(row,dict) or row.get("kind") not in ("arbitrary","assume") or not isinstance(row.get("name"),str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']{0,63}",row["name"]):
            raise ValueError("Invalid introduction.")
        ty = row.get("type")
        if not isinstance(ty,str) or not ty.strip() or len(ty)>3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b",ty):
            raise ValueError("Expected a single introduction type.")
        introductions.append(dict(kind=row["kind"],name=row["name"],type=ty))
    payload = dict(introductions=introductions,steps=_validated_discourse_steps(request.get("steps")))
    return payload


def intro_discourse(source, path, request, project=None):
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    payload = _validated_intro_request(request)
    args = " ".join(json.dumps(x,ensure_ascii=False) for x in (path,json.dumps(payload,ensure_ascii=False)))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_intro_discourse "+name+" "+args+"\n",project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.intro-discourse":
        raise ValueError("Unexpected introduction discourse result.")
    return result


def _validated_witness_request(request):
    if not isinstance(request,dict):
        raise ValueError("Expected a witness request.")
    payload = {}
    for key in ("source","witness","propertyName"):
        value = request.get(key)
        if not isinstance(value,str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']{0,63}",value):
            raise ValueError("Expected exact local names.")
        payload[key] = value
    prop = request.get("property")
    if not isinstance(prop,str) or not prop.strip() or len(prop)>3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b",prop):
        raise ValueError("Expected a witness property proposition.")
    payload["property"] = prop
    payload["steps"] = _validated_discourse_steps(request.get("steps"))
    return payload


def witness_discourse(source, path, request, project=None):
    """Open a local existential witness, check a passage, then close the scope."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path,str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}",path):
        raise ValueError("Invalid proof node path.")
    payload = _validated_witness_request(request)
    args = " ".join(json.dumps(x,ensure_ascii=False) for x in (path,json.dumps(payload,ensure_ascii=False)))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_witness_discourse "+name+" "+args+"\n",project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.witness-discourse":
        raise ValueError("Unexpected witness discourse result.")
    return result


def _validated_draft_plan(plan, *, document=False):
    """Return a native payload and explicit imports; never accept source code."""
    if not isinstance(plan, dict):
        raise ValueError("Expected a draft context.")
    name, bindings, goal = plan.get("name"), plan.get("bindings"), plan.get("goal")
    ident = r"[A-Za-z_][A-Za-z0-9_']{0,63}"
    qualified = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    def valid_name(value, pattern=ident):
        return isinstance(value, str) and len(value) <= 160 and re.fullmatch(pattern, value)
    def expression(value):
        if not isinstance(value, str) or not value.strip() or len(value) > 3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b", value):
            raise ValueError("Expected a single mathematical expression.")
        return value
    if not valid_name(name, qualified) or not isinstance(bindings, list) or len(bindings) > 32:
        raise ValueError("Invalid declaration name or context length.")
    context, seen = [], set()
    for row in bindings:
        if not isinstance(row, dict) or not valid_name(row.get("name")) or row.get("name") in seen or row.get("kind") not in ("given", "assume", "instance", "define"):
            raise ValueError("Expected distinct, typed context binders.")
        seen.add(row["name"])
        binding = dict(name=row["name"], kind=row["kind"], type=expression(row.get("type")))
        if row["kind"] == "define":
            binding["value"] = expression(row.get("value"))
        elif "value" in row:
            raise ValueError("Only a definition may have a value.")
        context.append(binding)
    imports = plan.get("imports", [])
    if not isinstance(imports, list) or len(imports) > 8 or any(not valid_name(m, qualified) for m in imports):
        raise ValueError("Invalid imported module names.")
    if plan.get("kind") == "definition":
        if not document:
            raise ValueError("Global definitions require a document environment.")
        if plan.get("universes"):
            raise ValueError("Explicit universe parameters are not yet supported.")
        return dict(kind="definition", name=name, bindings=context,
                    type=expression(plan.get("type")), value=expression(plan.get("value"))), imports
    if plan.get("kind", "theorem") != "theorem":
        raise ValueError("Unsupported document declaration kind.")
    mode, request = plan.get("mode"), plan.get("request")
    if mode == "intro":
        request = _validated_intro_request(request)
    elif mode == "witness":
        request = _validated_witness_request(request)
    elif mode == "application" and isinstance(request, dict):
        rule, objects, proofs = request.get("rule"), request.get("objects"), request.get("proofs")
        if not valid_name(rule, qualified):
            raise ValueError("Expected an exact native declaration name.")
        for values, allow_hole in ((objects, False), (proofs, True)):
            if not isinstance(values, list) or len(values) > 8 or any(
                    not (valid_name(v) or (allow_hole and v == "?")) for v in values):
                raise ValueError("Use up to eight local arguments; ? is a missing proof.")
        request = dict(rule=rule, objects=objects, proofs=proofs)
    elif mode == "passage" and isinstance(request, dict):
        request = dict(steps=_validated_discourse_steps(request.get("steps")))
    else:
        raise ValueError("Unsupported draft operation.")
    if plan.get("universes"):
        raise ValueError("Explicit universe parameters are not yet supported in native draft contexts.")
    payload = dict(name=name, bindings=context, goal=expression(goal), mode=mode, request=request)
    return payload, imports


def draft_discourse(plan, project=None, *, runner=None):
    """Check a new mathematical context directly; no seed theorem or goal assumption."""
    payload, imports = _validated_draft_plan(plan)
    source = "import Lean\n" + "".join("import " + m + "\n" for m in imports if m != "Lean")
    args = json.dumps(json.dumps(payload, ensure_ascii=False), ensure_ascii=False)
    text = source + "\n" + _adapter() + "\n#duet_draft_discourse " + args + "\n"
    result = runner(text) if runner is not None else _run_lean(text, project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.draft-discourse":
        raise ValueError("Unexpected native draft result.")
    return result


def read_definitions(source, names, project=None):
    """Read selected definitions from an explicitly trusted Lean source."""
    if not isinstance(source, str) or not source.strip() or len(source.encode("utf-8")) > 128 * 1024:
        raise ValueError("Choose a trusted Lean source of at most 128 KiB.")
    if not isinstance(names, list) or not 1 <= len(names) <= 8 or any(
            not isinstance(n, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", n)
            for n in names) or len(set(names)) != len(names):
        raise ValueError("Choose one to eight distinct explicit definition names.")
    # Only conventional, explicit module imports are recovered. The original
    # trusted source, not an inferred import environment, is used for reading.
    masked = _mask_project_comments_and_strings(source)
    imports = []
    for row in re.finditer(r"(?m)^[ \t]*import[ \t]+([^\r\n]+)", masked):
        for module in row.group(1).split():
            if not LEAN_MODULE.fullmatch(module):
                raise ValueError("Unsupported import syntax in definition source.")
            if module not in imports:
                imports.append(module)
    if len(imports) > 8:
        raise ValueError("Definition document exceeds import limit.")
    payload = json.dumps(json.dumps(names, ensure_ascii=False), ensure_ascii=False)
    result = _run_lean("import Lean\n" + source.rstrip() + "\n\n" + _adapter()
                       + "\n#duet_read_definitions " + payload + "\n", project,
                       timeout_seconds=120, max_output_bytes=2 * 1024 * 1024)
    if (result.get("schema") != 1 or result.get("format") != "leanduet.definition-reading"
            or [e.get("name") for e in result.get("entries", [])] != names):
        raise ValueError("Unexpected native definition reading.")
    result["imports"] = imports
    return result


def draft_document(plans, project=None, *, runner=None):
    """Elaborate an ordered document in one isolated native environment."""
    if not isinstance(plans, list) or not 1 <= len(plans) <= 8:
        raise ValueError("Expected one to eight named mathematical declarations.")
    payloads, imports, names = [], [], []
    for plan in plans:
        payload, modules = _validated_draft_plan(plan, document=True)
        name = payload["name"]
        if name in names:
            raise ValueError("Duplicate document declaration: " + name)
        names.append(name)
        payloads.append(payload)
        imports.extend(m for m in modules if m not in imports)
    if len(imports) > 8:
        raise ValueError("Document imports exceed the native limit.")
    payload = json.dumps(payloads, ensure_ascii=False)
    if len(payload.encode("utf-8")) > 64 * 1024:
        raise ValueError("Native document exceeds payload limit.")
    from native_environment import prepare_project_imports
    prepare_project_imports(project, imports)
    source = "import Lean\n" + "".join("import " + m + "\n" for m in imports if m != "Lean")
    text = source + "\n" + _adapter() + "\n#duet_draft_document " + json.dumps(payload, ensure_ascii=False) + "\n"
    if runner is None:
        result = _run_lean(text, project, timeout_seconds=180, max_output_bytes=2 * 1024 * 1024)
    else:
        # Keep imports, adapter and earlier commands byte-stable across edits.
        # No browser-provided Lean source is executed.
        commands = ["#duet_document_begin " + json.dumps(json.dumps(names, ensure_ascii=False), ensure_ascii=False)]
        for index, plan in enumerate(payloads):
            command = dict(index=index, prior=names[:index], plan=plan)
            commands.append("#duet_document_section " + json.dumps(json.dumps(command, ensure_ascii=False), ensure_ascii=False))
        document_text = source + "\n" + _adapter() + "\n" + "\n".join(commands) + "\n"
        result = runner(document_text, names)
    sections = result.get("sections")
    if (result.get("schema") != 1 or result.get("format") != "leanduet.native-document"
            or not isinstance(sections, list) or [s.get("name") for s in sections] != names):
        raise ValueError("Unexpected native document result.")
    blocked = False
    for row in sections:
        status = row.get("status")
        if blocked:
            if status != "not-elaborated" or row.get("result") is not None:
                raise ValueError("Native document crossed an unresolved declaration.")
        elif status not in ("kernel-admitted", "blocked") or not isinstance(row.get("result"), dict):
            raise ValueError("Invalid native document section.")
        else:
            blocked = status == "blocked"
    if result.get("complete") is not (not blocked):
        raise ValueError("Native document completion mismatch.")
    return result


def discourse_applications(source, path, premises, conclusion, project=None):
    """Discover direct typed applications from explicit mathematical clauses."""
    name = _name(source)
    _safe_proof(source)
    if not isinstance(path, str) or not re.fullmatch(r"root(?:/(?:body|value|arg[0-9]+)){0,16}", path):
        raise ValueError("Invalid proof node path.")
    if not isinstance(premises, list) or not 1 <= len(premises) <= 3:
        raise ValueError("Expected one to three premises.")
    for f in [*premises, conclusion]:
        if not isinstance(f, str) or not f.strip() or len(f) > 3000 or re.search(r"[\r\n;{}]|/-|--|:=|\b(?:by|sorry|admit|sorryAx)\b", f):
            raise ValueError("Expected a single mathematical proposition.")
    payload = json.dumps(dict(premises=premises, conclusion=conclusion), ensure_ascii=False)
    args = " ".join(json.dumps(x, ensure_ascii=False) for x in (path, payload))
    result = _run_lean("import Lean\n"+source.rstrip()+"\n\n"+_adapter()+
                       "\n#duet_discourse "+name+" "+args+"\n", project)
    if result.get("schema") != 1 or result.get("format") != "leanduet.discourse-applications":
        raise ValueError("Unexpected discourse application result.")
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
    executable = shutil.which(os.environ.get("LEANDUET_INFORMATH_BIN", "RunInformath"))
    if not root or not Path(root).is_dir() or not executable:
        raise ValueError("Install Informath separately and set LEANDUET_INFORMATH_ROOT and optionally LEANDUET_INFORMATH_BIN.")
    if project:
        raise ValueError("Informath project-mode interoperability is not yet implemented. Use a standalone proof.")
    _safe_proof(source)
    # Upstream's current Lean exporter targets a newer Lean version. The user
    # must provide a compatible upstream installation and toolchain.
    with tempfile.TemporaryDirectory(prefix="leanduet-informath-") as directory:
        path = Path(directory) / "Proof.lean"
        path.write_text(source, encoding="utf-8")
        env = os.environ.copy()
        env["INFORMATH_ROOT"] = str(Path(root).resolve())
        if os.environ.get("LEANDUET_INFORMATH_TOOLCHAIN"):
            env["ELAN_TOOLCHAIN"] = os.environ["LEANDUET_INFORMATH_TOOLCHAIN"]
        r = subprocess.run([str(Path(executable).resolve()), "-from-formalism=lean", "-proof-text",
                            "-export-dir=" + directory, str(path)],
                           cwd=Path(root).resolve(), env=env, capture_output=True, text=True,
                           encoding="utf-8", errors="replace", timeout=90)
        manifest = path.with_suffix(".json")
        declarations = []
        if not r.returncode and manifest.is_file() and manifest.stat().st_size <= MAX_OUTPUT:
            records = json.loads(manifest.read_text(encoding="utf-8"))
            if isinstance(records, list):
                declarations = [{k: row[k] for k in ("lean", "dk", "statement", "line", "endLine") if k in row}
                                for row in records if isinstance(row, dict) and row.get("kind") == "theorem"]
    if r.returncode:
        raise ValueError("Informath failed:\n" + r.stderr[-3000:])
    if not r.stdout.strip() or len(r.stdout.encode()) > MAX_OUTPUT:
        raise ValueError("Informath returned empty or oversized output.")
    return {"narrative": r.stdout, "provider": "Informath", "verifiedAlignment": False,
            "sourceSha256": hashlib.sha256(source.encode()).hexdigest(), "declarations": declarations}
