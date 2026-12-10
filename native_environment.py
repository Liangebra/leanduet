"""Conservative invalidation for local trusted mathematical workspaces.

Source/configuration files are content hashed; compiled artifacts are tracked
by path, inode, size and nanosecond timestamps. This is an edit epoch, not a
cryptographic certificate of the Lean environment. Unknown external LEAN_PATH
and symlinked trees disable reuse.
"""
import hashlib
import os
from pathlib import Path
import secrets
import json
import subprocess
import re
import sys
import shutil
import threading

ROOT = Path(__file__).resolve().parent
_BOOT = secrets.token_hex(16)
_LOCK = threading.Lock()
_BUILD_LOCK = threading.Lock()
_CONFIG = {"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"}
_SKIP = {".git", "node_modules", "__pycache__"}
_MAX_FILES = 100000
_DIGESTS = {}


def environment_revision(project=None, workspace=None):
    root = Path(project or workspace or ROOT).resolve()
    h = hashlib.sha256()
    h.update(repr((_BOOT, str(root), shutil.which("lean"), shutil.which("lake"),
                   os.environ.get("ELAN_TOOLCHAIN"), os.environ.get("LEAN_PATH"),
                   os.environ.get("LEAN_SYSROOT"))).encode())
    reusable = not any(os.environ.get(k) for k in ("LEAN_PATH", "LEAN_SYSROOT"))
    for path in (ROOT / "lean" / "Extract.lean", ROOT / "lean" / "InfoTreeTrace.lean",
                 ROOT / "lean-toolchain", ROOT / "semantic.py"):
        if path.is_file():
            h.update(path.read_bytes())
    # Untracked path dependencies are not covered by the project walk.
    if project is not None:
        manifest = root / 'lake-manifest.json'
        try:
            packages = json.loads(manifest.read_text(encoding='utf-8')).get('packages', [])
            if any(p.get('type') != 'git' for p in packages):
                reusable = False
        except (OSError, ValueError, TypeError, AttributeError):
            reusable = False
    try:
        command = ['lake','env','lean'] if project else ['lean']
        tool = subprocess.run(command+['--print-prefix'], cwd=project or ROOT, capture_output=True,
                              text=True, timeout=15, check=True).stdout.strip()
        version = subprocess.run(command+['--version'], cwd=project or ROOT, capture_output=True,
                                 text=True, timeout=15, check=True).stdout.strip()
        h.update(repr((tool,version)).encode())
        tool_root = Path(tool).resolve(strict=True)
        if project is not None:
            search = subprocess.run(['lake','env',sys.executable,'-c','import os; print(os.environ.get("LEAN_PATH", ""))'],
                                    cwd=project,capture_output=True,text=True,timeout=15,check=True).stdout.strip()
            for entry in search.split(os.pathsep):
                if entry:
                    resolved = (root / entry).resolve()
                    if not resolved.is_relative_to(root) and not resolved.is_relative_to(tool_root):
                        reusable = False
            h.update(search.encode())
    except (OSError, subprocess.SubprocessError):
        reusable = False
        tool_root = None
    count = 0
    with _LOCK:
        roots = [(root, 'project')]
        if tool_root is not None:
            roots.append((tool_root / 'lib' / 'lean', 'toolchain'))
        for tree, label in roots:
          for directory, dirs, files in os.walk(tree, followlinks=False):
            base = Path(directory)
            dirs[:] = sorted(d for d in dirs if d not in _SKIP)
            if any((base / d).is_symlink() for d in dirs):
                reusable = False
            for name in sorted(files):
                path = base / name
                if path.suffix not in {".lean", ".olean", ".ilean", ".ir"} and name not in _CONFIG:
                    continue
                count += 1
                if count > _MAX_FILES:
                    return {"epoch": secrets.token_hex(32), "reusable": False, "files": count}
                try:
                    if path.is_symlink():
                        reusable = False
                        continue
                    st = path.stat()
                    h.update(repr((label, path.relative_to(tree).as_posix(), st.st_ino,
                                   st.st_size, st.st_mtime_ns, st.st_ctime_ns)).encode())
                    if path.suffix == ".lean" or name in _CONFIG:
                        identity=(st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns)
                        old=_DIGESTS.get(path)
                        if old is None or old[0]!=identity:
                            old=(identity,hashlib.sha256(path.read_bytes()).digest())
                            if len(_DIGESTS)>=_MAX_FILES: _DIGESTS.clear()
                            _DIGESTS[path]=old
                        h.update(old[1])
                except OSError:
                    reusable = False
        # A missing / changed elan toolchain must not be concealed by browser cache.
        lean = shutil.which("lean")
        if lean:
            try:
                st = Path(lean).stat()
                h.update(repr((st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)).encode())
            except OSError:
                reusable = False
        else:
            reusable = False
    return {"epoch": h.hexdigest(), "reusable": reusable, "files": count}


def prepare_project_imports(project, imports):
    """Delegate cross-file rebuilds to Lake's actual dependency graph.

    Only validated explicit module names are built, never the whole project.
    Toolchain-provided modules already have their own pinned artifacts.
    """
    if not isinstance(imports, list) or len(imports) > 8 or any(
        not isinstance(m, str) or len(m) > 160 or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", m)
        for m in imports):
        raise ValueError("Expected explicit Lean import modules.")
    if project is None:
        return
    modules = list(dict.fromkeys(m for m in imports if m.split(".")[0] not in {"Lean", "Init", "Std", "Lake"}))
    if not modules:
        return
    with _BUILD_LOCK:
        try:
            result = subprocess.run(["lake", "build", *("+" + m for m in modules)], cwd=project,
                                    capture_output=True, text=True, encoding="utf-8", errors="replace",
                                    timeout=300, check=False)
        except subprocess.TimeoutExpired as exc:
            raise ValueError("Building the imported module dependency closure timed out.") from exc
        if result.returncode:
            raise ValueError("Lake could not update the imported mathematical environment:\n" +
                             (result.stdout + result.stderr)[-8000:])
