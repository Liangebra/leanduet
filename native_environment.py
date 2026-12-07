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
import shutil
import threading

ROOT = Path(__file__).resolve().parent
_BOOT = secrets.token_hex(16)
_LOCK = threading.Lock()
_CONFIG = {"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"}
_SKIP = {".git", "node_modules", "__pycache__"}
_MAX_FILES = 250000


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
    # A project may refer to packages outside its root. Without complete
    # discovery of those roots, do not claim stable project-level reuse.
    if project is not None:
        reusable = False
    count = 0
    with _LOCK:
        for directory, dirs, files in os.walk(root, followlinks=False):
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
                    h.update(repr((path.relative_to(root).as_posix(), st.st_ino,
                                   st.st_size, st.st_mtime_ns, st.st_ctime_ns)).encode())
                    if path.suffix == ".lean" or name in _CONFIG:
                        h.update(path.read_bytes())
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
