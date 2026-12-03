"""File operations for an explicitly mounted local Lean/Markdown workspace."""
import hashlib
import io
import os
from pathlib import Path, PurePosixPath
import stat
import tempfile
from threading import Lock
from zipfile import ZIP_DEFLATED, ZipFile

SUFFIXES = {".lean", ".md", ".markdown"}
SKIP = {".git", ".lake", "node_modules", "build", "dist", "__pycache__"}
MAX_FILE = 2 * 1024 * 1024


class FileConflict(ValueError):
    """The disk revision differs from the editor's saved revision."""


def relative_path(value):
    if not isinstance(value, str) or not 1 <= len(value) <= 512:
        raise ValueError("Enter a relative Lean or Markdown filename.")
    path = PurePosixPath(value)
    if (path.is_absolute() or str(path) != value or not path.parts
            or path.suffix.lower() not in SUFFIXES
            or any(part.startswith(".") or part in SKIP for part in path.parts)
            or any(c in value for c in '\\:\0\r\n')):
        raise ValueError("Use a relative .lean, .md or .markdown path inside the workspace.")
    return path


def revision(data):
    return hashlib.sha256(data).hexdigest()


class FileWorkspace:
    def __init__(self, root):
        self.root = Path(root).resolve(strict=True)
        if not self.root.is_dir():
            raise ValueError("The workspace root must be a directory.")
        self.lock = Lock()

    def target(self, value):
        path = relative_path(value)
        target = self.root
        for part in path.parts:
            target = target / part
            if target.is_symlink():
                raise ValueError("Symbolic links are outside the file workspace.")
        return target

    def list_files(self):
        paths = []
        for parent, directories, files in os.walk(self.root):
            directories[:] = [name for name in directories
                              if not name.startswith(".") and name not in SKIP
                              and not (Path(parent) / name).is_symlink()]
            for name in files:
                target = Path(parent) / name
                if name.startswith(".") or target.suffix.lower() not in SUFFIXES:
                    continue
                try:
                    path = relative_path(target.relative_to(self.root).as_posix())
                    if stat.S_ISREG(target.lstat().st_mode):
                        paths.append(str(path))
                except (OSError, ValueError):
                    continue
                if len(paths) > 50000:
                    raise ValueError("Workspace contains more than 50,000 source files.")
        return {"root": self.root.name, "paths": sorted(paths)}

    def read_bytes(self, target):
        try:
            info = target.lstat()
        except FileNotFoundError:
            raise ValueError("Workspace file does not exist.") from None
        if not stat.S_ISREG(info.st_mode):
            raise ValueError("Workspace files must be regular files.")
        with target.open("rb") as source:
            data = source.read(MAX_FILE + 1)
        if len(data) > MAX_FILE:
            raise ValueError("Workspace file exceeds 2 MiB.")
        return data, stat.S_IMODE(info.st_mode)

    def read(self, path):
        with self.lock:
            data, _ = self.read_bytes(self.target(path))
        return {"path": path, "content": data.decode("utf-8"), "revision": revision(data)}

    def save(self, path, content, expected):
        if not isinstance(content, str):
            raise ValueError("File content must be UTF-8 text.")
        data = content.encode("utf-8")
        if len(data) > MAX_FILE:
            raise ValueError("Workspace file exceeds 2 MiB.")
        with self.lock:
            target = self.target(path)
            if expected is None:
                target.parent.mkdir(parents=True, exist_ok=True)
                try:
                    with target.open("xb") as output:
                        output.write(data)
                except FileExistsError:
                    raise FileConflict("This path already exists. Open it before saving.") from None
            else:
                previous, mode = self.read_bytes(target)
                if revision(previous) != expected:
                    raise FileConflict("The file changed on disk. Your editor draft is still open.")
                # Preserve the original file's newline convention for browser textareas.
                if b"\r\n" in previous and b"\n" not in previous.replace(b"\r\n", b""):
                    data = data.replace(b"\r\n", b"\n").replace(b"\n", b"\r\n")
                temporary = None
                try:
                    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as output:
                        temporary = Path(output.name)
                        output.write(data)
                    temporary.chmod(mode)
                    if self.read_bytes(self.target(path))[0] != previous:
                        raise FileConflict("The file changed on disk. Your editor draft is still open.")
                    os.replace(temporary, target)
                finally:
                    if temporary is not None:
                        temporary.unlink(missing_ok=True)
        return {"path": path, "revision": revision(data)}


def pack_files(entries):
    if not isinstance(entries, list) or not 1 <= len(entries) <= 257:
        raise ValueError("An export contains between 1 and 257 files.")
    used = set()
    size = 0
    result = io.BytesIO()
    with ZipFile(result, "w", compression=ZIP_DEFLATED) as archive:
        for entry in entries:
            path = str(relative_path(entry["path"]))
            content = entry["content"].encode("utf-8")
            if path.casefold() in used:
                raise ValueError(f"Duplicate export path: {path}")
            used.add(path.casefold())
            size += len(content)
            if size > 8 * MAX_FILE:
                raise ValueError("Export exceeds 16 MiB.")
            archive.writestr(path, content)
    return result.getvalue()
