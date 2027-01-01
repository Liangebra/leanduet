"""File operations for an explicitly mounted local Lean/Markdown workspace."""
import hashlib
import io
import json
import uuid
import re
import os
from pathlib import Path, PurePosixPath
import stat
import tempfile
from threading import Lock
from zipfile import ZIP_DEFLATED, ZipFile

SUFFIXES = {".lean", ".md", ".markdown", ".tex"}
CONFIG = ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")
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
            or any(part.endswith((" ", ".")) or re.fullmatch(
                r"(?:CON|PRN|AUX|NUL|CONIN[$]|CONOUT[$]|(?:COM|LPT)[1-9¹²³])",
                part.split(".", 1)[0].rstrip(), re.IGNORECASE) for part in path.parts)
            or any(part.startswith(".") or part in SKIP for part in path.parts)
            or any(c in value for c in '\\:\0\r\n')):
        raise ValueError("Use a relative .lean, .md, .markdown or .tex path inside the workspace.")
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

    def project_sources(self):
        """Read a bounded source snapshot, including root Lake metadata."""
        with self.lock:
            paths = self.list_files()["paths"]
            for name in CONFIG:
                if (self.root / name).exists() and name not in paths:
                    paths.append(name)
            rows, total = [], 0
            for path in paths:
                data, _ = self.read_bytes(self.root / path if path in CONFIG else self.target(path))
                total += len(data)
                if total > 128 * 1024**2:
                    raise ValueError("Source snapshot exceeds 128 MiB. Select a smaller folder.")
                rows.append(dict(path=path, content=data.decode("utf-8"), revision=revision(data)))
            return rows

    def snapshot(self):
        import semantic
        rows = self.project_sources()
        paths = {item["path"] for item in rows}
        if len({path.casefold() for path in paths}) != len(paths):
            raise FileConflict("Project has case-colliding paths.")
        stream = io.BytesIO()
        manifest = {"format": "leanduet.sources.v1", "files": [],
                    "scope": "Saved UTF-8 math sources and root Lake configuration only. No proof verification, build products or dependency checkout."}
        with ZipFile(stream, "w", ZIP_DEFLATED) as archive:
            for row in rows:
                path = row["path"]
                text = row.pop("content")
                archive.writestr(path, text.encode())
                if path.lower().endswith(".lean"):
                    row["documentCandidates"] = [str(PurePosixPath(path).with_suffix(ext))
                        for ext in (".md", ".markdown", ".tex")
                        if str(PurePosixPath(path).with_suffix(ext)) in paths]
                    row["theoremCandidates"] = [{"offset": offset, "name": name}
                        for offset, name in semantic._project_declaration_records(text)]
                row["status"] = "source-only"
                manifest["files"].append(row)
        # Check both file membership and revisions after generating the index.
        if {r["path"]: r["revision"] for r in self.project_sources()} != {
                r["path"]: r["revision"] for r in rows}:
            raise FileConflict("Workspace changed during export.")
        with ZipFile(stream, "a", ZIP_DEFLATED) as archive:
            archive.writestr("leanduet-workspace.json", json.dumps(manifest, ensure_ascii=False))
        return stream.getvalue()

    def directory(self, path):
        if not isinstance(path, str) or not path:
            raise ValueError("Enter a folder path.")
        return self.target(path + "/check.md").parent

    def fingerprint(self, target):
        if target.is_file():
            return revision(self.read_bytes(target)[0])
        if not target.is_dir():
            raise ValueError("Missing folder.")
        digest = hashlib.sha256()
        for entry in sorted(target.iterdir()):
            if entry.is_symlink() or entry.name.startswith(".") or entry.name in SKIP:
                raise ValueError("Folder contains hidden, generated or linked files.")
            if not entry.is_dir():
                relative_path(entry.relative_to(self.root).as_posix())
            digest.update(json.dumps([entry.name, entry.is_dir(), self.fingerprint(entry)]).encode())
        return digest.hexdigest()

    def manage(self, op, path, destination=None, expected=None, folder=False):
        with self.lock:
            resolve = self.directory if folder else self.target
            source = resolve(path)
            if op == "mkdir" and folder:
                source.mkdir(parents=True, exist_ok=False)
                return {"path": path}
            if source.is_dir() != folder:
                raise ValueError("File or folder type mismatch.")
            current = self.fingerprint(source)
            if op == "inspect":
                return {"revision": current}
            if expected != current:
                raise FileConflict("Disk contents changed. Inspect again before moving.")
            if op == "trash":
                trash = self.root / ".leanduet-trash"
                if trash.is_symlink():
                    raise ValueError("Invalid trash folder.")
                target = trash / uuid.uuid4().hex / path
            elif op == "move":
                target = resolve(destination)
            else:
                raise ValueError("Unknown file operation.")
            if target.exists() or source in target.parents:
                raise FileConflict("Destination exists or is inside the source.")
            target.parent.mkdir(parents=True, exist_ok=True)
            if folder:
                # Only a checked source tree may be renamed. No recursive deletion.
                source.rename(target)
            else:
                # An exclusive hard link cannot overwrite a newly created destination.
                os.link(source, target)
                source.unlink()
            return {"path": target.relative_to(self.root).as_posix()}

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
    if not isinstance(entries, list) or not 1 <= len(entries) <= 513:
        raise ValueError("An export contains between 1 and 513 files.")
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


def restore_snapshot(archive_path, directory):
    """Extract only validated, revision-matched regular sources into a new root."""
    root = Path(directory)
    with ZipFile(archive_path) as archive:
        infos = archive.infolist()
        if len(infos) > 50005 or sum(i.file_size for i in infos) > 160 * 1024**2:
            raise ValueError("Archive exceeds workspace limits.")
        names = {item.filename.casefold() for item in infos}
        if len(names) != len(infos):
            raise ValueError("Duplicate paths.")
        index = json.loads(archive.read("leanduet-workspace.json"))
        if index["format"] != "leanduet.sources.v1":
            raise ValueError("Unknown workspace format.")
        pending = {}
        for record in index["files"]:
            name = record["path"]
            if name not in CONFIG:
                relative_path(name)
            if name in pending or archive.getinfo(name).file_size > MAX_FILE:
                raise ValueError("Duplicate or oversized source.")
            data = archive.read(name)
            data.decode("utf-8")
            if revision(data) != record["revision"]:
                raise ValueError("Source digest mismatch.")
            pending[name] = data
        if len(pending) + 1 != len(infos):
            raise ValueError("Unlisted workspace files.")
        root.mkdir(exist_ok=False)
        for name, data in pending.items():
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as output:
                output.write(data)
