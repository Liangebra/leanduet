"""Build the portable archive from tracked, explicitly selected source paths."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PATHS = (
    "LICENSE", "README.md", "README.zh-CN.md", "README.ja.md",
    "lean-toolchain", "server.py", "semantic.py", "lean_lsp.py", "native_environment.py", "file_workspace.py", "launch.py",
    "start.sh", "start.bat", "web", "lean", "examples", "docs", "research",
    "scripts",
)


def build(ref, version, output):
    if not re.fullmatch(r"v\d+\.\d+\.\d+(?:-alpha\.\d+)?", version):
        raise ValueError("Expected a version such as v0.1.0-alpha.1.")
    output.mkdir(parents=True, exist_ok=True)
    stem = "leanduet-" + version
    archive = output / (stem + ".zip")
    checksum = output / (stem + ".sha256")
    revision = output / (stem + ".commit")
    if archive.exists() or checksum.exists() or revision.exists():
        raise ValueError("Release artifact already exists; use a fresh output directory.")
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", ref + "^{commit}"], cwd=ROOT, text=True
    ).strip()
    with archive.open("xb") as handle:
        subprocess.run(
            ["git", "archive", "--format=zip", "--prefix=" + stem + "/", commit, *PATHS],
            cwd=ROOT, stdout=handle, check=True,
        )
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    checksum.write_text(digest + "  " + archive.name + "\n", encoding="ascii")
    revision.write_text(commit + "\n", encoding="ascii")
    print(f"{archive}: {commit} sha256={digest}")
    return archive


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--version", required=True)
    parser.add_argument("--output", type=Path, default=ROOT / "dist")
    args = parser.parse_args()
    build(args.ref, args.version, args.output)
