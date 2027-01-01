"""Shared CLI for npm, Python and source checkouts."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

VERSION = "0.1.0-alpha.2"


def main():
    parser = argparse.ArgumentParser(prog="leanduet", description="Run the local LeanDuet workbench. Only open trusted projects.")
    parser.add_argument("--version", action="version", version="leanduet " + VERSION)
    parser.add_argument("command", choices=("start", "open", "doctor", "restore"), nargs="?", default="start")
    parser.add_argument("directory", nargs="?", type=Path)
    parser.add_argument("--into", type=Path, help="new folder for restore ARCHIVE")
    parser.add_argument("--port", type=int, default=8765, help="0 selects a free loopback port")
    args = parser.parse_args()
    if args.command == "restore":
        if not args.directory or not args.into:
            parser.error("Use leanduet restore ARCHIVE --into NEW_FOLDER")
        if __package__:
            from .file_workspace import restore_snapshot
        else:
            from file_workspace import restore_snapshot
        from zipfile import BadZipFile
        try:
            restore_snapshot(args.directory, args.into)
        except (ValueError, KeyError, OSError, TypeError, BadZipFile) as error:
            parser.error(str(error))
        print("Restored sources to", args.into)
        return
    if args.into:
        parser.error("--into requires restore")
    if (args.command == "open") != bool(args.directory):
        parser.error("Use leanduet open <project-path> to mount a folder.")
    if not 0 <= args.port <= 65535:
        parser.error("Port must be between 0 and 65535.")
    root = Path(__file__).resolve().parent
    if args.command == "doctor":
        print("Python", sys.version.split()[0], sys.executable)
        for name in ("lean", "lake", "node"):
            executable = shutil.which(name)
            try:
                if executable:
                    result = subprocess.run([executable, "--version"], cwd=root, capture_output=True,
                                            text=True, timeout=10, check=True)
                    print(name, result.stdout.strip(), executable)
                    continue
            except (OSError, subprocess.SubprocessError) as error:
                print(error)
            print(name, "unavailable.", "Install Node.js 18+ for document compilation." if name == "node"
                  else "Install elan and the toolchain specified by lean-toolchain for native checks.")
        return
    command = [str(root / "server.py"), "--port", str(args.port)]
    if args.directory:
        command.extend(["--workspace", str(args.directory.resolve())])
    # Windows execv flattens argv without quoting paths and detaches the
    # service from the launcher. Keep the same process and argument list.
    import runpy
    sys.path.insert(0, str(root))
    sys.argv = command
    runpy.run_path(sys.argv[0], run_name="__main__")


if __name__ == "__main__":
    main()
