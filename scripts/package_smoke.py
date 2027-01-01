"""Build both registry archives and test installations outside the checkout."""
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
import venv
import tomllib

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "dist" / "packages"
version = json.loads((ROOT / "package.json").read_text())["version"]
assert tomllib.loads((ROOT / "pyproject.toml").read_text())["project"]["version"] == version.replace("-alpha.", "a")
npm = shutil.which("npm")


def run(*cmd, cwd=ROOT):
    subprocess.run(cmd, cwd=cwd, check=True)


def exercise(cmd, cwd):
    for option in ("--version", "--help", "doctor"):
        output = subprocess.check_output([*cmd, option], cwd=cwd, text=True)
        if option == "--version":
            assert output.strip() == "leanduet " + version
    with subprocess.Popen([*cmd, "open", str(cwd), "--port", "0"], cwd=cwd,
                          stdout=subprocess.PIPE, text=True) as process:
        try:
            url = process.stdout.readline().strip().removeprefix("LeanDuet: ")
            assert url.startswith("http://127.0.0.1:"), url
            for path in ["/", "/app.mjs", "/file-workspace.mjs"]:
                assert urllib.request.urlopen(url + path, timeout=10).read()
            request = urllib.request.Request(url + "/api/files/list", data=b"{}",
                                             headers={"Content-Type": "application/json"})
            try:
                reply = json.load(urllib.request.urlopen(request, timeout=10))
            except urllib.error.HTTPError as error:
                raise AssertionError(error.read().decode()) from error
            assert "Demo.lean" in reply["paths"], reply
        finally:
            if sys.platform == "win32":
                subprocess.run(["taskkill", "/F", "/T", "/PID", str(process.pid)], check=False)
            else:
                process.terminate()
            process.wait(timeout=15)


OUT.mkdir(parents=True, exist_ok=True)
run(npm, "pack", "--pack-destination", OUT)
run(sys.executable, "-m", "build", "--outdir", OUT)
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    cwd = root / "project with spaces"
    cwd.mkdir()
    (cwd / "Demo.lean").write_text("def demo := 1")
    prefix = root / "local"
    run(npm, "install", "-g", "--prefix", prefix, "--offline", "--no-audit", next(OUT.glob("*.tgz")), cwd=cwd)
    base = prefix if os.name == "nt" else prefix / "lib"
    exercise(["node", base / "node_modules/leanduet/bin/leanduet.cjs"], cwd)
    if os.name != "nt":
        run(prefix / "bin/leanduet", "--version", cwd=cwd)
    run(npm, "uninstall", "-g", "--prefix", prefix, "leanduet", cwd=cwd)
    env = root / "venv"
    venv.create(env, with_pip=True)
    python = env / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    pip = [python, "-m", "pip"]
    wheel = next(OUT.glob("*.whl"))
    run(*pip, "install", "--no-index", wheel, cwd=cwd)
    exercise([python, "-m", "leanduet"], cwd)
    run(*pip, "install", "--no-index", "--upgrade", "--force-reinstall", wheel, cwd=cwd)
    run(python.with_name("leanduet.exe" if os.name == "nt" else "leanduet"), "--version", cwd=cwd)
    run(*pip, "uninstall", "-y", "leanduet", cwd=cwd)
