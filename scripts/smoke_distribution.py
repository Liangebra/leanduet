"""Check the same local HTTP boundary in an archive or container."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import urllib.request
import urllib.error

def request(url, path="/", data=None, headers=None, timeout=45):
    raw = None if data is None else json.dumps(data).encode()
    req = urllib.request.Request(url + path, data=raw,
        headers={"Content-Type": "application/json", **(headers or {})})
    try:
        local = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with local.open(req, timeout=timeout) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def smoke(url, lean_required=False):
    deadline = time.monotonic() + 45
    while True:
        try:
            status, body = request(url, timeout=2)
            break
        except OSError:
            if time.monotonic() >= deadline:
                raise
            time.sleep(.25)
    assert status == 200 and b"LeanDuet" in body, (status, body[:100])
    assert request(url, headers={"Host": "example.invalid"})[0] == 403
    assert request(url, headers={"Origin": "https://example.invalid"})[0] == 403
    status, body = request(url, "/api/check",
        {"source": "theorem distribution_identity (P : Prop) (h : P) : P := h"})
    result = json.loads(body)
    assert status == 200, result
    assert result["status"] in ({"passed"} if lean_required else {"passed", "unavailable"}), result
    status, body = request(url, "/api/native-environment", {"imports": []})
    revision = json.loads(body)
    assert status == 200 and isinstance(revision.get("epoch"), str) and isinstance(revision.get("reusable"), bool), revision
    print("Distribution smoke passed:", result["status"])


def smoke_archive(launcher):
    with tempfile.TemporaryDirectory(prefix="leanduet-smoke-") as directory, \
         tempfile.TemporaryFile(mode="w+t", encoding="utf-8") as log:
        process = subprocess.Popen(
            [sys.executable, str(launcher.resolve()), "--port", "0", "--workspace", directory],
            stdout=log, stderr=log,
        )
        try:
            deadline = time.monotonic() + 90
            while process.poll() is None and time.monotonic() < deadline:
                log.seek(0)
                url = next((line.strip().removeprefix("LeanDuet: ") for line in log
                            if line.startswith("LeanDuet: ")), None)
                if url:
                    break
                time.sleep(.25)
            else:
                raise RuntimeError("Archive server did not report its listening address.")
            smoke(url)
            status, body = request(url, "/api/files/save", {
                "path": "Proof.md", "content": "# Archive smoke\n", "revision": None,
            })
            assert status == 200, body
            assert (Path(directory) / "Proof.md").read_text(encoding="utf-8") == "# Archive smoke\n"
        except Exception:
            log.seek(0)
            print(log.read(), file=sys.stderr)
            raise
        finally:
            if process.poll() is None:
                process.terminate()
                process.wait(timeout=10)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--url", default="http://127.0.0.1:8765")
    parser.add_argument("--require-lean", action="store_true")
    parser.add_argument("--launch", type=Path, help="Run an extracted archive on a free local port.")
    args = parser.parse_args()
    if args.launch:
        smoke_archive(args.launch)
    else:
        smoke(args.url, args.require_lean)
