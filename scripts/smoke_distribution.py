"""Check the same local HTTP boundary in an archive or container."""
import argparse
import json
import time
import urllib.request
import urllib.error

def request(url, path="/", data=None, headers=None):
    raw = None if data is None else json.dumps(data).encode()
    req = urllib.request.Request(url + path, data=raw,
        headers={"Content-Type": "application/json", **(headers or {})})
    try:
        with urllib.request.urlopen(req, timeout=45) as response:
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        return error.code, error.read()


def smoke(url, lean_required=False):
    deadline = time.monotonic() + 45
    while True:
        try:
            status, body = request(url)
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
    print("Distribution smoke passed:", result["status"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--url", default="http://127.0.0.1:8765")
    parser.add_argument("--require-lean", action="store_true")
    args = parser.parse_args()
    smoke(args.url, args.require_lean)
