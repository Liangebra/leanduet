"""One-shot Lean language-server completion for trusted local documents."""
import json
import os
from pathlib import Path
import queue
import shutil
import signal
import subprocess
import tempfile
import threading
import time

ROOT=Path(__file__).resolve().parent
MAX_MESSAGE=16*1024*1024

def read_message(stream):
    headers={}
    while True:
        line=stream.readline(4096)
        if not line:
            raise EOFError("Lean language server closed its stream.")
        if line in (b"\r\n",b"\n"):
            break
        key,sep,value=line.decode("ascii").partition(":")
        if not sep:
            raise ValueError("Invalid LSP header.")
        headers[key.lower()]=value.strip()
    size=int(headers["content-length"])
    if not 0<size<=MAX_MESSAGE:
        raise ValueError("Oversized LSP message.")
    data=stream.read(size)
    if len(data)!=size:
        raise EOFError("Incomplete LSP message.")
    return json.loads(data)

def write_message(stream,message):
    data=json.dumps({"jsonrpc":"2.0",**message},ensure_ascii=False).encode("utf-8")
    stream.write(f"Content-Length: {len(data)}\r\n\r\n".encode("ascii")+data)
    stream.flush()

def complete(source,line,character,project=None):
    if type(line) is not int or type(character) is not int or line<0 or character<0:
        raise ValueError("Expected a nonnegative UTF-16 LSP position.")
    lines=source.split("\n")
    if line>=len(lines) or character>len(lines[line].encode("utf-16-le"))//2:
        raise ValueError("Completion position is outside the document.")
    command=["lake","env","lean","--server"] if project else ["lean","--server"]
    if not shutil.which(command[0]):
        raise ValueError("Lean toolchain not available.")
    cwd=Path(project or ROOT).resolve()
    with tempfile.TemporaryDirectory(prefix="leanduet-lsp-") as d:
        file=Path(d)/"Completion.lean"
        file.write_text(source,encoding="utf-8")
        uri=file.as_uri()
        proc=subprocess.Popen(command,cwd=cwd,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL,start_new_session=(os.name=="posix"))
        inbox=queue.Queue(maxsize=256)
        def reader():
            try:
                while True:
                    inbox.put(read_message(proc.stdout))
            except Exception as e:
                try: inbox.put(e,timeout=0.1)
                except queue.Full: pass
        threading.Thread(target=reader,daemon=True).start()
        deadline=time.monotonic()+40
        def send(message): write_message(proc.stdin,message)
        def response(identifier):
            while True:
                try: m=inbox.get(timeout=max(0,deadline-time.monotonic()))
                except queue.Empty: raise ValueError("Lean completion timed out.")
                if isinstance(m,Exception): raise ValueError(str(m))
                if "method" in m and "id" in m:
                    # Never run commands requested by a server; answer standard
                    # configuration queries with empty settings.
                    result=[None]*len(m.get("params",{}).get("items",[])) if m["method"]=="workspace/configuration" else None
                    send({"id":m["id"],"result":result})
                elif m.get("id")==identifier:
                    if m.get("error"): raise ValueError(str(m["error"].get("message","Lean LSP error")))
                    return m.get("result")
        try:
            send({"id":1,"method":"initialize","params":{"processId":os.getpid(),"rootUri":cwd.as_uri(),
                 "capabilities":{"general":{"positionEncodings":["utf-16"]},"textDocument":{"completion":{"completionItem":{"snippetSupport":False,"insertReplaceSupport":True}}}}}})
            response(1)
            send({"method":"initialized","params":{}})
            send({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"languageId":"lean4","version":1,"text":source}}})
            # Lean's test synchronization request waits for elaboration of this
            # document version before querying the native completion handler.
            send({"id":2,"method":"textDocument/waitForDiagnostics","params":{"uri":uri,"version":1}})
            response(2)
            send({"id":3,"method":"textDocument/completion","params":{"textDocument":{"uri":uri},"position":{"line":line,"character":character}}})
            result=response(3)
            items=result.get("items",[]) if isinstance(result,dict) else result or []
            return {"items":items[:40],"isIncomplete":bool(isinstance(result,dict) and result.get("isIncomplete")) or len(items)>40,
                    "provider":"Lean LSP"}
        finally:
            # Lean's server can spawn file workers; kill the whole temporary
            # process group on POSIX, not just the JSON-RPC parent.
            try:
                if os.name=="posix": os.killpg(proc.pid,signal.SIGTERM)
                else: proc.terminate()
            except ProcessLookupError: pass
            try: proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                if os.name=="posix":
                    try: os.killpg(proc.pid,signal.SIGKILL)
                    except ProcessLookupError: pass
                else: proc.kill()
                proc.wait()
            proc.stdin.close()
            proc.stdout.close()


class NativeDraftWorker:
    """One trusted generated document, versioned by the actual Lean server.

    Generated commands remain stable until the edited section. Lean
    decides which command snapshots can be reused. Never accept diagnostics
    from an earlier document version.
    """
    def __init__(self, project=None):
        self.cwd = Path(project or ROOT).resolve()
        command = ["lake", "env", "lean", "--server"] if project else ["lean", "--server"]
        self.directory = tempfile.TemporaryDirectory(prefix="leanduet-native-draft-")
        self.file = Path(self.directory.name) / "Draft.lean"
        self.file.write_text("", encoding="utf-8")
        self.uri = self.file.as_uri()
        self.proc = subprocess.Popen(command, cwd=self.cwd, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                     start_new_session=(os.name == "posix"))
        self.inbox = queue.Queue(maxsize=256)
        self.version = 0
        self.serial = 0
        self.diagnostics = []
        self.last_section_stamps = {}
        self.reused_section_diagnostics = 0
        self.text = None
        self.closed = False
        def reader():
            try:
                while True:
                    self.inbox.put(read_message(self.proc.stdout))
            except Exception as exc:
                try: self.inbox.put(exc, timeout=0.1)
                except queue.Full: pass
        threading.Thread(target=reader, daemon=True).start()
        try:
            self.request("initialize", {"processId": os.getpid(), "rootUri": self.cwd.as_uri(),
                         "capabilities": {"general": {"positionEncodings": ["utf-16"]},
                         "textDocument": {"publishDiagnostics": {"versionSupport": True}}}})
            self.send({"method": "initialized", "params": {}})
        except Exception:
            self.close()
            raise

    def send(self, message):
        write_message(self.proc.stdin, message)

    def request(self, method, params, timeout=90):
        self.serial += 1
        identifier = self.serial
        self.send({"id": identifier, "method": method, "params": params})
        deadline = time.monotonic() + timeout
        while True:
            try: message = self.inbox.get(timeout=max(0, deadline-time.monotonic()))
            except queue.Empty: raise TimeoutError("Lean native draft worker timed out.")
            if isinstance(message, Exception):
                raise RuntimeError(str(message))
            if "method" in message and "id" in message:
                result = [None]*len(message.get("params",{}).get("items",[])) if message["method"] == "workspace/configuration" else None
                self.send({"id": message["id"], "result": result})
            elif message.get("method") == "textDocument/publishDiagnostics":
                data = message.get("params", {})
                if data.get("uri") == self.uri and data.get("version") == self.version:
                    if data.get("isIncremental"): self.diagnostics.extend(data.get("diagnostics", []))
                    else: self.diagnostics = data.get("diagnostics", [])
            elif message.get("id") == identifier:
                if message.get("error"):
                    raise RuntimeError(str(message["error"].get("message", "Lean LSP error")))
                return message.get("result")

    def evaluate(self, text, section_names=None):
        # Compare full lines, then submit a suffix edit in UTF-16 LSP
        # coordinates. Identical lines preserve preceding command boundaries.
        def lines(source):
            # LSP line boundaries are LF here, not Python's other Unicode
            # paragraph separators, which can occur inside JSON strings.
            parts = source.split("\n")
            return [p + "\n" for p in parts[:-1]] + ([parts[-1]] if parts[-1] else [])
        old_lines = lines(self.text) if self.text is not None else []
        new_lines = lines(text)
        common = 0
        while common < min(len(old_lines), len(new_lines)) and old_lines[common] == new_lines[common]:
            common += 1
        self.unchanged_section_prefix = sum(
            line.startswith("#duet_document_section ") for line in new_lines[:common])
        self.version += 1
        self.diagnostics = []
        if self.text is None:
            self.file.write_text(text, encoding="utf-8")
            self.send({"method":"textDocument/didOpen","params":{"textDocument":{
                "uri":self.uri,"languageId":"lean4","version":self.version,"text":text}}})
        else:
            # All generated documents end in a newline; the last LSP
            # position is therefore the beginning of the next line.
            if self.text.endswith("\n") and text.endswith("\n"):
                change = {"range": {"start": {"line": common, "character": 0},
                                    "end": {"line": len(old_lines), "character": 0}},
                          "text": "".join(new_lines[common:])}
            else:
                change = {"text": text}
            self.send({"method":"textDocument/didChange","params":{"textDocument":{
                "uri":self.uri,"version":self.version},"contentChanges":[change]}})
        self.text = text
        self.request("textDocument/waitForDiagnostics", {"uri":self.uri,"version":self.version})
        errors = [d.get("message","") for d in self.diagnostics if d.get("severity")==1]
        if errors:
            raise ValueError("Lean native draft check failed:\n"+"\n".join(errors)[:8000])
        marker = "LEANDUET_SECTION:" if section_names is not None else "LEANDUET_JSON:"
        rows = [d.get("message","").split(marker,1)[1].strip() for d in self.diagnostics
                if marker in d.get("message","")]
        if sum(len(row.encode("utf-8")) for row in rows) > 2 * 1024 * 1024:
            raise ValueError("Native draft diagnostics exceed inspection limit.")
        if section_names is None:
            if len(rows)!=1:
                raise RuntimeError("Lean server did not emit one versioned draft result.")
            self.last_section_stamps = {}
            self.reused_section_diagnostics = 0
            return json.loads(rows[0])
        # Diagnostic delivery order is not semantic order. Require exactly
        # one record for every section in the current document version.
        ordered, stamps = {}, {}
        for raw in rows:
            row = json.loads(raw)
            index, section = row.get("index"), row.get("section")
            if (type(index) is not int or not 0 <= index < len(section_names)
                    or index in ordered or not isinstance(section, dict)
                    or section.get("name") != section_names[index]):
                raise RuntimeError("Invalid or duplicated native section diagnostic.")
            stamp = row.get("executionStamp")
            if not isinstance(stamp, str) or not stamp.isdecimal():
                raise RuntimeError("Missing native section execution stamp.")
            ordered[index] = section
            stamps[index] = (section_names[index], stamp)
        if len(ordered) != len(section_names):
            raise RuntimeError("Missing versioned native section diagnostics.")
        self.reused_section_diagnostics = sum(
            self.last_section_stamps.get(i) == stamps[i]
            for i in range(self.unchanged_section_prefix))
        self.last_section_stamps = stamps
        sections = [ordered[i] for i in range(len(section_names))]
        return {"schema":1,"format":"leanduet.native-document","sections":sections,
                "complete":all(s.get("status")=="kernel-admitted" for s in sections)}

    def close(self):
        if self.closed: return
        self.closed = True
        try:
            if os.name=="posix": os.killpg(self.proc.pid,signal.SIGTERM)
            else: self.proc.terminate()
        except ProcessLookupError: pass
        try: self.proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            if os.name=="posix": os.killpg(self.proc.pid,signal.SIGKILL)
            else: self.proc.kill()
            self.proc.wait()
        self.proc.stdin.close()
        self.proc.stdout.close()
        self.directory.cleanup()


# Bound resources to a single serialized local worker. Restart when the
# environment changes, not on each mathematical edit.
_native_lock = threading.Lock()
_native_worker = None
_native_epoch = None

def native_draft(text, project, epoch, section_names=None):
    global _native_worker, _native_epoch
    with _native_lock:
        if _native_worker is None or _native_epoch != epoch:
            if _native_worker is not None: _native_worker.close()
            _native_worker = None
            _native_worker = NativeDraftWorker(project)
            _native_epoch = epoch
        try:
            result = _native_worker.evaluate(text, section_names)
            metadata = {"provider":"Lean LSP","documentVersion":_native_worker.version,
                        "processReused":_native_worker.version>1}
            if section_names is not None:
                # This is an observable text-prefix count, not a measurement
                # of completed snapshot reuse inside the Lean worker.
                metadata["unchangedSectionPrefix"] = _native_worker.unchanged_section_prefix
                metadata["reusedSectionDiagnostics"] = _native_worker.reused_section_diagnostics
            return result, metadata
        except Exception:
            _native_worker.close()
            _native_worker = None
            _native_epoch = None
            raise

def close_native_draft():
    global _native_worker, _native_epoch
    with _native_lock:
        if _native_worker is not None: _native_worker.close()
        _native_worker = None
        _native_epoch = None

import atexit
atexit.register(close_native_draft)
