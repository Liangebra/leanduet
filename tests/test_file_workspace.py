from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from zipfile import ZipFile
import io

from file_workspace import FileConflict, FileWorkspace, pack_files


class FileWorkspaceTests(TestCase):
    def test_create_read_and_save_keep_disk_revision_and_line_endings(self):
        with TemporaryDirectory() as directory:
            workspace = FileWorkspace(directory)
            path = "证明/Example.lean"
            created = workspace.save(path, "theorem a : True := by\r\n  trivial\r\n", None)
            opened = workspace.read(path)
            self.assertEqual(opened["revision"], created["revision"])
            self.assertEqual(workspace.list_files()["paths"], [path])
            with self.assertRaises(FileConflict):
                workspace.save(path, "collision", None)
            saved = workspace.save(path, opened["content"].replace("a :", "b :"), opened["revision"])
            self.assertNotEqual(saved["revision"], opened["revision"])
            with self.assertRaises(FileConflict):
                workspace.save(path, "stale write", opened["revision"])
            self.assertIn(b"b : True := by\r\n", (Path(directory) / path).read_bytes())

    def test_hidden_paths_and_symlinks_cannot_be_mounted_as_files(self):
        with TemporaryDirectory() as directory, TemporaryDirectory() as outside:
            root = Path(directory)
            external = Path(outside) / "Secret.lean"
            external.write_text("unrelated", encoding="utf-8")
            (root / "link").symlink_to(outside, target_is_directory=True)
            (root / "One.lean").symlink_to(external)
            workspace = FileWorkspace(root)
            self.assertEqual(workspace.list_files()["paths"], [])
            for path in ("../Secret.lean", "/Secret.lean", ".git/Hidden.md",
                         "link/Secret.lean", "One.lean", "sub//File.md", "image.png"):
                with self.subTest(path=path), self.assertRaises(ValueError):
                    workspace.save(path, "refuse", None)
            self.assertEqual(external.read_text(encoding="utf-8"), "unrelated")

    def test_archive_keeps_directory_paths_and_rejects_name_collisions(self):
        entries = [{"path": "first/Proof.md", "content": "甲"},
                   {"path": "second/Proof.md", "content": "乙"}]
        with ZipFile(io.BytesIO(pack_files(entries))) as archive:
            self.assertEqual(archive.namelist(), [entry["path"] for entry in entries])
            self.assertEqual(archive.read("first/Proof.md").decode(), "甲")
        with self.assertRaises(ValueError):
            pack_files(entries + [{"path": "FIRST/proof.md", "content": "duplicate"}])
