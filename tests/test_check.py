"""Protect the correspondence between proof indexes, commands and navigation."""

import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
COMMAND = runpy.run_path(str(ROOT / "check"))
AGDA, LEAN = COMMAND["AGDA"], COMMAND["LEAN"]


class ProofTargets(unittest.TestCase):
    def test_agda_imports(self):
        main = (ROOT / "Agda/MainTheorems.agda").read_text(encoding="utf-8")
        imports = re.findall(r"open import (Examples\.\S+\.MainTheorem)\b", main)
        files = ["Agda/" + module.replace(".", "/") + ".agda" for module in imports]
        self.assertCountEqual(files, AGDA["table1"][:-1])
        self.assertEqual(AGDA["table1"][-1], "Agda/MainTheorems.agda")
        self.assertNotIn(AGDA["reversible"][0], files)

    def test_lean_imports(self):
        main = (ROOT / "Lean/QCert/Table1.lean").read_text(encoding="utf-8")
        imports = re.findall(r"^import (QCert\.\S+)", main, re.MULTILINE)
        files = [module.replace(".", "/") + ".lean" for module in imports]
        targets = [*COMMAND["ROWS"], "minimality"]
        self.assertEqual(files, [LEAN[key] for key in targets])
        self.assertEqual(len(files), 16)

    def test_paths_and_links(self):
        for files in AGDA.values():
            for path in files:
                self.assertTrue((ROOT / path).is_file(), path)
        for path in LEAN.values():
            self.assertTrue((ROOT / "Lean" / path).is_file(), path)
        for md in [ROOT / "README.md", ROOT / "Lean/README.md", *(ROOT / "docs").glob("*.md")]:
            for link in re.findall(r"\]\(([^)]+)\)", md.read_text(encoding="utf-8")):
                if not link.startswith(("https://", "http://", "#")):
                    self.assertTrue((md.parent / link.split("#")[0]).exists(), link)

    def test_editor_targets(self):
        workspace = json.loads((ROOT / "EquaCert.code-workspace").read_text(encoding="utf-8"))
        for option in workspace["tasks"]["inputs"][0]["options"]:
            self.assertIn(option["value"], AGDA)

    def test_list_and_invalid_target(self):
        for flags, targets in [([], AGDA), (["--lean"], LEAN)]:
            cmd = [sys.executable, str(ROOT / "check"), *flags]
            listing = subprocess.check_output([*cmd, "list"], text=True)
            self.assertEqual([line.split()[0] for line in listing.splitlines()], list(targets))
            failure = subprocess.run([*cmd, "no-such-proof"], capture_output=True, text=True)
            self.assertEqual(failure.returncode, 2)
            self.assertIn("list", failure.stderr)


class EditableTheories(unittest.TestCase):
    def setUp(self):
        project = tempfile.TemporaryDirectory(prefix="EquaCert project ")
        self.addCleanup(project.cleanup)
        self.root = Path(project.name)
        shutil.copyfile(ROOT / "check", self.root / "check")
        shutil.copytree(ROOT / "Templates", self.root / "Templates")

    def create(self, name):
        return subprocess.run([sys.executable, "check", "new", name],
                              cwd=self.root, capture_output=True, text=True)

    def test_create_and_preserve_edits(self):
        original = (self.root / "Templates/Starter.agda").read_text(encoding="utf-8")
        result = self.create("MyTheory2")
        self.assertEqual(result.returncode, 0, result.stderr)
        path = self.root / "MyTheory2.agda"
        self.assertEqual(path.read_text(encoding="utf-8"), original.replace(
            "module Templates.Starter where", "module MyTheory2 where"))
        path.write_text("-- My edits", encoding="utf-8")
        self.assertNotEqual(self.create("MyTheory2").returncode, 0)
        self.assertEqual(path.read_text(encoding="utf-8"), "-- My edits")
        self.assertEqual((self.root / "Templates/Starter.agda").read_text(encoding="utf-8"),
                         original)

    def test_reject_invalid_names_and_module_collisions(self):
        (self.root / "Agda").mkdir()
        (self.root / "Agda/Notations.agda").touch()
        for name in ("", "bad", "Foo.agda", "Templates", "Notations", "A/B"):
            with self.subTest(name=name):
                self.assertNotEqual(self.create(name).returncode, 0)
        self.assertFalse(list(self.root.glob("*.agda")))


if __name__ == "__main__":
    unittest.main()
