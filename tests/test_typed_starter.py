"""Generate typed theories safely, then check an actual editable copy."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import uuid

ROOT = Path(__file__).resolve().parents[1]
STARTER = Path("Agda/Circuit/Pilots/Starter.agda")
STDLIB = Path(os.environ.get("AGDA_STDLIB", ROOT / "_build/stdlib-2.4")).expanduser()


def check(root, *args):
    return subprocess.run([sys.executable, "check", *args], cwd=root,
                          capture_output=True, text=True)


class EditableTypedTheory(unittest.TestCase):
    def setUp(self):
        project = tempfile.TemporaryDirectory(prefix="EquaCert typed ")
        self.addCleanup(project.cleanup)
        self.root = Path(project.name)
        (self.root / STARTER.parent).mkdir(parents=True)
        shutil.copyfile(ROOT / "check", self.root / "check")
        shutil.copyfile(ROOT / STARTER, self.root / STARTER)

    def test_create_and_preserve_edits(self):
        result = check(self.root, "new-typed", "MyCircuit2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("docs/TYPED_START.md", result.stdout)
        source = self.root / "MyCircuit2.agda"
        original = (ROOT / STARTER).read_text(encoding="utf-8")
        self.assertEqual(source.read_text(encoding="utf-8"), original.replace(
            "module Circuit.Pilots.Starter where", "module MyCircuit2 where"))
        source.write_text("-- My edits", encoding="utf-8")
        self.assertNotEqual(check(self.root, "new-typed", "MyCircuit2").returncode, 0)
        self.assertEqual(source.read_text(encoding="utf-8"), "-- My edits")
        self.assertEqual((self.root / STARTER).read_text(encoding="utf-8"), original)

    def test_reject_invalid_names_and_modes(self):
        (self.root / "Agda/Existing.agda").touch()
        for args in [(), ("bad",), ("A/B",), ("Circuit",), ("Existing",),
                     ("T.agda",), ("--lean", "Example")]:
            with self.subTest(args=args):
                self.assertNotEqual(check(self.root, "new-typed", *args).returncode, 0)
        self.assertFalse(list(self.root.glob("*.agda")))

    @unittest.skipUnless(shutil.which("agda") and (STDLIB / "src/Data/Nat.agda").is_file(),
                         "Install Agda and run ./check setup to check the generated proof")
    def test_generated_proof(self):
        name = "TypedTest" + uuid.uuid4().hex
        result = check(ROOT, "new-typed", name)
        self.assertEqual(result.returncode, 0, result.stderr)
        source = ROOT / (name + ".agda")
        self.addCleanup(source.unlink)
        result = check(ROOT, source.name)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
