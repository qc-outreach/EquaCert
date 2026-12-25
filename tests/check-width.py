"""A mismatched middle width must be rejected for the expected reason."""
from pathlib import Path
import subprocess
import uuid

root = Path(__file__).resolve().parents[1]
# A tempfile suffix such as "_0" can turn part of an Agda module name
# into a numeric literal. Use only letters and digits after the prefix.
path = root / ("Widths" + uuid.uuid4().hex + ".agda")
source = path.open("x", encoding="utf-8")
try:
    source.write("""{-# OPTIONS --safe --cubical-compatible #-}
module %s where
open import Typed.Ancilla
open D
bad : Circuit 1 2
bad = copy ▷ copy
""" % path.stem)
    source.flush()
    proc = subprocess.run(["./check", str(path)], cwd=root, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode == 0 or "1 != 2" not in proc.stdout or "copy" not in proc.stdout:
        raise SystemExit("Expected a middle width mismatch. Agda reported\n" + proc.stdout)
finally:
    source.close()
    path.unlink()
print("Agda rejected the mismatched widths.")
