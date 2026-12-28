"""A mismatched middle width must be rejected for the expected reason."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
with tempfile.NamedTemporaryFile(mode="w", prefix="Widths", suffix=".agda",
                                 dir=root, encoding="utf-8") as source:
    source.write("""{-# OPTIONS --safe --cubical-compatible #-}
module %s where
open import Circuit.Typed.Ancilla
open D
bad : Circuit 1 2
bad = copy ▷ copy
""" % Path(source.name).stem)
    source.flush()
    proc = subprocess.run(["./check", source.name], cwd=root, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode == 0 or "1 != 2" not in proc.stdout or "copy" not in proc.stdout:
        raise SystemExit("Expected a middle width mismatch. Agda reported\n" + proc.stdout)
print("Agda rejected the mismatched widths.")
