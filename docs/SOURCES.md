# Sources and acknowledgements

[Home](../README.md) · [Proof index](PROOFS.md)

## Citing EquaCert

Xiaoning Bian, Sarah Meng Li, John van de Wetering and Yuan Feng.
[*EquaCert: Verifying Completeness Results for Quantum Circuits in Agda*](https://arxiv.org/abs/2612.27300), 2026.

For the paper's original artifact, cite the
[versioned proof archive](https://doi.org/10.5281/zenodo.24562505).
For a result reproduced from this repository, also record the commit
reported by `git rev-parse HEAD` and the target you checked.

## What is included

This distribution brings together the proof modules for Table 1 and
Section 6, alternative proof routes and small examples. It follows the
[EquaCert development in acir](https://github.com/onestruggler/acir/commit/955eaa2a933e5614e4a65a51f964f1f7d4d4dee6).
Agda modules live under `Agda/` and the Lean namespace is `QCert`.
The [S and Z tutorial](BUILD_YOUR_OWN.md) provides a separate, editable
example. Some large developments use generated proof certificates.
The proof assistants check the certificates directly, so running the
original search and generation programs is unnecessary.

## Earlier formalizations

- Xiaoning Bian and Peter Selinger supplied the Agda formalizations of
  [two-qubit Clifford+T](https://arxiv.org/abs/2204.02217) and
  [three-qubit Clifford+CS](https://arxiv.org/abs/2306.08530).
  The corresponding proof modules and [tactics](../Agda/Presentation/Tactics)
  adapt the original derivations to EquaCert's words and presentations.
  The source headers credit the original authors under
  [CC BY 2.0](https://creativecommons.org/licenses/by/2.0/).
- The Toffoli–Hadamard certificates in the
  [Tietze development](../Agda/Examples/Groups/CCX+H-3qubit-Tietze)
  replay [derivation traces from the Tietze project](https://github.com/meamy/tietze/tree/964b20f57657f10b5aa962f3ec703b99e41dd63b/examples/derivations).
  The [original MIT notice](notices/LICENSE-tietze) accompanies these sources.
- [EucDomain](https://github.com/onestruggler/EucDomain) supplies arithmetic
  and matrix definitions. The [Lean project](../Lean/lakefile.lean) pins its
  [Mathlib](https://github.com/leanprover-community/mathlib4) dependency.

The individual source notices are preserved. The licenses listed above
apply to their respective components.
