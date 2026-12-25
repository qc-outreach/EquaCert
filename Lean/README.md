# EquaCert in Lean

The `QCert` library covers the sixteen rows of Table 1 in the
[EquaCert paper](https://arxiv.org/abs/2612.27300) and the four-bit
reversible circuits in Section 6. You can use it independently of Agda.

## Check one result

Install Git and [elan](https://github.com/leanprover/elan). Start in the
repository root. The first run downloads Lean 4.30.0 and the Mathlib cache.
Keep the pinned [toolchain](lean-toolchain) and [dependencies](lake-manifest.json).

```sh
cd Lean
lake exe cache get
lake build QCert.Circuit.Basic
```

Stay in this directory for the remaining commands. To see the statement
and axiom dependencies of the qubit Clifford presentation, run

```sh
lake build QCert.SelingerClifford.Theorem
lake env lean --stdin <<'LEAN'
import QCert.SelingerClifford.Theorem
#check QCert.SelingerClifford.presentation
#print axioms QCert.SelingerClifford.presentation
LEAN
```

The [circuit definitions](QCert/Circuit/Basic.lean) and the
[presentation framework](QCert/Presentation.lean) explain the objects
used in these proofs. The repository includes generated Lean proof terms.
You can check them without running their generators.

## Prove completeness for a fragment

Start with [ScalarPhase](QCert/Examples/ScalarPhase.lean). It gives a complete
example of a real-angle language in one file. [CompleteOn](QCert/CompleteOn.lean)
separates the family of words from the ambient rewrite theory.

For circuits with controls, the [Delorme walkthrough](../docs/DELORME.md)
explains how to reuse the local gate calculations, routing, induction and
sector proofs. The [native theorem](QCert/Delorme/EquaCert.lean) uses
`GateOps.eval` and `PropPresentation.Proves` directly.

## Choose a larger build

| Scope | Command |
| --- | --- |
| [Table 1](QCert/Table1.lean) | `lake build QCert.Table1` |
| [Table 1 axiom audit](QCert/Audit.lean) | `lake build QCert.Audit` |
| [Alternate Toffoli–Hadamard proof by Reidemeister–Schreier](QCert/ToffoliHadamardRS/Theorem.lean) | `lake build QCert.ToffoliHadamardRS.Theorem` |
| [Section 6](QCert/Alt16RevCir/MainTheorem.lean) | `lake build QCert.Alt16RevCir.MainTheorem` |
| [Delorme 3.33 over real angles and complex matrices](../docs/DELORME.md) | `lake build QCert.Delorme.Audit` |
| [Full library](QCert.lean) | `lake build` |

For a serialized build on macOS, Linux or WSL, use
`./check.sh QCert/Audit.lean`. The [wrapper](check.sh) needs `flock` or
Python 3. When `timeout` or `gtimeout` is available, the wrapper limits
the default build to two hours and named targets to four hours.

## Read the audit

Lean accepts `sorry`, so a successful build alone cannot rule out unfinished
proofs. After building `QCert.Audit`, run `lake env lean QCert/Audit.lean`
to print the dependencies again. Each audited declaration should use
only a subset of `propext`, `Classical.choice` and `Quot.sound`.
A report containing `sorryAx` indicates an unfinished proof somewhere
in that declaration's dependencies.

## Check Section 6 separately

The Table 1 audit does not cover Section 6. For four-wire circuits built
from X, CX, CCX and swaps, `completeR` says that circuits agreeing on every
input are provably equal using the [seven rules](QCert/Alt16RevCir/Theory.lean)
and the structural laws. Check this theorem directly with

```sh
lake build QCert.Alt16RevCir.MainTheorem
lake env lean --stdin <<'LEAN'
import QCert.Alt16RevCir.MainTheorem
#print axioms QCert.Alt16RevCir.MainTheorem.completeR
LEAN
```

In this module, `complete` uses the translated relations from Lafont's
presentation. The theorems `complete₁`, `complete₂` and `complete₃`
cover the seven-rule system at smaller widths.
