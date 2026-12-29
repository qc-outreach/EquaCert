# Controlled one-qubit completeness

[Delorme, *Wielding Quantum Circuits*, Theorem 3.33](https://arxiv.org/pdf/2612.08764#page=89) concerns two words on one target with the same number of positive controls, including zero. The words can mix scalars, Z, X and Rₓ at arbitrary angles. Equality includes the global phase.

[**Delorme.theorem3_33_exact**](../Lean/QCert/Delorme/Sectors.lean#L161) is the closed Lean theorem. For every natural number `n` and every two target words `u` and `v`, it proves

```lean
denote (ordered n u) = denote (ordered n v) →
  Derivable (ordered n u) (ordered n v)
```

The premise compares the complex matrices of the **expanded primitive circuits**. The conclusion is a derivation on the same `Fin (n+1)` wires. No additional angle, Euler, coefficient, routing or circuit hypotheses remain. This is the completeness implication in §3.2.4. It makes no claim about general QC completeness (Theorem 3.35) or soundness of every axiom.

## EquaCert circuit interface

[**Delorme.Placement.theorem3_33_native**](../Lean/QCert/Delorme/EquaCert.lean#L48)
is the same implication for the routed circuits. After opening
`Delorme.Placement`, its statement reads

```lean
ops.eval (n+1) (circuit n u) = ops.eval (n+1) (circuit n v) →
  theory.Proves (n+1) (circuit n u) (circuit n v)
```

[Placement](../Lean/QCert/Delorme/Placement.lean) routes a gate on any two
distinct wires through adjacent swaps on the same register. The PROP uses
one instance per *source equation* at its original width, including the
wire laws, together with the standard PROP structure. The translation
takes proof steps forward. It does not assert minimality or an equivalence
of the two presentations. The named-wire theorem still derives its conclusion
from the original source rules alone.

The source matrix uses input indices first. EquaCert uses output indices first.
`eval_route_eq` proves that transposing the native matrix gives exactly the
source matrix for **every** primitive word. The proof uses no complex
conjugation or quotient by global phase. `complete_native` allows spectator
wires and arbitrary placements.

## Reusing the proof

| What a new language supplies | What EquaCert provides |
|---|---|
| An encoding and equations | [CompleteOn](../Lean/QCert/CompleteOn.lean) and equality in the presented monoid |
| Labels and gate identities | [Real phases](../Lean/QCert/Quantum/Phase.lean), [periods](../Lean/QCert/Quantum/Periods.lean), [rotations](../Lean/QCert/Quantum/Rotation.lean) and [scalar interchange](../Lean/QCert/Minimality/Comm.lean) |
| The empty case and a fresh-control step | [Induction for a family of invariants](../Lean/QCert/Control/Induction.lean) |
| The action of each compiled gate | [Sector composition and target recovery](../Lean/QCert/Control/Sector.lean) and [two-level embedding](../Lean/QCert/Control/Level.lean) |
| Local gates and their behaviour under swap | [Routing](../Lean/QCert/Circuit/Routing.lean) and [proof translation](../Lean/QCert/Circuit/Placed.lean) |
| Agreement on local gate actions | [Agreement for whole circuits](../Lean/QCert/Circuit/Agreement.lean) |

[ScalarPhase](../Lean/QCert/Examples/ScalarPhase.lean) is a small independent
example with two equations. Delorme's Euler convention, the controlled
expansion and the induction step specific to the ten schemas stay in the
Delorme modules.

## Checking the concrete theorem

From the repository root, use the [pinned Lean toolchain](../Lean/lean-toolchain).

```sh
cd Lean
lake exe cache get
lake build QCert.Delorme.EquaCert QCert.Examples.ScalarPhase QCert.Minimality.Derive QCert.Minimality.QutritClifford.Refine
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false QCert/Delorme/Audit.lean
```

The [audit](../Lean/QCert/Delorme/Audit.lean) prints the theorem type and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also checks phase fusion and the scalar left by a full Rₓ turn for arbitrary control count. Run the final command directly after editing the shared interface. It checks for a stale import against the current Agda file. If it reports a mismatch, rebuild from a clean Lean build directory.

- [Euler](../Lean/QCert/Delorme/Euler.lean) proves Definition 3.6 over ℝ, including the two singular cases, exact scalar phase and reduction of the four output angles. [Instance](../Lean/QCert/Delorme/Instance.lean) constructs the real-angle, complex-scalar model.
- [Wires](../Lean/QCert/Delorme/Wires.lean) expands Definition 3.9 in the original order. [Derive](../Lean/QCert/Delorme/Derive.lean) generates a congruence from the ten Figure 2 schemas and structural wire laws. Named wires encode placement. The proof uses no rule granting congruence under control.
- [Single](../Lean/QCert/Delorme/Single.lean) handles zero controls. [Pair](../Lean/QCert/Delorme/Pair.lean) compresses two sectors. [Sign](../Lean/QCert/Delorme/Sign.lean) obtains the three-wire identity from the one-control result and (z₂). [Induction](../Lean/QCert/Delorme/Induction.lean) closes the proof for all control counts.
- [Action](../Lean/QCert/Delorme/Action.lean) evaluates lists of primitive gates. [eval_compile](../Lean/QCert/Delorme/Sectors.lean#L113) proves their action in every sector. Reading the all-ones block recovers the target matrix exactly. [theorem3_33_fin](../Lean/QCert/Delorme/Completeness.lean#L131) also accepts equality of the ideal controlled matrices.

## Using the parametric Agda proof

[With.theorem3-33](../Agda/Circuit/Delorme/Theorem.agda#L30) takes a single [analytic model](../Agda/Circuit/Delorme/AnalyticModel.agda). Its [adapter](../Agda/Circuit/Delorme/Analytic.agda) transfers the two-by-two matrix identities entrywise to the EquaCert semantics. The Agda proof uses primitive crossings and an explicit tensor syntax.

Lean reads the same [field declarations](../Lean/QCert/Delorme/AnalyticModel.lean) to construct `realComplex`. Each proof assistant checks its own proof. The closed Lean theorem includes its own circuit derivation, so it requires no translation of an Agda proof or assumption that the two kernels agree. The Agda theorem remains parametric.

- Use `theorem3-33` if you already have equality of the controlled matrices.
- Use `under-controls` if you have equality of the two one-qubit matrices. The library lifts that equality through the controls.
- See `phase-fusion` and `full-turn` in the same file. They prove controlled Z fusion for arbitrary angles and controlled Rₓ(2π) = controlled scalar π for every control count. With zero controls this phase is global. With one or more controls it becomes a relative phase between the active and inactive sectors.

In Agda, `P` denotes a scalar, `Z` denotes diag(1, exp(iα)), `X` denotes H Z H and `R` denotes Rₓ. Words run left to right. The compiler halves raw labels before reducing phases modulo 2π.

## How the Agda proof fits together

1. [Normalise the target](../Agda/Circuit/Delorme/Base.agda) to a scalar and three rotations. [Compress one more control](../Agda/Circuit/Delorme/Compress.agda) and [compare the two sectors](../Agda/Circuit/Delorme/Projection.agda). The [remaining diagonal equation](../Agda/Circuit/Delorme/Detect.agda) forces both phases to be zero or both to be π modulo 2π.
2. [Start with zero and one control](../Agda/Circuit/Delorme/First.agda). The one-control sign follows from (cz). This makes it possible to [use (z₂)](../Agda/Circuit/Delorme/Link.agda) for the three-wire identity without invoking two-control completeness.
3. [Induct over control count](../Agda/Circuit/Delorme/Full.agda). At each step the smaller proof gives the [diagonal expansion](../Agda/Circuit/Delorme/Stage.agda) before the new sign is needed. The sign then closes the local equations used to lift word derivations. The CZ replacement finishes the basis change and the new certificate.
4. [Translate every derivation](../Agda/Circuit/Delorme/Translate.agda) from the internal forward-CX alphabet to QC with primitive crossings. [CX reversal and the three-CX swap](../Agda/Circuit/Delorme/OriginalSwap.agda) follow independently from Figure 2 and wire coherence. [OriginalLayout](../Agda/Circuit/Delorme/OriginalLayout.agda) preserves Definition 3.9, including the order of the controls in (zₙ). [OriginalSemantics](../Agda/Circuit/Delorme/OriginalSemantics.agda) interprets the primitive swap directly as a basis permutation.

The [local](../Agda/Circuit/Delorme/Local.agda) and [routing](../Agda/Circuit/Delorme/Thesis.agda) records remain reusable interfaces. [Full.With](../Agda/Circuit/Delorme/Full.agda) supplies both records.

| Fields | Main derivations |
|---|---|
| `p-label`, `z-label`, `z-add` | [Angles](../Agda/Circuit/Delorme/Angles.agda) |
| `distant`, `orient` | [Distance](../Agda/Circuit/Delorme/Distance.agda) |
| `plain-pass`, `parity-pass`, `scalar` | [Overlap](../Agda/Circuit/Delorme/Overlap.agda), [Guard](../Agda/Circuit/Delorme/Guard.agda), [Scalar](../Agda/Circuit/Delorme/Scalar.agda) |
| `axis`, `commuteZ`, `sign` | [Axis](../Agda/Circuit/Delorme/Axis.agda), [Commute](../Agda/Circuit/Delorme/Commute.agda), [Sign](../Agda/Circuit/Delorme/Sign.agda), [Stage](../Agda/Circuit/Delorme/Stage.agda) |
| `swap` (basis change), `echo` | [Reference](../Agda/Circuit/Delorme/Reference.agda), [Restrict](../Agda/Circuit/Delorme/Restrict.agda), [Echo](../Agda/Circuit/Delorme/Echo.agda) |
| `symmetry` | [RSym](../Agda/Circuit/Delorme/RSym.agda), [ZSym](../Agda/Circuit/Delorme/ZSym.agda) |

## Checking the Agda proof

Run `./check delorme` from the repository root with Agda 2.8.0 and standard-library 2.4. The [index](../Agda/Circuit/Delorme/All.agda) imports the theorem and examples in safe mode. Run `python3 -m unittest discover -s tests` for the additional numerical checks.

The [Zoo proof index](ZOO.md) links the two statements under `controlledonewire`, scoped to Theorem 3.33.
