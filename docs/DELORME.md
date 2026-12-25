# Controlled one-qubit completeness

[Noé Delorme, *Wielding Quantum Circuits*, §3.2.4, Theorem 3.33](https://arxiv.org/pdf/2612.08764#page=89) concerns two gate sequences on one target with the same **n** positive controls. It includes n = 0. Equality means equality of the entire matrix, including the phase.

**Status.** Agda proves the induction and a sound and complete auxiliary presentation. The transfer to the thesis's ten axiom schemas is conditional. The hypotheses below remain visible in the types. The Zoo entry stays in *Related examples*.

## What to check

| Entry point | Claim |
|---|---|
| [Theorem.Rotations.complete-rotations](../Agda/Typed/Delorme.agda) | Equal matrices give derivations for all n in the explicit [auxiliary theory](../Agda/Typed/Delorme/Reference.agda). Its converse is `sound-rotations`. |
| [With.RelativeQC.theorem3-33](../Agda/Typed/Delorme/Local.agda) | Transfer to the ordered expansion and the encoded QC presentation, given the earlier lemmas below. |
| [Compiler.With.correct](../Agda/Typed/Delorme/Compiler.agda) | Independent multiplication of the expanded gates produces the iterated control matrix. |
| [RoutingMatrix.With.ordered](../Agda/Typed/Delorme/RoutingMatrix.agda) | The ordered circuit realises the intended controlled matrix. This proof uses neither QC soundness nor any auxiliary derivability assumption. |
| [Examples](../Agda/Typed/Delorme/Examples.agda) | Controlled Z(2π) cancels. Controlled Rₓ(2π) retains the phase π under the stated half-angle and nontriviality conditions. |

Run `./check typed` with Agda 2.8.0 and standard-library 2.4. The aggregate imports the proofs and examples. Run `python3 -m unittest discover -s tests` for the additional numerical checks. These compare Definition 3.6 with complex matrix multiplication, including both Euler poles and the exact scalar. Numerical checks do not prove the real-angle formula.

## Proof

1. [Normalise the target](../Agda/Typed/Delorme/Base.agda) to a scalar followed by Z, X and Z. It suffices to recognise the identity among such forms and use inverses. This avoids choosing unique Euler angles at a pole.
2. [Compress one more control](../Agda/Typed/Delorme/Compress.agda) to a guard phase, a lower-width word, one CX-conjugated Z, and a final lower-width word. Both Euler conversions occur at the smaller width.
3. [Read the two sectors](../Agda/Typed/Delorme/Projection.agda). In the identity case, cancellation leaves one diagonal equation. Its [matrix entries](../Agda/Typed/Delorme/Detect.agda) force the two phases to be both zero or both π, modulo 2π. This is the diagonal instance of Lemma 1.14.
4. [Lift the derivation](../Agda/Typed/Delorme/Derivation.agda) using tensor and sequential congruence from EquaCert. No axiom places an arbitrary equation under control. [Reference](../Agda/Typed/Delorme/Reference.agda) proves the change to the rotation expansion. [Placement](../Agda/Typed/Delorme/Placement.agda) handles the wire order on page 65 under explicit routing hypotheses. For matrix equality, [Permute](../Agda/Typed/Delorme/Permute.agda) checks the three-CX swap and the symmetry of the controls directly.

In the Agda source `P` is a scalar on the target, `Z` is diag(1, exp(iα)), `X` is H Z H, and `R` is Rₓ. Words run left to right. Angles are raw labels with a separate relation for equality modulo a period. Halving is applied to the raw label.

## What remains for the published theorem

- **Coefficients.** [Coefficients.For.Data](../Agda/Typed/Delorme/Coefficients.agda) and `half-neg` require an actual phase character, scalar facts, halving laws and a sound choice of Euler map. The intended instance uses real labels and complex matrices. The project does not yet construct this analytic instance.
- **Earlier derivations.** [Local.With.admit](../Agda/Typed/Delorme/Local.agda) reduces the auxiliary rules to the 12 fields of `Requirements`. These include changing scalar and Z labels by a period, Z fusion, and local commutation, sign and conjugation identities. Their matrix soundness is already checked. The remaining task is to derive them syntactically in QC.
- **Wire conventions.** The two [placement lemmas](../Agda/Typed/Delorme/Thesis.agda) require QC derivations of the orientation of a distant CZ and symmetry of the controls of a single Rₓ. Swap cancellation and moving the Hadamard are proved. The code expands an upward CX by Hadamard conjugation and a swap by three directed CX gates. A formal comparison of this encoding with the original free symmetric PROP is still open.

The ordered transfer proves that equal matrices imply derivability under the listed hypotheses. It neither assumes completeness nor establishes general soundness of QC. The proof of the earlier derivations must be independent of this theorem.
