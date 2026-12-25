# Controlled one-qubit completeness

[Delorme, *Wielding Quantum Circuits*, Theorem 3.33](https://arxiv.org/pdf/2612.08764#page=89) concerns two words on one target with the same number of positive controls, including zero. The words can mix scalars, Z, X and Rₓ at arbitrary angles. Equality includes the global phase.

[**Theorem.theorem3-33**](../Agda/Typed/DelormeQC.agda) turns equality of the controlled matrices into a derivation using the ten schemas of [Figure 2](../Agda/Typed/Delorme/Original.agda) and structural wire laws. It takes **no auxiliary circuit equations or routing hypotheses**. The result is parametric in the scalar and angle facts below. The concrete real-angle and complex-matrix instance remains open.

## Using the result

- Use `theorem3-33` if you already have equality of the controlled matrices.
- Use `under-controls` if you have equality of the two one-qubit matrices. The library lifts that equality through the controls.
- See `phase-fusion` and `full-turn` in the same file. They prove controlled Z fusion for arbitrary angles and controlled Rₓ(2π) = controlled scalar π for every control count. With zero controls this phase is global. With one or more controls it becomes a relative phase between the active and inactive sectors.

In Agda, `P` denotes a scalar, `Z` denotes diag(1, exp(iα)), `X` denotes H Z H and `R` denotes Rₓ. Words run left to right. The compiler halves raw labels before reducing phases modulo 2π.

## How the proof fits together

1. [Normalise the target](../Agda/Typed/Delorme/Base.agda) to a scalar and three rotations. [Compress one more control](../Agda/Typed/Delorme/Compress.agda) and [compare the two sectors](../Agda/Typed/Delorme/Projection.agda). The [remaining diagonal equation](../Agda/Typed/Delorme/Detect.agda) forces both phases to be zero or both to be π modulo 2π.
2. [Start with zero and one control](../Agda/Typed/Delorme/First.agda). The one-control sign follows from (cz). This makes it possible to [use (z₂)](../Agda/Typed/Delorme/Link.agda) for the three-wire identity without invoking two-control completeness.
3. [Induct over control count](../Agda/Typed/Delorme/Full.agda). At each step the smaller proof gives the [diagonal expansion](../Agda/Typed/Delorme/Stage.agda) before the new sign is needed. The sign then closes the local equations used to lift word derivations. The CZ replacement finishes the basis change and the new certificate.
4. [Translate every derivation](../Agda/Typed/Delorme/Translate.agda) from the internal forward-CX alphabet to QC with primitive crossings. [CX reversal and the three-CX swap](../Agda/Typed/Delorme/OriginalSwap.agda) follow independently from Figure 2 and wire coherence. [OriginalLayout](../Agda/Typed/Delorme/OriginalLayout.agda) preserves Definition 3.9, including the order of the controls in (zₙ). [OriginalSemantics](../Agda/Typed/Delorme/OriginalSemantics.agda) interprets the primitive swap directly as a basis permutation.

The [local](../Agda/Typed/Delorme/Local.agda) and [routing](../Agda/Typed/Delorme/Thesis.agda) records remain reusable interfaces. [Full.With](../Agda/Typed/Delorme/Full.agda) supplies both records.

| Fields | Main derivations |
|---|---|
| `p-label`, `z-label`, `z-add` | [Angles](../Agda/Typed/Delorme/Angles.agda) |
| `distant`, `orient` | [Distance](../Agda/Typed/Delorme/Distance.agda) |
| `plain-pass`, `parity-pass`, `scalar` | [Overlap](../Agda/Typed/Delorme/Overlap.agda), [Guard](../Agda/Typed/Delorme/Guard.agda), [Scalar](../Agda/Typed/Delorme/Scalar.agda) |
| `axis`, `commuteZ`, `sign` | [Axis](../Agda/Typed/Delorme/Axis.agda), [Commute](../Agda/Typed/Delorme/Commute.agda), [Sign](../Agda/Typed/Delorme/Sign.agda), [Stage](../Agda/Typed/Delorme/Stage.agda) |
| `swap` (basis change), `echo` | [Reference](../Agda/Typed/Delorme/Reference.agda), [Restrict](../Agda/Typed/Delorme/Restrict.agda), [Echo](../Agda/Typed/Delorme/Echo.agda) |
| `symmetry` | [RSym](../Agda/Typed/Delorme/RSym.agda), [ZSym](../Agda/Typed/Delorme/ZSym.agda) |

## Parameters and verification

- [Qubit.Coefficients](../Agda/Typed/Qubit.agda) and [Coefficients.For.Data](../Agda/Typed/Delorme/Coefficients.agda) require the Hadamard and phase identities, a faithful phase character, angle and sign facts, classification of square roots of unity on the phase image and a sound Euler conversion.
- [Angles.With.Arithmetic](../Agda/Typed/Delorme/Angles.agda) requires witnesses for equality modulo full turns and identical raw Euler coordinates for (a, 2π, b) and (a+b, 2π, 2π). Halving must commute with negation modulo 2π and send 2π to π modulo 2π.

The proof covers the completeness implication in §3.2.4. General QC completeness (Theorem 3.35), soundness of the entire presentation and construction of the analytic inputs are separate questions. The Zoo index lists this narrower result under *Related examples*.

Run `./check typed` with Agda 2.8.0 and standard-library 2.4. The aggregate imports the theorem and both examples in safe mode. Run `python3 -m unittest discover -s tests` for additional numerical checks of the Euler formula, including both poles. Those checks do not establish the analytic inputs.
