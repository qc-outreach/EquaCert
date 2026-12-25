# Exact Clifford presentations

[Justin Makary, *Minimum Presentations of Real and Complex Clifford
Operators*](https://arxiv.org/abs/2612.04550), version 1. Run
`./check Agda/Typed/Makary.agda` for the
[public theorems](../Agda/Typed/Makary.agda) or `./check typed`
for the complete suite. All results concern arbitrary widths, including
the scalar case, and retain the exact global phase. Minimality is outside
the scope of these proofs.

## Ordered wires

Propositions 3.1 and 3.2 use exactly the two lists in Figure 1.
Wire zero is at the bottom. Words follow operator order, so the rightmost
gate acts first. The only other relations come from
[Circuit.Base](../Agda/Circuit/Base.agda), including disjoint interchange
and shifting a scalar. There is no structural SWAP in either signature.

| Family | Rule constructors | Derived relations | Final transfer |
| --- | --- | --- | --- |
| Real | [R1–R5, R10–R12, R∗, R16](../Agda/Typed/Makary/Real.agda) | [R6–R9, R13–R15](../Agda/Typed/Makary/RealDeductions.agda) | [RealTheorem](../Agda/Typed/Makary/RealTheorem.agda) |
| Complex | [C1–C5, C10, C11, C14](../Agda/Typed/Makary/Complex.agda) | [C6–C9, C12, C13, C15](../Agda/Typed/Makary/ComplexDeductions.agda) | [ComplexTheorem](../Agda/Typed/Makary/ComplexTheorem.agda) |

The two deduction files reconstruct the derivations in
[Supplement A](https://arxiv.org/src/2612.04550v1/anc/Supplement-A-Clifford-circuit-derivations.pdf).
They include the exchanges of disjoint gates and movements of scalars
that the diagrams leave implicit. Each `at i p` uses a previously proved
equation `p` starting at offset `i` in the current word. The
[replay checker](../Agda/Typed/Makary/Replay.agda) checks the selected
subword, applies the equation by congruence, and verifies the final
word. Long derivations are split at explicit intermediate words. The
only input required to check them is the Agda source.

For completeness, `back` derives each relation of the original
Makary–Ross–Selinger or Selinger presentation. This includes the cyclic
change of spelling in C4 and the different column orderings.
`Map.map` then translates the whole derivation obtained from the existing
matrix completeness theorem. Soundness goes in the opposite direction.
`forward` checks the two sides of each new axiom by the existing normaliser
at its displayed width, then pads the derivation to any larger width.
None of those soundness checks are premises of the reduced derivations.

## Symmetric wires

Proposition 6.1 allows structural wire permutations. The
[real](../Agda/Typed/Makary/Sym/Real.agda) and
[complex](../Agda/Typed/Makary/Sym/Complex.agda) signatures each
contain seven equations. These modules use the diagram order of
[EquaCert’s PROP syntax](../Agda/Examples/Independence/Prop.agda).
The first gate written is the first gate applied.

The argument goes through the ordered results above. It derives
the binary rules, including the symmetry of CZ and a three-CNOT
expansion of SWAP, in the respective seven-rule theories.
[RealTernary](../Agda/Typed/Makary/Sym/RealTernary.agda) recovers R16
using the real ternary relations. The
[real](../Agda/Typed/Makary/Sym/RealTheorem.agda) and
[complex](../Agda/Typed/Makary/Sym/ComplexTheorem.agda) proofs then
translate an ordered derivation back to a symmetric one. In each,
`back` proves that encoding a circuit with the SWAP expansion and
decoding it gives a derivably equal circuit at the same width.
`valid` checks the defining and structural equations in the ordered
matrix semantics. This route does not require Supplement B.
