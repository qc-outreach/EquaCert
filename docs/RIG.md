# Controlled bit permutations

[Theorem 9 of *One Rig to Control Them All*](https://arxiv.org/pdf/2510.05032#page=6)
by Heunen, Kaarsgaard and Lemonnier is formalised in
[Typed.Rig.theorem9](../Agda/Typed/Rig.agda). At each width n, including
zero, two circuits have equal actions on bit strings exactly when they
are derivably equal. Every permutation has an implementing circuit.
There are no ancillas or bounds on nesting.

Run `./check typed` or `./check Agda/Typed/Rig.agda`. The top-level
record gives both inverse laws modulo the indicated equalities and
preservation of identity, composition, tensor, swap, X and controls.
The object map has size 2ⁿ. Equality of permutations is pointwise.

## How to read the rules

[Base](../Agda/Typed/Rig/Base.agda) reads composition from left to right.
`C b f` controls the entire circuit f on bit b. `L` adds an idle wire
before a circuit. `X` and `S` act at the front of a register, with
implicit idle wires to their right. Tensor is compiled by placing the
two factors on disjoint blocks. Thus `pad (C true f) k` computes to
`C true (pad f k)` by Definition 6(c). Negative strength follows by
colour change. `tensor` proves that this compilation acts on the two
input blocks separately. `tensor-cong` proves congruence by reusing the
partial-map model, and `typed-pos` and `typed-neg` identify both controls
with [BooleanControl.choose](../Agda/Typed/BooleanControl.agda).

The other control axioms (a,b,d,e,f,g,h) are `composition`, `identity`,
`colour`, `split`, `apart`, `swap`, `coh`. In diagram order, `split` places the negative control first.
Rule (f) exchanges the two factors, giving exactly (e) in the paper.
The sole underlying gate
equation is `xx`. All remaining constructors are structural rules of
the symmetric monoidal syntax or congruence. In particular `braid`
is for structural wire swaps. The braid for controlled flips requires
a separate derivation. [Move](../Agda/Typed/Rig/Move.agda) derives
negative functoriality and mixed-polarity coherence.

## Proof

1. [Edges](../Agda/Typed/Rig/Edges.agda) derives involution, braid
   for intersecting cube edges, and commutation for disjoint edges.
2. [Path](../Agda/Typed/Rig/Path.agda) enumerates the cube recursively
   in binary-reflected Gray order. [Action](../Agda/Typed/Rig/Action.agda)
   proves that each step acts as its adjacent transposition.
3. [Span](../Agda/Typed/Rig/Span.agda) generates all circuits from
   these steps. Conjugating one bridge by bit masks yields every
   first-wire flip with a specified suffix. Complementarity removes
   controls and (g) recovers the swap.
4. [Theorem](../Agda/Typed/Rig/Theorem.agda) transfers the existing
   [symmetric group proof](../Agda/Examples/Groups/Symmetric/Presentation.agda)
   through this encoding. The top-level module converts the resulting
   synthesis algorithm from Gray indices to bit strings.

With zero-based edge indices, reflecting the endpoints i and i+1
places the edge at 2ⁿ⁺¹ − 2 − i in the doubled path. The last case
of [equation (3)](https://arxiv.org/pdf/2510.05032#page=4) prints
2ⁿ⁺¹ − 1 − i. The proof uses the endpoint definition throughout.
The regression `reflected` checks that edge 2 in the two-bit order
connects 11 and 10.
