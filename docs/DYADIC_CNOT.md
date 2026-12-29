# Dyadic CNOT–dihedral completeness

[Circuit.DyadicCNOT.Theorem](../Agda/Circuit/DyadicCNOT/Theorem.agda)
proves both cases of J. Makary, [*Minimum Presentations of Dyadic CNOT–Dihedral Operators*](https://arxiv.org/abs/2612.09396),
Theorem 8.4. The parameter `κ₀` sets the precision to `κ = κ₀ + 2`.
Use `false` for the common linear list and `true` for the affine list
including X and the scalar. Both cover every width, including zero.

- `sound` takes a derivation to equality of basis actions.
- `complete` takes equality of basis actions to a derivation.

A basis action returns the output bits and an exponent in `Fin (2 ^ κ)`
for the primitive root of unity. This records the global phase exactly.
The letters act in matrix order, with the rightmost acting first.
Wire indices count from the bottom. The local CNOT has control 1 and
target 0. The name `T` in the proof denotes the paper's rotation Rκ.

[Placement](../Agda/Circuit/DyadicCNOT/Placement.agda) transports derivations
in both directions between the existing word proofs and
[Circuit.Nary.Arity](../Agda/Circuit/Nary/Arity.agda). Its primitive rules are the
[specific equations](../Agda/Circuit/DyadicCNOT/Syntactics.agda) and the
structural symmetry equations. A mask selects the wires of an instance
of Fᵣ, with the remaining wires idle. As in Figure 1, every control targets
the last selected wire. The circuit then applies the phase and undoes
the CNOTs in reverse order. The proof of `fan-row` in
[Calculus](../Agda/Circuit/DyadicCNOT/Diagonal/Calculus.agda) connects this
literal circuit to the internal parity representation.

The right side of Fᵣ lists the proper nonempty submasks in chronological
order by weight, then lexicographically from the top wire. In operator
order that means decreasing weight and increasing numeric mask.
[Layers](../Agda/Circuit/DyadicCNOT/Layers.agda) proves that the recursive
enumeration used by the proof gives the same product. The soundness
proof uses commuting basis actions. The completeness proof derives
every exchange from the binary calculus. The positive spelling uses
ordinary CNOTs on the return path. [Units](../Agda/Circuit/DyadicCNOT/Units.agda)
derives CNOT involutivity before using group cancellation.

The proof adapts the linear decomposition and affine transport in
[Examples.Groups.CNOT+Dihedral](../Agda/Examples/Groups/CNOT+Dihedral/)
to the two signatures. [Cutoff](../Agda/Circuit/DyadicCNOT/Diagonal/Cutoff.agda)
extends the parity identities to larger supports.
[Kernel](../Agda/Circuit/DyadicCNOT/Diagonal/Kernel.agda) then compares
coefficient tables by induction on the number of mask bits. Evaluating
at the two values of a bit produces a doubled equality on one subtree.
Tracking this power of two avoids dividing by two modulo 2^κ.

The proof concerns soundness and completeness. It leaves the paper's
lower bounds and minimum counts outside its scope. The separate
[Circuit.Pilots.Dyadic](../Agda/Circuit/Pilots/Dyadic.agda) block rules with semantic
side conditions are unused.

Run `./check dyadic-cnot` from the repository root.
