# Schur’s double cover of the symmetric group

[Presentation.agda](Presentation.agda) proves that the relations in
[Wan and Wang, §2.1](https://arxiv.org/pdf/1110.0263#page=5) present
`Spin n` for every natural number `n`. The chosen lifts square to the
identity. Typecheck the whole development from the repository root with

```sh
./check Agda/Examples/Groups/Double-Cover-Symmetric/Presentation.agda
```

## Circuit notation

[Syntactics.agda](Syntactics.agda) follows [Symmetric](../Symmetric/Syntactics.agda).
The paper’s first three generators are `t`, `t ↑` and `t ↑ ↑`.
The scalar `z` occupies no wires. The rule `z↑=z` identifies all its
shifted copies.

| Relation | Agda rule |
| --- | --- |
| \(t_i^2=1\) | `srel order` |
| \(t_i t_{i+1} t_i=t_{i+1} t_i t_{i+1}\) | `srel yang-baxter` |
| \(t_j t_i=z t_i t_j\) for \(j\ge i+2\) | `comm₂ g` |
| \(z^2=1\) | `srel z²` |
| \(z t_i=t_i z\) | `srel central` |

`cong↑` shifts a rule by one wire. In `comm₂ g`, the generator `g`
belongs to the ordinary symmetric group on the remaining wires.
For example, `comm₂ S.σ-gen` gives \(t_3t_1=zt_1t_3\) with
`Examples.Groups.Symmetric.Syntactics` imported as `S`.

## Main results

- [Projection](Projection.agda) defines the surjective homomorphism
  `π` by erasing `z` and sending each lifted transposition to the
  corresponding adjacent swap.
- [Lifting](Lifting.agda) lifts a Coxeter derivation up to one factor
  of `z`. [Clifford](Clifford.agda) distinguishes the two possibilities
  by representing `z` as negation on [integer vectors](Vectors.agda).
- [Extension](Extension.agda) packages the short exact sequence
  \(1\to C_2\to\widetilde S_n\to S_n\to1\) as `extension n`.
  The theorem `two-lifts` gives the two distinct lifts of each
  permutation. [NonSplit](NonSplit.agda) rules out a homomorphic
  section for \(n\ge4\).
- [Semantics](Semantics.agda) gives `Spin n` coordinates in
  `Bool × Perm n`. The cocycle `c x y` records the extra sign in
  multiplying the chosen lifts. [Presentation](Presentation.agda)
  proves `sound`, `complete` and `presentation` for these coordinates.
