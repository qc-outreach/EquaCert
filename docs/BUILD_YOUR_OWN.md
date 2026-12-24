# Build your own equational theory

Can you derive **every** valid equation between one-qubit circuits made of
$S = \operatorname{diag}(1,i)$ and $Z = \operatorname{diag}(1,-1)$
using only $S^4 = I$ and $Z = S^2$?

Start with a checked proof for S alone. Add Z as a primitive gate, prove
the new rule sound and extend the completeness proof. At the end you
will derive $Z^2 = I$ and $ZS = SZ$ without adding either as a rule.

[Starter](../Templates/Starter.agda) · [Worked solution](../Templates/Solution.agda) · [Installation](../README.md)

## Make an editable copy

From the repository root, run the following after installing the prerequisites.
You can skip setup if you have already run it.

```sh
./check setup
./check new MyTheory
./check MyTheory.agda
```

Open `MyTheory.agda`. Keep `module MyTheory where` and edit the five
numbered sections below it. The original files stay available for comparison
with `./check template` and `./check solution`.

| Expression | Meaning |
| --- | --- |
| `ε` | Empty circuit, with matrix $I$ |
| `u • v` | Run u first, then v |
| `Rule u v` | One of the equations you chose as axioms |
| `u ≈ v` | There is a derivation using the axioms and the laws of composition |
| `u ≃ v` | The two circuits have exactly the same matrix in this model |

EquaCert supplies [words](../Agda/Word/Base.agda) and the [rules for building
derivations](../Agda/Presentation/Base.agda). You supply the gate semantics
and the proof. Agda checks each step.

## 1. Add Z and its rule

Replace the block from `data Gate` through the `cycle` line with this code.
Leave `open import Presentation.Base Rule` underneath it.

```agda
data Gate : Set where
  s-gate : Gate
  z-gate : Gate

S : Word Gate
S = [ s-gate ]ʷ

Z : Word Gate
Z = [ z-gate ]ʷ

data Rule : WRel Gate where
  cycle : Rule (((S • S) • S) • S) ε
  expand-Z : Rule Z (S • S)
```

If you check the file now, expect a missing case for `z-gate`. Agda has
found a circuit that your interpreter cannot yet evaluate.

## 2. Give Z a meaning

Both gates fix $|0\rangle$ and multiply $|1\rangle$ by a phase. Every
circuit therefore has matrix $\operatorname{diag}(1,p)$, where
$p \in \{1,i,-1,-i\}$. The Agda model records just this lower diagonal
entry. These four symbols suffice for **exact** matrix equality here.

The starter's `turn` multiplies by $i$. Insert this independent definition
of multiplication by $-1$ just above the type signature of `⟦_⟧`.

```agda
half : Phase → Phase
half one       = minus-one
half i         = minus-i
half minus-one = one
half minus-i   = i
```

Add the following clause directly below the `s-gate` clause of `⟦_⟧`.

```agda
⟦ [ z-gate ]ʷ ⟧ p = half p
```

## 3. Prove soundness

A rewrite may occur after a prefix of other gates. The incoming phase
could be any of the four values, so check the new rule for all four.
Insert this lemma immediately above the type signature of `sound-at`.

```agda
half-is-two-turns : ∀ p → half p Eq.≡ turn (turn p)
half-is-two-turns one       = Eq.refl
half-is-two-turns i         = Eq.refl
half-is-two-turns minus-one = Eq.refl
half-is-two-turns minus-i   = Eq.refl
```

Each `Eq.refl` succeeds because both expressions compute to the same phase.
Add one clause directly after the four `sound-at (axiom cycle)` cases.

```agda
sound-at (axiom expand-Z) p      = half-is-two-turns p
```

The existing cases for composition, symmetry and transitivity now give
`sound` for the larger rule set. Checking the file still leaves one
missing case, this time in `reduce`.

## 4. Extend normalization

The new gate adds a spelling for a phase we already know. Keep all four
normal forms.

| Phase | `one` | `i` | `minus-one` | `minus-i` |
| --- | --- | --- | --- | --- |
| `canon` | `ε` | `S` | `S • S` | `(S • S) • S` |

Suppose the prefix is already `canon p`. Expand the trailing Z into two
S gates, regroup so the first S touches the prefix, and apply `step-S`
twice. For example, with prefix `S • S` this gives four S gates and
`cycle` cancels them.

Insert this proof just after the last `step-S` clause.

```agda
step-Z : ∀ p → canon p • Z ≈ canon (half p)
step-Z p rewrite half-is-two-turns p =
  trans (cong refl (axiom expand-Z))
        (trans (sym assoc)
               (trans (cong (step-S p) refl) (step-S (turn p))))
```

Here `rewrite` replaces `half p` in the goal by `turn (turn p)`.
The first `cong` keeps the prefix fixed while expanding Z. The second
keeps the final S fixed while reducing the prefix with the first S.

Add this clause directly below `reduce p [ s-gate ]ʷ = step-S p`.

```agda
reduce p [ z-gate ]ʷ = step-Z p
```

Run `./check MyTheory.agda` again. It should now succeed. You can leave
`complete` unchanged because equal phases select the same normal form.
Reduce both words to it, then reverse the second derivation.

## 5. Use completeness

Append these two claims to the end of the file.

```agda
cancel-Z : Z • Z ≈ ε
cancel-Z = complete Eq.refl

commute : Z • S ≈ S • Z
commute = complete Eq.refl
```

Run `./check MyTheory.agda`. In each example `Eq.refl` checks the phase
equality, then `complete` converts it into a derivation. The theorem
covers all finite words, including circuits much longer than these examples.

**Try a false claim.** Change only the type of `cancel-Z` to
`cancel-Z : Z • S ≈ ε` and check again. Agda reports
`minus-i != one of type Phase`. Restore `Z • Z` to finish.

## Adapt the template to another gate set

For a first exercise, add $S^\dagger$ as a gate, specify its action
as multiplication by $-i$ and use $S^\dagger = S^3$ as its rule.
Can you derive $S S^\dagger = I$?

For a gate such as H, the four phases no longer describe the circuit.
Choose a semantic model that distinguishes the operators you care about,
then find representatives and prove reduction to them. For several wires,
start with [wire-indexed circuits](../Agda/Circuit/Base.agda). For a larger
example, compare the [qubit Clifford statement](../Agda/Examples/Groups/Qubit-Clifford/MainTheorem.agda)
with the [general normalization argument](../Agda/Normalization/NormalForm/Uniqueness.agda).
