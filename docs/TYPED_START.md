# Build a typed circuit theory

Copy a classical bit onto two wires, then merge the copies back into one.
What happens if you reverse those steps and start with two different bits?

For a fresh checkout of the extension branch, run

```sh
git clone --branch extend/08-checked-zoo-index-and-starter https://github.com/qc-outreach/EquaCert.git
cd EquaCert
```

With Agda 2.8.0 installed, run these commands from the repository root.
Skip setup if the libraries are already installed.

```sh
./check setup
./check new-typed MyCircuit
./check MyCircuit.agda
```

Open `MyCircuit.agda`. The command creates an editable copy of the
[starter](../Agda/Circuit/Pilots/Starter.agda) and preserves existing files.

1. **Choose gates and equations.** `Gate 1 2` consumes one bit and produces two.
   In `f ▷ g`, run `f` first. The output width of `f` must match the input width of `g`.
2. **Give gates a meaning.** `image` interprets each gate as a
   [partial map](../Agda/Circuit/Semantics/Partial.agda). Merging unequal bits returns `nothing`.
3. **Check the axioms.** Supply a case of `valid` for every rule. The
   [model](../Agda/Circuit/Semantics/Model.agda) lifts these checks to all derivations.
4. **Prove a new result.** `simplify` uses parallel composition `⊗` to apply
   the rule twice. `pair-ok` gives the corresponding semantic equality.
5. **Reuse a proof.** `expand` replaces each gate by an
   [ancilla circuit](../Agda/Circuit/Typed/Ancilla.agda). Once `preserve` proves
   the translated axiom, `expanded-ok` transfers the two-bit result.
6. **Check the translation itself.** Prove `matches` for each gate.
   The [compiler lemma](../Agda/Circuit/Semantics/Compilation.agda) gives `agree` for all circuits.

## Try it

Append this example and run `./check MyCircuit.agda` again.

```agda
unequal : I.eval (box merge ▷ box copy) (false ∷ true ∷ []) E.≡ nothing
unequal = E.refl
```

An identity would return `just (false ∷ true ∷ [])`. Try that right-hand
side to see Agda reject the claim. Restore `nothing` before continuing.

The starter proves soundness. Completeness requires a separate argument.
See [proof techniques](../Agda/Circuit/Strategies/Proofs.agda) for normalisation and
translation. For circuits expressed as words, use the
[word tutorial](BUILD_YOUR_OWN.md).
