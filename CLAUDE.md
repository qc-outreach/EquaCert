# Proving results in EquaCert

Start with the exact claim. Record the gates, allowed rules, wire count,
dimension assumptions and meaning of equality (including global phase).
Use the [proof index](docs/PROOFS.md) to find the closest theorem, then
follow its imports to the rules and semantics. Check both statements when
porting a proof. For example, `qudit` uses an algebraic model in Agda and
matrix semantics in Lean.

## Extend a typed language

For new operations with arbitrary arity, variable widths or subcircuits,
read [the guide](docs/NARY.md). Start with `./check new-typed MyCircuit`.
Use `Circuit.Semantics.Model.Interpret` to check axioms against an independent model.
For control, provide compatibility with equality. When testing independence
rebuild the controlled language from the reduced rules. Import each new
module in the `All` module of its folder under `Agda/Circuit`, run the
matching check, e.g. `./check pilots`, and update [the theorem
index](docs/ZOO.md) after committing a proof. Examples do not certify
a different published presentation.

## Find the right definitions

| Task | Agda | Lean |
| --- | --- | --- |
| Derive a word equation | [Presentation.Base](Agda/Presentation/Base.agda) | [Derivable](Lean/QCert/Presentation.lean) |
| Place gates on wires | [Circuit.Base](Agda/Circuit/Base.agda) | [Circuit.Basic](Lean/QCert/Circuit/Basic.lean) |
| Prove completeness | [Normal form uniqueness](Agda/Normalization/NormalForm/Uniqueness.agda) | [Selinger Clifford](Lean/QCert/SelingerClifford/Theorem.lean) |
| Prove independence | [Clifford separators](Agda/Examples/Independence/Clifford/Minimality.agda) | [Minimality](Lean/QCert/Minimality/Theorems.lean) |

Check composition order before translating. In the Agda starter, `u • v`
runs `u` first. Lean's circuit library normally reads `u * v` with `v` first.

For an existing family, add lemmas beside the proof that uses them.
Agda resolves `Examples.Groups` under `Agda/Examples/Groups/`. Lean resolves
`QCert` under `Lean/QCert/`. Keep [Agda's index](Agda/MainTheorems.agda) and
[Lean's index](Lean/QCert/Table1.lean) scoped to the paper's Table 1.

## Derive a new equation

From the repository root, run [`./check setup`](docs/SETUP.md) once for Agda, then
`./check new MyTheory`. Append this lemma to the generated `MyTheory.agda`
and run `./check MyTheory.agda` in safe mode.

```agda
cancel-suffix : ∀ w → w • ((S • S) • (S • S)) ≈ w
cancel-suffix w = trans (cong refl two-halves) right-unit
```

In the [starter](Templates/Starter.agda), `Rule` lists the axioms. The lemma
`sound` takes a derivation (`u ≈ v`) to semantic equality (`u ≃ v`).
`complete` goes the other way.

The existing `two-halves` uses `complete Eq.refl` because both phases compute
to `one`. For an unknown prefix `w`, Agda cannot evaluate four turns on
`⟦ w ⟧ one`. Here `cong` keeps `w` fixed and rewrites the suffix to `ε`.
Then `right-unit` removes it.
See [FirstRewrite](Agda/Examples/FirstRewrite.agda) for a direct proof from
an axiom. In Lean, use `Derivable.of`, `.mul`, `.symm` and `.trans`.

## Choose the proof strategy

- **Eliminate a rule.** State the goal over the reduced rule set. Every
  helper must be available there. Invoking completeness for the original
  rules can silently reuse the very rule you want to eliminate.
- **Prove independence.** At the stated width, give a model that respects
  the structural laws and every remaining rule but separates the two sides
  of the omitted rule. Keep the arity bounds explicit.
- **Prove completeness by normalization.** Follow the [tutorial](docs/BUILD_YOUR_OWN.md).
  Define the semantics independently, prove each rule sound in context,
  and derive a normal form for every word using the allowed rules. Show
  that equal meanings force the same normal form. Join the two reductions
  by reversing the second. For a group presentation, also prove generator
  inverses. `IsSubPresentationOf` covers the generated subgroup.
  `IsPresentationOf` additionally requires surjectivity onto the target.

## Verify the claim

- Use `./check list` or `./check --lean list` to locate the affected target.
  Check the edited module first, then its entry point, e.g. `./check clifford`
  or `./check --lean clifford`. A target only checks files it imports.
- For a new Lean module, follow [Lean setup](Lean/README.md), then run
  `lake build QCert.MyModule` from `Lean/` with the actual module name.
  Import it and run `#print axioms` on the new theorem. Expect only a subset
  of `propext`, `Classical.choice` and `Quot.sound`. A successful build
  can still depend on `sorryAx`. The [Table 1 audit](Lean/QCert/Audit.lean)
  checks listed declarations only. Audit Section 6 and new results directly.
- Keep Agda `--safe`. Leave no holes, postulates, `sorry` or new Lean axioms.
  Report the theorem name, assumptions, checks run and any unverified steps.
