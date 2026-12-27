# Extending a circuit language

Run `./check setup` and `./check nary`. The latter imports [the entire
extension](../Agda/Circuit/Nary/All.agda) in Agda safe mode. Existing Table 1
theorems and their gate signatures are unchanged.

## Place a gate on any number of wires

Give [Circuit.Nary.Arity](../Agda/Circuit/Nary/Arity.agda) a family `Gate : ℕ → Set`.
For a gate acting on k wires, `place b g a` leaves b wires idle below
and a above. The result is a word, so the existing monoid
proofs apply. Use `includeWord` to translate the syntax of a legacy circuit.
Specify the local rules at their valid widths. Shifting a rule, moving a
scalar and commuting disjoint gates are built in.

[MultiX](../Agda/Circuit/Nary/MultiX.agda) reuses the one-bit proof by setting
all controls to true. For any number of controls, repeating **one fixed**
multi-controlled X has a sound and complete cancellation rule. The proof
`place-complete` transports this derivation to any idle margins.
`commute` uses four- and five-wire gates in the same nine-wire circuit.
Changing the target or controls mid-word is outside the completeness claim.
