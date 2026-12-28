# Extending a circuit language

Run `./check setup` once, then check either part in Agda safe mode.
`./check nary` covers [gates on any number of wires](../Agda/Circuit/Nary/All.agda)
and `./check typed` covers [circuits that change width](../Agda/Circuit/Typed/All.agda).
Existing Table 1 theorems and their gate signatures are unchanged.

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

## Change the width

Give [Circuit.Typed.Diagram](../Agda/Circuit/Typed/Diagram.agda) a signature indexed by
input and output width. Compose in time with `f ▷ g` and in parallel
with `f ⊗ g`. The middle widths of a sequential composition must match.
Declare equations as a family `R : Rule`, then open `Theory R`.
The base theory includes category laws, binary tensor functoriality and
congruence. Extra laws such as exchange or regrouping tensor factors
belong to the chosen presentation.

[Ancilla](../Agda/Circuit/Typed/Ancilla.agda) derives `copy ▷ merge ≈ id` from
CNOT cancellation and a zero test after initialisation. Boolean inputs
are copied in the computational basis. In the reverse order, unequal
bits fail the test. This is a partial map, distinct from discarding a wire.

[Words](../Agda/Circuit/Typed/Words.agda) translates placed gates and reuses
word proofs. Give `Transfer.derive` the images of the axioms to obtain
the translated derivation. It makes no claim that every proof translates back.
