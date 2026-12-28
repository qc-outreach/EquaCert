# Extending a circuit language

Run `./check setup` once, then check any part in Agda safe mode.
`./check nary` covers [gates on any number of wires](../Agda/Circuit/Nary/All.agda),
`./check typed` covers [circuits that change width](../Agda/Circuit/Typed/All.agda),
`./check parameterised` covers
[gates and rules with parameters](../Agda/Circuit/Parameterised/All.agda),
`./check semantics` covers
[models and soundness](../Agda/Circuit/Semantics/All.agda)
and `./check control` covers
[controlled circuits](../Agda/Circuit/Control/All.agda).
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

## Derive once, specialise later

[Substitution](../Agda/Circuit/Parameterised/Substitution.agda) replaces each gate by
a diagram of the same type. Identity and composition are proved for this
operation. For `Translate.derive`, show that each original axiom becomes
derivable, including its side conditions. All proof steps then transfer.

[Parameters](../Agda/Circuit/Parameterised/Parameters.agda) derives fusion of two parallel
phase layers for every width. `Instantiate.specialize` evaluates variables
in a symbolic proof. This is a syntactic transformation. To claim semantic
soundness choose a model in which the equations hold.

[PhaseWords](../Agda/Circuit/Parameterised/PhaseWords.agda) proves soundness and completeness
for one-wire words with phase accumulation in a supplied monoid. The
half-turn example uses addition modulo two and transfers the word proof
to diagrams. No claim about arbitrary unitary circuits or analytic properties
of the complex exponential is needed.

## Supply semantics once

[Model](../Agda/Circuit/Semantics/Model.agda) packages arrows, their equality and
composition laws. Use `Interpret M Gate image` to evaluate circuits from
the meanings of the gates. Supply `Valid R`, one case per axiom. Then
`sound R valid` proves that every derivation preserves meaning.
The equality can be pointwise or a quotient, provided both compositions
respect it. Additional operations will need their own compatibility proofs.

- [Partial](../Agda/Circuit/Semantics/Partial.agda) gives partial functions on registers
  over any alphabet. For Boolean registers it proves soundness for every
  ancilla derivation. The input 01 also refutes reverse cancellation.
- [Weights](../Agda/Circuit/Semantics/Weights.agda) builds an invariant from any
  commutative monoid. A parity invariant proves a single minus sign
  cannot be removed by cancelling pairs.

## Control a subcircuit

[Control](../Agda/Circuit/Control/Control.agda) extends a signature by a binary
branch on **whole square circuits**. A controlled circuit is the case
where the false branch does nothing. Apply `Extend` again to nest controls.
The body can change widths internally. The model must provide `Choice`,
including proof that selection respects the chosen equality.

- [BooleanControl](../Agda/Circuit/Control/BooleanControl.agda) checks that a disabled
  partial test cannot fail. It also derives idempotence of the controlled test.
- [Diagonal](../Agda/Circuit/Control/Diagonal.agda) uses a label per basis state.
  In the sign model, controlling a minus sign once gives Z and twice gives
  CZ. The proof checks the CZ truth table and derives cancellation of
  both gates. This concrete model uses ordinary Agda pattern matching on
  equal natural-number indices. It and the control index use `--safe`
  without the optional cubical compatibility flag.
- [RelativePhase](../Agda/Circuit/Control/RelativePhase.agda) disproves congruence
  for equality up to a common sign. The two controlled scalars have
  diagonals (1,1) and (1,−1). No common sign identifies them.
