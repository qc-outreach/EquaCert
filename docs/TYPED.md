# Extending a circuit language

Run `./check setup` and `./check typed`. The latter imports [the entire
extension](../Agda/Typed/All.agda) in Agda safe mode. Existing Table 1
theorems and their gate signatures are unchanged.

## Place a gate on any number of wires

Give [Typed.Arity](../Agda/Typed/Arity.agda) a family `Gate : ℕ → Set`.
For a gate acting on k wires, `place l g r` leaves l wires idle on the
left and r on the right. The result is a word, so the existing monoid
proofs apply. Use `includeWord` to translate the syntax of a legacy circuit.
Specify the local rules at their valid widths. Shifting a rule, moving a
scalar and commuting disjoint gates are built in.

[MultiX](../Agda/Typed/MultiX.agda) reuses the one-bit proof by setting
all controls to true. For any number of controls, repeating **one fixed**
multi-controlled X has a sound and complete cancellation rule. The proof
`place-complete` transports this derivation to any idle margins.
`commute` uses four- and five-wire gates in the same nine-wire circuit.
Changing the target or controls mid-word is outside the completeness claim.

## Change the width

Give [Typed.Diagram](../Agda/Typed/Diagram.agda) a signature indexed by
input and output width. Compose in time with `f ▷ g` and in parallel
with `f ⊗ g`. The middle widths of a sequential composition must match.
Declare equations as a family `R : Rule`, then open `Theory R`.
The base theory includes category laws, binary tensor functoriality and
congruence. Extra laws such as exchange or regrouping tensor factors
belong to the chosen presentation.

[Ancilla](../Agda/Typed/Ancilla.agda) derives `copy ▷ merge ≈ id` from
CNOT cancellation and a zero test after initialisation. Boolean inputs
are copied in the computational basis. In the reverse order, unequal
bits fail the test. This is a partial map, distinct from discarding a wire.

[Words](../Agda/Typed/Words.agda) translates placed gates and reuses
word proofs. Give `Transfer.derive` the images of the axioms to obtain
the translated derivation. It makes no claim that every proof translates back.

## Derive once, specialise later

[Substitution](../Agda/Typed/Substitution.agda) replaces each gate by
a diagram of the same type. Identity and composition are proved for this
operation. For `Translate.derive`, show that each original axiom becomes
derivable, including its side conditions. All proof steps then transfer.

[Parameters](../Agda/Typed/Parameters.agda) derives fusion of two parallel
phase layers for every width. `Instantiate.specialize` evaluates variables
in a symbolic proof. This is a syntactic transformation. To claim semantic
soundness choose a model in which the equations hold.

[PhaseWords](../Agda/Typed/PhaseWords.agda) proves soundness and completeness
for one-wire words with phase accumulation in a supplied monoid. The
half-turn example uses addition modulo two and transfers the word proof
to diagrams. No claim about arbitrary unitary circuits or analytic properties
of the complex exponential is needed.
