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

## Supply semantics once

[Model](../Agda/Typed/Model.agda) packages arrows, their equality and
composition laws. Use `Interpret M Gate image` to evaluate circuits from
the meanings of the gates. Supply `Valid R`, one case per axiom. Then
`sound R valid` proves that every derivation preserves meaning.
The equality can be pointwise or a quotient, provided both compositions
respect it. Additional operations will need their own compatibility proofs.

- [Partial](../Agda/Typed/Partial.agda) gives partial functions on registers
  over any alphabet. For Boolean registers it proves soundness for every
  ancilla derivation. The input 01 also refutes reverse cancellation.
- [Weights](../Agda/Typed/Weights.agda) builds an invariant from any
  commutative monoid. A parity invariant proves a single minus sign
  cannot be removed by cancelling pairs.

## Control a subcircuit

[Control](../Agda/Typed/Control.agda) extends a signature by a binary
branch on **whole square circuits**. A controlled circuit is the case
where the false branch does nothing. Apply `Extend` again to nest controls.
The body can change widths internally. The model must provide `Choice`,
including proof that selection respects the chosen equality.

- [BooleanControl](../Agda/Typed/BooleanControl.agda) checks that a disabled
  partial test cannot fail. It also derives idempotence of the controlled test.
- [Diagonal](../Agda/Typed/Diagonal.agda) uses a label per basis state.
  In the sign model, controlling a minus sign once gives Z and twice gives
  CZ. The proof checks the CZ truth table and derives cancellation of
  both gates. This concrete model uses ordinary Agda pattern matching on
  equal natural-number indices. It, PhaseLayers, Optics and the aggregate index use `--safe`
  without the optional cubical compatibility flag.
- [RelativePhase](../Agda/Typed/RelativePhase.agda) disproves congruence
  for equality up to a common sign. The two controlled scalars have
  diagonals (1,1) and (1,−1). No common sign identifies them.
- [Controlled one-qubit words](DELORME.md) proves the completeness
  implication of Delorme’s Theorem 3.33 from the ten QC schemas and
  wire coherence for every control count. Agda takes one analytic model.
  Lean checks the concrete theorem over real angles and complex matrices.

## Choose a proof strategy

| Goal | Reusable result | What you supply |
| --- | --- | --- |
| Completeness by normal forms | [Normalise.complete](../Agda/Typed/Proofs.agda) | A derivation to a representative and a way to join representatives for equal inputs |
| Completeness by translation | [Via.complete](../Agda/Typed/Proofs.agda) | A complete target, preservation of semantic equality, the reverse derivation of each target rule and a round trip on generators via `section` |
| Independence | [Labels.Separator](../Agda/Typed/Independence.agda) | A model satisfying the remaining labels and separating an omitted equation |
| Minimality under deletion | [Intended.minimal](../Agda/Typed/Independence.agda) | Validity, completeness and independence of every label |
| Lower bound on label count | [Count.lower-bound](../Agda/Typed/LowerBound.agda) | A complete competitor. Each model violates a true equation, validity per label is decidable and each label breaks at most one model.|

A label may represent a whole schema. For control extensions, rebuild
the control language **after** deleting the source rule. Otherwise a
congruence premise could carry the deleted rule back into a proof.

Three examples illustrate the scope of these methods.

- `Proofs.Boxes` gives a reference presentation for every model. Its
  alphabet contains every arrow and its rules include equality of atomic
  arrows. It gives no finite presentation or equality algorithm.
- [PhaseLayers](../Agda/Typed/PhaseLayers.agda) proves completeness at
  every positive width for words of uniform layers when phase labels are
  canonical. Each layer applies one label to every wire. The input
  `10…0` recovers the accumulated label.
- `Independence.Ancilla` proves both ancilla axioms necessary via counts
  of individual gates. Completeness of these two axioms is not assumed.

To prove a **minimum** count, apply the lower bound to every permitted
competitor and exhibit a matching complete presentation. Independence
by itself gives no such bound.

## Applications and limits

| Entry point | Checked claim | Scope |
| --- | --- | --- |
| [Matrices](../Agda/Typed/Matrices.agda) and [BlockControl](../Agda/Typed/BlockControl.agda) | A model and a compatible controlled operation | Rectangular binary-register matrices over a commutative semiring, including zero wires |
| [Qubit](../Agda/Typed/Qubit.agda) | Sound cancellation of H and CX, phase and scalar fusion and units | Six rule schemata under the explicit `Coefficients` assumptions. No proof of analytic identities or universal QC completeness |
| [Dyadic](../Agda/Typed/Dyadic.agda) | Soundness, normalisation, completeness and a proof-producing decision procedure | CX and Rₖ at any width and precision. Two block comparison rules with semantic side conditions |
| [ValueControl](../Agda/Typed/ValueControl.agda) | Value-selected branches respect identity, composition and equality | Partial basis maps on registers over Fin d |
| [Channels](../Agda/Typed/Channels.agda) | Measurement and re-encoding give idempotent dephasing, which preserves trace | Matrix indices encode classical bits and one-qubit matrix units. No type-level separation of classical and quantum wires or general CPTP theorem |
| [Spiders](../Agda/Typed/Spiders.agda) | Z-spider identity and serial fusion across any positive number of shared wires | Arbitrary exterior arities, multiplicative coefficients. A subset of ZX |
| [Optics](../Agda/Typed/Optics.agda) | Soundness and completeness for independent number-phase shifts | Any finite number of modes, unbounded number-basis occupations, no mode mixing or analytic completion |

The dyadic algorithm first derives a diagonal block followed by a linear
block. The rules compare linear blocks by their action on bits and
diagonal blocks by their exponents modulo 2ᵏ. Neither rule directly
compares mixed circuits. These comparisons can take exponential time.
This is a different presentation from the finite lists in the Zoo.
[Four executable checks](../Agda/Typed/DyadicTests.agda) distinguish
control and target phases and check the period of T.
