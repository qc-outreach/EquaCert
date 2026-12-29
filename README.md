# EquaCert

**Check quantum circuit rewrite rules in Agda and Lean.** A sound rule set
preserves the meaning of a circuit. A complete one lets you derive every
equality between circuits with the same meaning.

[Paper](https://arxiv.org/abs/2612.27300) · [Proof index](docs/PROOFS.md) · [Build your own equational theory](docs/BUILD_YOUR_OWN.md) · [Lean guide](Lean/README.md) · [Archived proofs](https://doi.org/10.5281/zenodo.24562505)

| I want to… | Start here |
| --- | --- |
| See how a rewrite works | [Cancel two Hadamards in a three-gate circuit](Agda/Examples/FirstRewrite.agda) |
| Write my own proof | [Add a Z gate to a theory of S gates](docs/BUILD_YOUR_OWN.md) |
| Extend the circuit language | [N-ary gates and checked examples](docs/NARY.md) |
| Start a typed theory | [Copy a bit and merge it back](docs/TYPED_START.md) |
| Find the theorem for a Rewrite Zoo result | [Open the proof index with source links](docs/ZOO.md) |
| Prove a result with an AI agent | [Try an example prompt](#prove-a-new-result-with-an-ai-agent) |
| Check a published result | [Find the Agda and Lean statements for all 16 rows of Table 1](docs/PROOFS.md#table-1) |
| Explore the seven rules for four-bit reversible circuits | [Read the rules and the Section 6 theorem](docs/PROOFS.md#section-6) |

## Run your first example

Use Git, Python 3.8+ and [Agda 2.8.0](https://github.com/agda/agda/releases/tag/v2.8.0)
on macOS, Linux or WSL. For Lean alone, follow the [Lean guide](Lean/README.md).

```sh
git clone https://github.com/qc-outreach/EquaCert.git
cd EquaCert
./check setup
./check demo
```

Look for **Checked demo with Agda.** The example uses the equation
`H • H ≈ ε` to rewrite `(H • H) • H` to `H`, where `ε` is the empty circuit.
The first run also checks the standard library modules it needs.

## Build your own equational theory

```sh
./check new MyTheory
./check MyTheory.agda
```

Open `MyTheory.agda`. You now have a working proof that **S⁴ = I** suffices
to derive every valid equality between one-wire circuits built from S.
The [tutorial](docs/BUILD_YOUR_OWN.md) walks you through adding a primitive
Z gate and the rule **Z = S²**. You will prove **Z² = I** and **ZS = SZ**,
then see why Agda rejects a false equation.

You supply the gate semantics, equations and proof. Agda checks that the
proof establishes the statement you wrote. Compare the [starter](Templates/Starter.agda)
and [worked solution](Templates/Solution.agda) at any step.

## Work with different input and output widths

Use [typed circuits](docs/NARY.md) for gates such as preparation, tests,
controlled subcircuits and parameterised rotations. With the Agda libraries
installed, try the [editable example](docs/TYPED_START.md).

```sh
./check new-typed MyCircuit
./check MyCircuit.agda
./check pilots
```

The last command checks the starter and the other applications in safe
mode. The [guide](docs/NARY.md) lists the checks for the other parts. The
[Zoo index](docs/ZOO.md) distinguishes the original Agda and Lean results
from the new examples and their more limited claims.

## Prove a new result with an AI agent

Open the repository in your coding agent and ask it to read [CLAUDE.md](CLAUDE.md).
Specify the circuit family, the allowed rules and the claim you want to prove.
For example, after creating `MyTheory.agda` above, try this prompt.

> In `MyTheory.agda`, prove that inserting four consecutive S gates between
> any two words `u` and `v` leaves `u • v` unchanged. Use only the existing
> rules. Explain the derivation, run `./check MyTheory.agda` and show me
> the output.

Review the theorem statement and its assumptions, then rerun the check yourself.

## Recheck a result

Run a single target first. The [proof index](docs/PROOFS.md) gives the
scope, assumptions and source files for each result.

| Result | Agda | Lean |
| --- | --- | --- |
| Qubit Clifford | `./check clifford` | `./check --lean clifford` |
| Qudit Clifford in odd prime dimensions | `./check qudit` | `./check --lean qudit` |
| Six minimality results | `./check minimality` | `./check --lean minimality` |
| All of Table 1 | `./check table1` | `./check --lean table1` |
| Section 6, reversible circuits | `./check reversible` | `./check --lean reversible` |

Use `./check list` or `./check --lean list` for all targets. The full
Agda index loads over a thousand modules. Section 6 has a separate target.
For Lean, also inspect the [axiom audit](Lean/README.md).

[Setup and troubleshooting](docs/SETUP.md) · [VS Code workspace](EquaCert.code-workspace) · [Sources and acknowledgements](docs/SOURCES.md)
