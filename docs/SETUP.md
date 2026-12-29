# Running EquaCert

[Home](../README.md) · [Tutorial](BUILD_YOUR_OWN.md) · [Proof index](PROOFS.md) · [Lean](../Lean/README.md)

## Agda

Use a Git clone so Git can retrieve the exact EucDomain revision. The
[Agda 2.8.0 release](https://github.com/agda/agda/releases/tag/v2.8.0)
provides the compiler. Check that `agda --version` and `python3 --version`
work in your terminal. The [runner](../check) requires Python 3.8 or later
and uses only the Python standard library.

```sh
git clone https://github.com/qc-outreach/EquaCert.git
cd EquaCert
./check setup
./check template
```

Setup downloads [standard library 2.4](https://github.com/agda/agda-stdlib/tree/v2.4)
to `_build/stdlib-2.4` and initializes the [EucDomain](https://github.com/onestruggler/EucDomain)
submodule. It leaves your global Agda library settings unchanged. After
setup, you can run Agda checks offline. To use an existing copy of the
standard library, set `AGDA_STDLIB` to the directory that contains
`standard-library.agda-lib` before running setup and checks.

The [project file](../equacert.agda-lib) exposes `Agda/` and the repository
root. For example, `open import Word.Base` uses [Agda/Word/Base.agda](../Agda/Word/Base.agda).
Use the file's location relative to its source root for its module name.
A file `MyTheory.agda` in the repository root declares `module MyTheory where`.
A file `Exercises/MyTheory.agda` declares `module Exercises.MyTheory where`.

## Commands

| Command | What it checks or creates |
| --- | --- |
| `./check typed` | [Circuits that change width](NARY.md) in Agda safe mode |
| `./check pilots` | The typed starter and [applications](NARY.md#applications-and-limits) |
| `./check new-typed MyCircuit` | An editable [typed theory](TYPED_START.md) |
| `./check demo` | One Clifford derivation, H³ = H |
| `./check bitflip` | Soundness and completeness for a single X gate |
| `./check template` | The one-wire S presentation |
| `./check solution` | The S and Z presentation |
| `./check new MyTheory` | A copy of the starter with a matching module name. Existing files are preserved. |
| `./check MyTheory.agda` | Your saved proof in Agda's safe mode |
| `./check list` | Names and source paths for the Agda targets |
| `./check --lean list` | Names and source paths for the Lean targets |

For a new module, choose a name starting with a capital letter followed
by letters or digits. Save your changes before checking them. You can
also run `python3 check` in place of `./check`.

## VS Code

Open [EquaCert.code-workspace](../EquaCert.code-workspace) using **File →
Open Workspace from File**. In a trusted workspace, open **Tasks: Run Task**
from the Command Palette. Select **EquaCert: Set up Agda libraries** once,
then **EquaCert: Create an editable theory**. Open the resulting file,
edit it, save it and select **EquaCert: Check current Agda file**.
The commands in a separate terminal also work when VS Code disables tasks.

## Troubleshooting

| Symptom | What to do |
| --- | --- |
| Missing standard library or EucDomain | Run `./check setup` from your Git clone. A GitHub ZIP omits the submodule. |
| Agda reports a module name mismatch | Check the module name, spelling and case against the file path. |
| `Unsolved interaction metas` | Finish every proof hole. A file with an open goal has not passed. |
| A proof step fails after adding a gate | Check its semantics and every pattern match on gates. Compare with [the worked example](../Templates/Solution.agda). |
| The full Table 1 check runs out of memory | Start with one target. The runner launches a fresh Agda process for each development before checking the index, with a heap limit of 12 GiB per process. Rerunning reuses completed interfaces. |
| Lean or Lake is missing | Follow the [Lean setup instructions](../Lean/README.md). Lean has its own dependencies. |

## Check the navigation and templates

Run `python3 -m unittest discover -s tests` to verify the command mappings,
local documentation links and template creation. These tests are separate
from checking the mathematical proofs.
