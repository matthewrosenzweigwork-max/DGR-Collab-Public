# Independent Lean challenge and solution

`Challenge.lean` imports only `Mathlib`. It includes the concrete mathematical
definitions and 38 theorem targets for the principal symmetric and unrestricted
results, equilibrium and coercivity, variational recovery, defective inequalities,
Gaussian and Gibbs compactness, joint replacement, unrestricted Poincaré
comparison, and concrete optimiser and strict-separation examples. The 38 `sorry`
proofs are intentional challenge holes. No definition is left unspecified.

The product-recovery target retains the existing Lean statement: positive gap and
measurable nonnegative factors. It does not encode the additional smooth-positive
and identical-factor clauses in the current manuscript.

`Solution.lean` imports the existing proof modules, repeats the same target
propositions, and proves them using the original theorems. It has no proof holes or
new axioms. The files are separate environments. Do not import `Challenge` into
`Solution`, because the challenge deliberately redeclares the original mathematical
definitions under their original names.

The package retains Lean **v4.35.0-rc3** and Mathlib
**ec6a61cec0d8f9fda04453e9bb5761a79aa43a70**. The target mapping and original source
hashes are recorded in `challenge-targets.json`. The packaging generator is
`make_challenge.py`.

## Verification result

On 19 December 2026 the official Lean Comparator accepted all 38 targets in
`comparator.json` with exit code 0. Con-Ron, NanoDa and Lean’s default kernel
each accepted the solution. Comparator also rejected a changed statement, a
forbidden axiom and a missing target. These three controls used the first
theorem, with a nonexistent name added for the missing-target check.

The [verification receipt](verification-receipt.json) records the tool and
source hashes, export hashes, kernel diagnostics and control results. The run
rebuilt the independent Challenge and reused a frozen Solution export after
checking its digest, proof inputs, dependencies, target names and compiler
against the earlier build receipt. All three kernels checked that export during
the successful run. The scope is the listed Lean statements, subject to the
product-recovery qualification above.

## Running Comparator

From `lean/comparator/`, with the pinned dependencies and Comparator tools installed, run:

```sh
lake comparator --config comparator.json
```

The wrapper Lake package adds the challenge and solution targets and uses
`.lake/build-challenge` inside this folder. Its three original proof libraries use
`srcDir = ".."`, so their sources remain in the parent folder. The copied manifest
and toolchain files retain the exact original pins. The original package
configuration, manifests, toolchain files, and proof sources remain unchanged.

`comparator.json` selects all 38 theorems, permits only `propext`,
`Classical.choice`, and `Quot.sound`, and contains no definition holes
(`definition_names` is empty). Thus, the definitions appearing in the statements
must match between the two environments. Additional independent kernels can be
specified through a runtime configuration using the installed executable paths.

For a fresh run including the controls and both external kernels, use an
unprivileged Linux account with bubblewrap, the pinned dependencies and a
toolchain containing `leanexport`, `leanchecker`, `nanoda_bin` and `con-ron`.
Set `TOOLCHAIN` to the installed release directory and choose an unused output
directory. This command builds and exports both modules.

```sh
python3 run_challenge_comparator.py --project "$PWD" --toolchain "$TOOLCHAIN" \
  --manifest "$PWD/challenge-targets.json" --output "$PWD/evidence/fresh-run"
```
