# Third-party Lean sources

The [sharp mean-field LSI development](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/a2ab45e31ebb916d45b05d9903d8564d8fa28325/projects/sharp-mean-field-lsi/lean/SharpSymmetricLSI/Vendor)
includes selected modules from two projects. The licence and attribution
notices below apply to those modules.

## Tau Ceti

Copyright © 2026 The Tau Ceti contributors.

The modules in [TauCeti](SharpSymmetricLSI/Vendor/TauCeti) come from
[Tau Ceti at `b6d1ecaf`](https://github.com/TauCetiProject/TauCeti/tree/b6d1ecaf5bf5781b2852ea17e3e2b00f4416afae).
The LSI development adapted the import paths to the local directory structure.
The [original notice](SharpSymmetricLSI/Vendor/TauCeti/NOTICE) lists the
modules and their provenance. The [Apache License 2.0](SharpSymmetricLSI/Vendor/TauCeti/LICENSE)
accompanies the sources.

## Lean Statistical Learning Theory

Copyright © 2026 Yuanhe Zhang and the lean-stat-learning-theory contributors.
The authors are Yuanhe Zhang, Jason D. Lee, and Fanghui Liu.

The modules in [SLT](SharpSymmetricLSI/Vendor/SLT) come from
[lean-stat-learning-theory at `d0f506f0`](https://github.com/YuanheZ/lean-stat-learning-theory/tree/d0f506f0a695018265dccb33bcb05e2f5ca1c876).
They include the one-dimensional Gaussian log Sobolev inequality.
The [original notice](SharpSymmetricLSI/Vendor/SLT/NOTICE) records the changes
to import paths and the port to the pinned Lean and Mathlib versions.
We also adapted these files to Lean’s module system for this distribution.
In `GaussianPoincare/LevyContinuity.lean`, we added `import all Mathlib.Tactic.CongrExclamation`
to make the private congruence lemma used by `convert` available to the original proof.
The [Apache License 2.0](SharpSymmetricLSI/Vendor/SLT/LICENSE) accompanies
the sources.
