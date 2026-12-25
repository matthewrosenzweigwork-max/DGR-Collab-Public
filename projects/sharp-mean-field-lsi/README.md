# Sharp mean-field LSI rates and singular counterexamples

Matias G. Delgadino, Rishabh S. Gvalani, and Matthew Rosenzweig

[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000017.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000017&version=1)

**[arXiv:2612.41399](https://arxiv.org/abs/2612.41399)** · **[Read the manuscript (44 pages)](manuscript/paper.pdf)** · **[LaTeX source](manuscript/source/)** · **[Lean formalisation](lean/)** · **[Palomar registry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000017&version=1)**

This directory contains our work on the mean-field limit of the optimal log Sobolev constant of interacting particle systems, including the manuscript, the Lean formalisation, and further results concerning singular interactions.

## Status

- **Manuscript:** *The mean-field limit of the log Sobolev constant* gives a natural-language account of the principal results of the Lean formalisation.
- **Lean formalisation:** the sharp limiting constants for symmetric and unrestricted observables, a criterion for their equality, and examples of strict separation.
- **Verification:** the standalone Lean formalisation has been independently verified and registered with [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000017&version=1), with 47 verified statements.
- **Correspondence:** both Lean packages establish all the conclusions of Theorem 2.1. A [section-by-section comparison](CORRESPONDENCE.md) describes the differences between the mathematical arguments in the manuscript and their formal counterparts.

## The mean-field limit of the log Sobolev constant

We consider mean-field Gibbs measures on the torus with semiconvex confinement and interaction potentials. Although the Gibbs measures are invariant under permutations of the particles, restricting the class of observables to symmetric functions can change the limiting log Sobolev constant.

In Theorem 2.1, we establish that

$$
\lim_{N\to\infty}r_N^{\mathrm{sym}}=r_*,
\qquad
\lim_{N\to\infty}r_N^{\mathrm{all}}=r_{\mathrm{ms}}.
$$

Here $r_*$ is the Polyak–Łojasiewicz constant of the McKean–Vlasov free energy. The unrestricted limiting constant $r_{\mathrm{ms}}$ is characterised by a multispecies variational problem in which different groups of particles may have different densities.

These results resolve the conjecture of Delgadino, Gvalani, Pavliotis, and Smith ([2023, Conjecture 1](https://arxiv.org/abs/2112.06304)).

The two limiting constants are positive under precisely the same conditions. However, for the repulsive cosine interaction on the unit circle, we prove that

$$
r_{\mathrm{ms}}=4\pi^2<r_*.
$$

## Further results in Lean

The Lean development also contains [counterexamples for singular interactions](lean/Campaign/DGPS/SingularCounterexample/Main.lean) which lie outside the assumptions of the manuscript. In these examples, the finite-particle Poincaré and log Sobolev constants vanish despite the positivity of the corresponding mean-field variational constants.

## Lean sources and verification

| Formalisation | Statements and proofs | Comparator |
|---|---|---|
| [Standalone Palomar package](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/palomar-lsi) | [Challenge](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/blob/palomar-lsi/Challenge.lean) · [Solution](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/blob/palomar-lsi/Solution.lean) | [47 statements passed](verification/palomar-lsi/verification-receipt.json) |
| [Original Lean development](lean/) | [Challenge](lean/comparator/Challenge.lean) · [Solution](lean/comparator/Solution.lean) | [38 statements passed](lean/comparator/verification-receipt.json) |

The two lists of statements overlap. The [verification records](verification/README.md) document the scope of each verification, the supporting proofs, and the additional developments concerning singular interactions.
