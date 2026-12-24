# Attractive log gas I: partition functions and equilibrium fluctuations

Matias G. Delgadino, Rishabh Gvalani, and Matthew Rosenzweig

**[Read the draft (127 pages)](manuscript/paper.pdf)** · **[LaTeX source](manuscript/source/)** · **[arXiv preprint (13 pages)](https://arxiv.org/abs/2611.14914)**

This directory contains our work on the equilibrium properties of the attractive logarithmic gas in the mean-field regime, together with a Lean formalisation of one of the main results, the uniform partition function bound.

## Status

- **Manuscript:** public working draft.
- **Preprint:** the proof of the uniform partition function bound is presented in [*Sharp partition function bound for the attractive logarithmic gas* (arXiv:2611.14914)](https://arxiv.org/abs/2611.14914).
- **Lean formalisation:** the conditional uniform partition function bound, assuming the logarithmic Hardy–Littlewood–Sobolev inequality and absolute integrability of the interaction energy integrand, together with the existence of the Fourier-normalised logarithmic kernel. See the [exact scope](verification/SCOPE.md) and [verification records][verification].
- **Correspondence:** the Lean theorem `LogGasPaper.main_with_domain` establishes [Theorem 2.1 of the preprint](https://arxiv.org/pdf/2611.14914#page=3) under precisely the integrability and log-HLS assumptions (2.3) and (2.4).

## Relationship between the preprint and the full manuscript

The uniform partition function bound is a key ingredient in the analysis of the attractive logarithmic gas. The preprint establishes that, given a log-HLS inequality with constant $B\in(0,2d]$, the partition function satisfies

$$
\sup_{N\geq 2}\sup_{0\leq\beta\leq\beta_0} Z_{N,\beta}<\infty
$$

for every $0\leq\beta_0<B$.

In the full manuscript, we identify the sharp threshold for the validity of this bound with the global minimisation threshold of the macroscopic free energy. We use the bound to establish quantitative convergence of the partition function to a Carleman–Fredholm determinant, derive expansions to all orders for fixed-particle marginals, and study correlations and fluctuations at equilibrium. We also consider nonuniform reference measures and the planar logarithmic gas under quadratic confinement.

These further results are outside the scope of the current Lean formalisation.

## Lean sources and verification

[Challenge](lean/PaperDomainChallenge.lean) · [Solution](lean/PaperDomainSolution.lean) · [Build instructions][build] · [Verification records][verification]

[build]: https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/0e65eebf06a989e6da2f0ce34384afe75083d9d7/projects/attractive-log-equilibrium/lean
[verification]: https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/0e65eebf06a989e6da2f0ce34384afe75083d9d7/projects/attractive-log-equilibrium/verification
