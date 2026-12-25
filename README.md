# Delgadino–Gvalani–Rosenzweig: manuscripts and formalizations

Research manuscripts and Lean formalizations by **Matias G. Delgadino, Rishabh Gvalani and Matthew Rosenzweig**.

The catalogue is organized by research theme. Each project has one home, with its paper, formalization and verification information together when available. Closely related projects are cross-linked rather than duplicated.

## Diffusive log/Riesz gases in the Hilbert–Schmidt regime

- **[Sharp mean-field estimates](projects/hilbert-schmidt-mean-field/)** — [revised manuscript (clean PDF)](projects/hilbert-schmidt-mean-field/manuscript/paper-revised.pdf), alongside the accepted Lean release with its precise coverage and correspondence qualifications. [Original preprint](https://arxiv.org/abs/2609.02743).
- **[Sharp two-sided size of chaos](projects/hilbert-schmidt-size-of-chaos/)** — quantitative equilibrium chaos estimates. [Draft PDF](projects/hilbert-schmidt-size-of-chaos/manuscript/paper.pdf).
- **[Dynamical local propagation of chaos](projects/hilbert-schmidt-local-chaos/)** — local estimates for diffusive log/Riesz dynamics. [Draft PDF](projects/hilbert-schmidt-local-chaos/manuscript/paper.pdf).

## Attractive logarithmic gases

- **[Sharp partition function bound for the attractive logarithmic gas](https://arxiv.org/abs/2611.14914)** — [arXiv preprint (13 pages)](https://arxiv.org/pdf/2611.14914). The [Lean formalisation](projects/attractive-log-equilibrium/lean/) proves Theorem 2.1 under the [integrability and log-HLS assumptions](projects/attractive-log-equilibrium/verification/SCOPE.md) of the preprint.
- **[Part I: partition functions and equilibrium fluctuations](projects/attractive-log-equilibrium/)** — all-order equilibrium expansions, marginals, cumulants, and fluctuations. [Working draft (127 pages)](projects/attractive-log-equilibrium/manuscript/paper.pdf).
- **[Part II: mean-field dynamics](projects/attractive-log-dynamics/)** — modulated free energy and uniform-in-time near-equilibrium estimates under the stated assumptions. [Draft PDF](projects/attractive-log-dynamics/manuscript/paper.pdf).
- **[Uniform LSI on the homogeneous two-dimensional torus](projects/attractive-log-uniform-lsi/)** — completed formalization throughout the subcritical coupling range, uniformly on compact subintervals. A natural-language informalization will follow. This is a separate result, not a formalization of all of Parts I and II.

## Functional inequalities for mean-field systems

- **[The mean-field limit of the log Sobolev constant](projects/sharp-mean-field-lsi/)** ([arXiv:2612.41399](https://arxiv.org/abs/2612.41399)) — the [manuscript](projects/sharp-mean-field-lsi/manuscript/paper.pdf) identifies the sharp limits for symmetric and unrestricted observables and shows that they can differ. The [comparison with Lean](projects/sharp-mean-field-lsi/CORRESPONDENCE.md) explains the scope of the [original formalisation](projects/sharp-mean-field-lsi/lean/comparator/) and the [standalone package prepared for Palomar](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/palomar-lsi), including where the proofs differ. See the [verification records](projects/sharp-mean-field-lsi/verification/) for both comparisons and the separate results on singular interactions.
- **[Singular Riesz functional inequalities](projects/singular-riesz-functional-inequalities/)** — links to the existing public formalization of periodic LSI/Poincaré inequalities and whole-space Riesz Poincaré inequalities.
- **[Homogeneous attractive-log LSI](projects/attractive-log-uniform-lsi/)** also belongs to this theme.

## Reading the status of a project

**Manuscript status**, **formal verification**, and **manuscript–Lean correspondence** are separate. A checked Lean result does not imply that every assertion in a companion working draft has been formalized, or that the authors have completed their review of the draft. Consult each project's scope and verification records.

The four working manuscripts carry a DRAFT watermark and a Statement on AI use. They are AI-generated working manuscripts. The authors are formalizing results in Lean and reworking the natural-language presentation. Statements, proofs, references and exposition remain subject to correction.

## Using the Lean sources

Each formalization is an independent Lean project with its own pinned toolchain and dependencies. Follow its project README rather than running a repository-wide Lake build. Selected public source and verification records are included; development worktrees, caches and private operational material are not part of this catalogue.

Each included Lean package records its checked release targets and exact source pins. The sharp mean-field LSI refresh adds source-bound cloud integration checks; preserved historical clean-build receipts are not claims of an all-fresh rebuild of the refreshed tree. Consult each project’s verification directory. Compilation is distinct from manuscript correspondence and independent proof replay.

## Contact

- [Matias G. Delgadino](https://math.utexas.edu/directory/matias-delgadino) — matias.delgadino@math.utexas.edu
- [Rishabh Gvalani](https://webhomes.maths.ed.ac.uk/~rgvalani/) — rishabh.gvalani@ed.ac.uk
- [Matthew Rosenzweig](https://matthewrosenzweigwork-max.github.io/) — mrosenz2@andrew.cmu.edu

Licensing and third-party notices, where provided, apply to the relevant material; this catalogue does not impose a new blanket license on its component projects.

