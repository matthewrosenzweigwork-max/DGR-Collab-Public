# Mean-field limit of the log Sobolev constant

Matias G. Delgadino, Rishabh S. Gvalani, and Matthew Rosenzweig

How does the optimal logarithmic Sobolev constant of a mean-field Gibbs
measure depend on the number of particles? We identify its limit both for
symmetric observables and for arbitrary observables. Even though the Gibbs
measure is symmetric in the particle labels, restricting the observables to
be symmetric can strictly increase the limiting constant.

## The particle system

Let $m$ be normalised Haar measure on $\mathbb T^d=\mathbb R^d/\mathbb Z^d$,
where $d\geq 1$. We assume that $V$ and $W$ are continuous real-valued
functions on $\mathbb T^d$ and $\mathbb T^d\times\mathbb T^d$, respectively.
For some $K_V,K_W\geq 0$, their periodic lifts satisfy

$$
D^2 V\geq -K_V I_d,\qquad D^2 W\geq -K_W I_{2d}
$$

in the sense of distributions. The second bound is joint in both variables.
We also assume that $W(x,y)=W(y,x)$ and $W(x,x)=0$ for every $x,y$.
These are precisely the assumptions in `SharpLSI.Hyp`.

For $X=(x_1,\ldots,x_N)$, we define

$$
\mathcal H_N(X)=\sum_{i=1}^N V(x_i)
 +\frac1{2N}\sum_{i,j=1}^N W(x_i,x_j),\qquad
 dP_N=Z_N^{-1}e^{-\mathcal H_N}\,dm^{\otimes N},
$$

where $Z_N$ normalises the measure. For a probability measure $P$ and a
nonnegative integrable function $u$ of positive integral, we write

$$
\operatorname{Ent}_P(u)=\int u\log\left(\frac{u}{\int u\,dP}\right)dP,
\qquad 0\log 0=0.
$$

The unrestricted log Sobolev constant is

$$
r_N^{\mathrm{all}}=
\inf_{\substack{f\in H^1(P_N)\\ \operatorname{Ent}_{P_N}(f^2)>0}}
\frac{2\displaystyle\int\sum_{i=1}^N|\nabla_{x_i} f|^2\,dP_N}
{\operatorname{Ent}_{P_N}(f^2)}.
$$

We take the same infimum over symmetric observables to define
$r_N^{\mathrm{sym}}$. Here $H^1(P_N)$ consists of real functions whose
values and weak gradients are square integrable with respect to $P_N$.
Lean defines weak derivatives on the periodic lift. For the symmetric
infimum, it requires a representative unchanged by every permutation
of the particle labels.
The manuscript uses the $H^1(P_N)$ closure of smooth symmetric functions.
These descriptions agree up to null sets. For fixed $N$, the Gibbs density
is bounded above and away from zero, so one can approximate in the usual
$H^1$ norm and average over the finitely many permutations.

## The two limits

For $\nu\in\mathcal P(\mathbb T^d)$ we define the free energy and its infimum by

$$
\mathcal F(\nu)=\mathsf H(\nu\mid m)+\int V\,d\nu
  +\frac12\iint W(x,y)\,d\nu(x)\,d\nu(y),\qquad
\mathcal F_\ast=\inf_{\nu\in\mathcal P(\mathbb T^d)}\mathcal F(\nu).
$$

Here $\mathsf H(\rho m\mid m)=\int\rho\log\rho\,dm$, and the relative entropy
is infinite if $\nu$ is not absolutely continuous with respect to $m$.
We write $(W\ast\rho)(x)=\int W(x,y)\rho(y)\,dm(y)$.

**Symmetric observables** (`R01_sharp_symmetric_lsi_limit`). For a probability
density $\rho$ with $\sqrt\rho\in H^1(m)$, let

$$
\begin{aligned}
\mathcal G(\rho)&=\mathcal F(\rho m)-\mathcal F_\ast,\\
\mathcal D(\rho)&=\int\left|2\nabla\sqrt\rho+
  \sqrt\rho\,\nabla(V+W\ast\rho)\right|^2\,dm.
\end{aligned}
$$

Then

$$
\lim_{N\to\infty}r_N^{\mathrm{sym}}=r_\ast,\qquad
r_\ast=\inf_{\rho:\,\mathcal G(\rho)>0}
       \frac{\mathcal D(\rho)}{2\mathcal G(\rho)}.
$$

**Unrestricted observables** (`S01_full_labeled_lsi_limit`). We may now
distinguish groups of particle labels. Consider any finite number $q\geq1$
of groups with weights $\theta_s>0$ summing to one. Each $\rho^{(s)}$ is a
probability density with $\sqrt{\rho^{(s)}}\in H^1(m)$. Writing
$\bar\rho=\sum_s\theta_s\rho^{(s)}$, we define

$$
\begin{aligned}
\mathcal G_{\boldsymbol\theta}(\boldsymbol\rho)
 &=\sum_s\theta_s\mathsf H(\rho^{(s)}m\mid m)+\int V\bar\rho\,dm\\
 &\quad+\frac12\iint W(x,y)\bar\rho(x)\bar\rho(y)\,dm(x)\,dm(y)-\mathcal F_\ast,\\
\mathcal D_{\boldsymbol\theta}(\boldsymbol\rho)
 &=\sum_s\theta_s\int\left|2\nabla\sqrt{\rho^{(s)}}+
 \sqrt{\rho^{(s)}}\,\nabla(V+W\ast\bar\rho)\right|^2\,dm.
\end{aligned}
$$

Then

$$
\lim_{N\to\infty}r_N^{\mathrm{all}}=r_{\mathrm{ms}},\qquad
r_{\mathrm{ms}}=
\inf_{\substack{q,\boldsymbol\theta,\boldsymbol\rho\\
  \mathcal G_{\boldsymbol\theta}(\boldsymbol\rho)>0}}
\frac{\mathcal D_{\boldsymbol\theta}(\boldsymbol\rho)}
     {2\mathcal G_{\boldsymbol\theta}(\boldsymbol\rho)}.
$$

The infimum runs over all such families, including the choice of $q$ and
the weights. Taking $q=1$ gives $r_{\mathrm{ms}}\leq r_\ast$. With two
equally weighted groups one can vary the two densities in opposite
directions while keeping $\bar\rho$ fixed. The interaction potential then
stays the same, although the entropy and dissipation can change.

Both limits are taken in $[0,\infty]$ in Lean. Neither theorem assumes that
$r_\ast$ is positive. The square roots in the dissipation allow densities
that vanish. Lean assigns infinite dissipation if the required weak
gradient of the potential does not exist.

## Strict separation on the circle

Take $d=1$, $V=0$, and $W(x,y)=\cos(2\pi(x-y))-1$.

**Attainment** (`NV01_nonvacuous`). There exists a smooth, strictly positive
probability density $\rho$ such that

$$
\mathcal G(\rho)>0,\qquad \mathcal D(\rho)=2r_\ast\mathcal G(\rho),
\qquad \lambda_{\mathrm P}(\rho m)<r_\ast.
$$

Thus $\rho$ attains the scalar infimum. We use the convention

$$
\lambda_{\mathrm P}(\nu)=
\inf_{\substack{h\in H^1(\nu)\\ \operatorname{Var}_\nu(h)>0}}
\frac{\int|\nabla h|^2\,d\nu}{\operatorname{Var}_\nu(h)}.
$$

**Separation** (`NV01_prop82_applies`). For the same interaction,

$$
\lim_{N\to\infty}r_N^{\mathrm{all}}
=r_{\mathrm{ms}}<r_\ast
=\lim_{N\to\infty}r_N^{\mathrm{sym}}.
$$

These two declarations concern unit coupling. They do not assert a
numerical value for either limit or a result for every coupling.

## Relation to earlier work

For researchers studying relaxation to equilibrium in interacting
diffusions, a uniform positive lower bound on the log Sobolev constant
gives an entropy decay estimate independent of the number of particles.
[Wang, Theorem 1](https://arxiv.org/abs/2408.03283v2) obtains such a bound
under convexity along linear interpolations of probability measures and
additional hypotheses. [Monmarché](https://arxiv.org/abs/2609.06574) studies
when a positive dissipation constant for the limiting free energy gives
uniform particle inequalities. A uniform lower bound alone leaves open
the value of the optimal constant as $N$ tends to infinity.

[Delgadino, Gvalani, Pavliotis, and Smith, Theorem 3.3 and Conjecture 1](https://doi.org/10.1007/s00220-023-04659-z)
obtained an upper bound and conjectured that the particle constant
converges to the scalar dissipation constant. In the torus setting above,
the conjectured formula holds for symmetric observables. The cosine
interaction shows why it can fail for unrestricted observables. We use
half the entropy dissipation rate as our log Sobolev constant.

## Scope and reproduction

This branch contains the proof modules needed for the four declarations
above, adapted from the [original Lean development](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/a2ab45e31ebb916d45b05d9903d8564d8fa28325/projects/sharp-mean-field-lsi/lean)
to Lean's module system. The four declarations are the scope of this
comparison. The original development and the manuscript contain additional
results, including positivity and finite-particle estimates.

[Challenge.lean](Challenge.lean) imports only Mathlib and gives the definitions
and four statements in the namespace `SharpMeanFieldLSIChallenge`.
Its `sorry` placeholders are intentional. [Solution.lean](Solution.lean)
imports the proof modules and proves the corresponding statements in a
separate environment. [comparator.json](comparator.json) selects all four
theorems and allows only `propext`, `Classical.choice`, and `Quot.sound`.

With the pinned Lean toolchain, dependencies, and Comparator installed,
run the following from the repository root.

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

See [formalization.yaml](formalization.yaml) for authorship, sources,
automation, and review status, and [the third-party notices](THIRD_PARTY_NOTICES.md)
for the libraries distributed with the proofs.
