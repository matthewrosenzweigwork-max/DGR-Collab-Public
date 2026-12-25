# The mean-field limit of the log Sobolev constant

[![Palomar registration for the mean-field limit of the log Sobolev constant](https://data.palomar-registry.org/badges/PALOMAR-2026-12-24-000017.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000017&version=1)

Matias G. Delgadino, Rishabh S. Gvalani, and Matthew Rosenzweig

**[arXiv:2612.41399](https://arxiv.org/abs/2612.41399)**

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

We set $\operatorname{Ent}_P(u)=0$ if $u=0$ $P$-almost everywhere.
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

For either class of observables, let $r$ be strictly between zero and the
corresponding limit. For all sufficiently large $N$, every $f$ in that class
satisfies

$$
\operatorname{Ent}_{P_N}(f^2)\leq\frac2r\mathcal E_N(f),\qquad
\mathcal E_N(f)=\int\sum_{i=1}^N|\nabla_{x_i}f|^2\,dP_N.
$$

In particular, $r_{\mathrm{ms}}>0$ if and only if $r_\ast>0$.

## How the limiting quotients arise

For each finite family as above, there are product measures $\nu_N$ with
smooth, strictly positive factors such that

$$
\frac1N\mathsf H(\nu_N\mid P_N)\longrightarrow
\mathcal G_{\boldsymbol\theta}(\boldsymbol\rho),\qquad
\frac1N\mathsf I(\nu_N\mid P_N)\longrightarrow
\mathcal D_{\boldsymbol\theta}(\boldsymbol\rho).
$$

Here $\mathsf I(\nu_N\mid P_N)=4\mathcal E_N(\sqrt{d\nu_N/dP_N})$.
The factors can be taken identical when $q=1$. The construction also
covers families for which the limiting free energy equals its minimum.
Restricting either infimum to smooth, strictly positive densities leaves
its value unchanged.

The two terms in each quotient admit the decompositions

$$
\begin{aligned}
\mathcal G_{\boldsymbol\theta}(\boldsymbol\rho)
&=\mathcal G(\bar\rho)+\sum_s\theta_s\mathsf H(\rho^{(s)}m\mid\bar\rho m),\\
\mathcal D_{\boldsymbol\theta}(\boldsymbol\rho)
&=\mathcal D(\bar\rho)+\sum_s\theta_s\mathsf I(\rho^{(s)}m\mid\bar\rho m).
\end{aligned}
$$

For the second identity, the relative Fisher information is the integral
against $m$ of
$|2\nabla\sqrt{\rho^{(s)}}-2\sqrt{\rho^{(s)}}\,\nabla\sqrt{\bar\rho}/\sqrt{\bar\rho}|^2$,
where the ratio is set to zero on $\{\bar\rho=0\}$.

## The minimiser and the one-particle constant

Every minimiser $\mu=p\,m$ has density proportional to
$\exp(-V-W\ast p)$. These densities are uniformly Lipschitz, bounded above,
bounded away from zero, and sequentially compact in $W^{1,\infty}$.

Suppose $r_\ast>0$. The minimiser is unique. For $h\in L^2_0(\mu)$,
let $Th$ be $x\mapsto\int W(x,y)h(y)\,d\mu(y)$ minus its $\mu$-mean.
For bounded $h$, the second variation along $(1+th)\mu$ at $t=0$ is
$\langle h,(I+T)h\rangle_{L^2(\mu)}$. There are $\sigma>0$ and
$0<c\leq 1$ such that

$$
\langle h,(I+T)h\rangle_{L^2(\mu)}\geq\sigma\|h\|_{L^2(\mu)}^2,\qquad
\mathcal F(\nu)-\mathcal F_\ast\geq c\,\mathsf H(\nu\mid\mu)
$$

for every $h\in L^2_0(\mu)$ and every $\nu$ of finite entropy.

Let $a$ be the log Sobolev constant of $\mu$ and
$B=\|\nabla_1W\|_{L^\infty}$. Restricting the multispecies infimum to
$\bar\rho m=\mu$ gives exactly $a$. In general,

$$
\left[\frac1{r_\ast}+\frac2a\left(1+\frac{B^2}{c\,r_\ast}\right)\right]^{-1}
\leq r_{\mathrm{ms}}\leq a.
$$

## Sharp defective inequalities and bounded observables

For either class and every positive $r$ strictly below its limit, there is
a constant $C_r$ independent of $N$ such that

$$
\operatorname{Ent}_{P_N}(f^2)
\leq\frac2r\mathcal E_N(f)+C_r\int f^2\,dP_N,\qquad N\geq1.
$$

Conversely, if $2r\mathsf H(\nu\mid P_N)\leq\mathsf I(\nu\mid P_N)+C$
holds uniformly in $N$ for symmetric probability measures, then $r\leq r_\ast$.
If it holds for arbitrary probability measures, then $r\leq r_{\mathrm{ms}}$.
The latter constant is the supremum of the admissible nonnegative rates.

For $r_\ast>0$, let $\lambda_1,\lambda_2,\ldots$ be the positive
eigenvalues of the Dirichlet form of $\mu$, in increasing order with
multiplicity. In the corresponding orthonormal basis write $C=(I+T)^{-1}$ and

$$
\lambda_G=\inf_{v\ne0}\frac{\sum_{j\geq1}\lambda_jv_j^2}
{\langle v,Cv\rangle_{\ell^2}},\qquad
b=\min\{a,\lambda_G\},
$$

where the infimum is over square-summable sequences of finite energy.
For uniformly bounded observables of uniformly bounded energy,

$$
\frac{\lambda_G}{2}\operatorname{Ent}_{P_N}(f^2)\leq\mathcal E_N(f)+o(1)
$$

in the symmetric class. The corresponding unrestricted estimate holds
with $b$ in place of $\lambda_G$. The symmetric Poincaré constants converge
to $\lambda_G\geq r_\ast$, and the unrestricted ones have lower limit at
least $b$.

## When do the limits agree?

The decompositions above give a necessary and sufficient condition.
For every admissible family one must have

$$
\mathcal D(\bar\rho)-2r_\ast\mathcal G(\bar\rho)
+\sum_s\theta_s\left[
\mathsf I(\rho^{(s)}m\mid\bar\rho m)
-2r_\ast\mathsf H(\rho^{(s)}m\mid\bar\rho m)\right]\geq0.
$$

All the terms are finite, and it suffices to check smooth, strictly positive
densities. If $r_\ast>0$, agreement requires $r_\ast\leq a$. A smooth,
strictly positive scalar optimiser $\rho$ with
$\lambda_{\mathrm P}(\rho m)<r_\ast$ forces strict separation. Here

$$
\lambda_{\mathrm P}(\nu)=
\inf_{\substack{h\in H^1(\nu)\\ \operatorname{Var}_\nu(h)>0}}
\frac{\int|\nabla h|^2\,d\nu}{\operatorname{Var}_\nu(h)}.
$$

For $r_\ast>0$, consider $\rho^{(s)}=p(1+th_s)$ with Lipschitz
$h_s\in L^2_0(\mu)$ and write $\bar h=\sum_s\theta_s h_s$.
As $t\to0$,

$$
\begin{aligned}
\frac{2\mathcal G_{\boldsymbol\theta}(\boldsymbol\rho)}{t^2}
&\longrightarrow \langle\bar h,(I+T)\bar h\rangle_{L^2(\mu)}
+\sum_s\theta_s\|h_s-\bar h\|_{L^2(\mu)}^2,\\
\frac{\mathcal D_{\boldsymbol\theta}(\boldsymbol\rho)}{t^2}
&\longrightarrow \|\nabla((I+T)\bar h)\|_{L^2(\mu)}^2
+\sum_s\theta_s\|\nabla(h_s-\bar h)\|_{L^2(\mu)}^2.
\end{aligned}
$$

The infimum of the second limiting form divided by the first, over
families with positive denominator, is $\min\{\lambda_G,\lambda_1\}$.

## Examples

For $W=0$, $r_N^{\mathrm{all}}=r_{\mathrm{ms}}=r_\ast=a$ for every $N\geq1$.
If $V=0$ and $W(x,y)=G(x-y)-G(0)$ for a smooth, even, real function $G$
with nonnegative Fourier coefficients at every nonzero frequency, then
$r_{\mathrm{ms}}=4\pi^2$ in every dimension.

### Strict separation on the circle

Take $d=1$, $V=0$, and $W(x,y)=\kappa(\cos(2\pi(x-y))-1)$.
For **every** $\kappa>0$, the two limits satisfy

$$
\lim_{N\to\infty}r_N^{\mathrm{all}}=r_{\mathrm{ms}}=4\pi^2
<r_\ast=\lim_{N\to\infty}r_N^{\mathrm{sym}}
\leq4\pi^2\min\{1+\kappa/2,4\}.
$$

At $\kappa=1$ there is a smooth, strictly positive probability density
$\rho$ such that

$$
\mathcal G(\rho)>0,\qquad \mathcal D(\rho)=2r_\ast\mathcal G(\rho),
\qquad \lambda_{\mathrm P}(\rho m)<r_\ast.
$$

The regularity result used here concerns nonnegative, $L^2$-normalised
weak solutions in $H^1$ of $f''=f(B-\ell\log f)$ on the circle, with
$0\log0=0$. For continuous $B$ and $\ell\geq0$, every such solution has
a strictly positive $C^2$ representative, which is smooth if $B$ is smooth.

### Finite-particle bounds for the cosine interaction

Write $a_0=4\pi^2$ and let $\lambda_N$ be the unrestricted Poincaré
constant of $P_N$. For every $\kappa>0$ and $N\geq1$,

$$
\begin{aligned}
\operatorname{Ent}_{P_N}(f^2)
&\leq\frac2{a_0}\mathcal E_N(f)+\kappa\int f^2\,dP_N,\\
\lambda_N&\geq a_0\max\{e^{-\kappa N/2},e^{-2\kappa}-\kappa/N\},\\
a_0\geq r_N^{\mathrm{all}}&\geq
\max\left\{
\frac{2a_0\lambda_N}{4\lambda_N+(2\kappa+8)a_0},
\frac{2a_0\lambda_N}{2\lambda_N+(\kappa+2)a_0}
\right\}.
\end{aligned}
$$

In particular, $\inf_{N\geq1}r_N^{\mathrm{all}}>0$ and
$\inf_{N\geq1}\lambda_N\geq a_0\min\{e^{-2\kappa}/2,e^{-\kappa^2 e^{2\kappa}}\}$.
For $N\geq 2\kappa e^{2\kappa}$ the estimates give

$$
\lambda_N\geq\frac{a_0e^{-2\kappa}}2,\qquad
r_N^{\mathrm{all}}\geq\max\left\{
\frac{a_0}{2+(2\kappa+8)e^{2\kappa}},
\frac{a_0}{1+(\kappa+2)e^{2\kappa}}
\right\}.
$$

For $\kappa\geq2$ and $N\geq2$, no real diagonal matrix $D$ satisfies
$0<(\kappa/N)\mathbf1\mathbf1^\top+D<2I$ in the positive definite order.

### Inverse temperature

For $\beta>0$, the free energy and dissipation at $(\beta V,\beta W)$
are $\beta\mathcal F_{\mathrm{phys}}$ and $\beta^2\mathcal D_{\mathrm{phys}}$,
respectively, where the physical convention uses diffusion coefficient
$\beta^{-1}$. For the Gibbs measure with these rescaled potentials, the
infima of $\beta^{-1}\mathsf I(\nu\mid P_N)/\mathsf H(\nu\mid P_N)$ over
all and over symmetric probability measures with positive, finite relative
entropy are $2r_N^{\mathrm{all}}/\beta$ and $2r_N^{\mathrm{sym}}/\beta$,
respectively. The physical scalar dissipation-to-gap infimum is
$2r_\ast/\beta$. All three constants on the right use the rescaled potentials.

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

## Correspondence with the manuscript

The statements above follow the manuscript of 17 December 2026.
The 47 statements in
[Challenge.lean](Challenge.lean) are grouped by topic in manuscript order.
[Solution.lean](Solution.lean) imports their proofs. The following results
also have Lean proofs in this branch. They are included in the build
without separate entries in the list of 47.

| Manuscript | Supporting Lean proofs |
| --- | --- |
| Proposition 6.1 | [Joint convergence, moments, and the lower bound on the energy along one subsequence for every Lipschitz composition](SharpSymmetricLSI/ManuscriptComparison.lean#L231) |
| Proposition 6.2 | [Joint replacement with retained labels and the estimate for smooth functions](FullLabeledLSI/Statements/S26_Lemma_7_1.lean#L40) |
| Section 7.1 | [A Poisson interaction on the circle with $0<r_{\mathrm{ms}}=r_\ast<\lambda_G$](FullLabeledLSI/Examples/E01h9_Final.lean#L20) |
| Section 7.2 | [The cosine upper bound in dimensions $d\geq2$](SharpSymmetricLSI/Paper/CosineD7.lean#L226) |
| Appendix A | [The quantitative log Sobolev inequality on the circle](SharpSymmetricLSI/Statements/R10_Lemma_3_2.lean#L21) |
| Appendix B | [Scalar evolution and stability](SharpSymmetricLSI/Statements/R36_Lemma_A_1.lean#L68) and [measurability of the dissipation](SharpSymmetricLSI/Paper/R36Meas2.lean#L115) |

The motivation in Section 1.3 concerning particle dynamics and flows of
mixtures, and the proposed extension to Euclidean space in Remark 2.2,
are outside the comparison.

Several proofs differ from the manuscript.

* In Section 4, the manuscript obtains the entropy bound by decreasing the
  coefficient of entropy and applying the implicit function theorem.
  Lean uses finite-rank approximation of the centred kernel, entropy
  duality, the lower bound on the second variation, and compactness.
* In Section 5, the manuscript first bounds the modulated partition
  function using a Laplace estimate. Lean first proves an entropy bound
  for symmetric measures using the chain rule. Applying it to the tilted
  product measure gives the partition function bound. Averaging over
  permutations yields the unrestricted entropy comparison.
* In Section 6, the manuscript treats both classes by the same truncation
  argument. Lean also proves the symmetric limit directly by compactness
  of the fluctuations and the Gaussian inequalities. The separate
  [comparison proof](SharpSymmetricLSI/ManuscriptComparison.lean) includes
  joint convergence and the estimate for bounded symmetric observables.

## Reproducing the comparison

This branch adapts the [original Lean development](https://github.com/matthewrosenzweigwork-max/DGR-Collab-Public/tree/a2ab45e31ebb916d45b05d9903d8564d8fa28325/projects/sharp-mean-field-lsi/lean)
to Lean's module system. The additional proofs in this branch also cover
[product recovery](FullLabeledLSI/ManuscriptRecovery.lean), the
[symmetric converse](FullLabeledLSI/ManuscriptSharpness.lean), and the
[circle regularity lemma](FullLabeledLSI/ManuscriptRegularity.lean).

[Challenge.lean](Challenge.lean) imports only Mathlib. Its intentional
`sorry` placeholders specify the statements to be proved in the namespace
`SharpMeanFieldLSIChallenge`. [Solution.lean](Solution.lean) proves them
in a separate environment. [comparator.json](comparator.json) selects all
47 statements and permits only `propext`, `Classical.choice`, and `Quot.sound`.
Comparator checks the Lean statements and proofs. The correspondence
with the manuscript is a mathematical assessment.

With the pinned Lean toolchain, dependencies, and Comparator installed,
run the following from the repository root.

```sh
lake build Challenge Solution
lake comparator --config comparator.json
```

See [formalization.yaml](formalization.yaml) for the correspondence between
the statements and the manuscript, and [the third-party notices](THIRD_PARTY_NOTICES.md)
for the libraries distributed with the proofs.
