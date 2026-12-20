import Mathlib

/-!
# Sharp mean-field log Sobolev rates: independent challenge

This file imports only Mathlib. All mathematical definitions below are copied
from the distributed formalisation. The theorem statements retain its exact
hypotheses and domains. The only proof holes are the explicitly listed targets
at the end. No target conclusion is encoded as an assumed input.

The 38 targets cover the sharp symmetric and unrestricted limits, equilibrium
and coercivity, variational recovery, defective inequalities, Gaussian
compactness, joint replacement, bounded-observable comparison, and the principal comparison and
example results, including the existence of a smooth cosine quotient optimiser.
Internal technical lemmas are left in the existing library.

Check this file against the pinned Mathlib revision in lakefile.toml. The
matching Solution.lean is a separate environment: it imports the original
proofs instead of redeclaring these mathematical definitions. Do not import
Challenge into Solution.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## Definitions from `SharpSymmetricLSI/Infra/Torus.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ContDiff

namespace SharpLSI

/-- The unit flat torus `𝕋^d = ℝ^d/ℤ^d` (manuscript, Section 1.1). -/

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

/-- Particle configurations `X_N = (x_1, …, x_N) ∈ (𝕋^d)^N` (manuscript (1.1)). -/

abbrev Config (N d : ℕ) := Fin N → Torus d

/-- The Haar measure on `ℝ/ℤ` (total mass `1`) is a probability measure. -/

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The normalized Haar measure `m` on `𝕋^d` (manuscript, Section 1.1). -/

noncomputable abbrev haar (d : ℕ) : Measure (Torus d) := volume

/-- `(𝕋^d)^k` is a standard Borel space (instance search does not find this through the nested
`abbrev`s; needed for conditional distributions of particle blocks). -/

instance standardBorel_blocks (k d : ℕ) : StandardBorelSpace (Fin k → Torus d) := by
  have : StandardBorelSpace (Torus d) := inferInstance
  exact StandardBorelSpace.pi_countable

/-- The periodic lift (covering map) `ℝ^ι → 𝕋^ι`. -/

def liftT {ι : Type*} (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

/-- A configuration as a point of the single torus `𝕋^{N × d}`. -/

def flat {N d : ℕ} (X : Config N d) : UnitAddTorus (Fin N × Fin d) := fun p => X p.1 p.2

/-- Inverse of `flat`. -/

def unflat {N d : ℕ} (Y : UnitAddTorus (Fin N × Fin d)) : Config N d := fun i k => Y (i, k)

/-- A function on a torus is smooth if its periodic lift is `C^∞`. -/

def IsSmoothT {ι : Type*} [Fintype ι] (f : UnitAddTorus ι → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ liftT)

/-- Permutation invariance `f ∘ σ = f` for all `σ ∈ S_N`, with `S_N` acting by permuting the
coordinates (manuscript (1.8)). -/

def IsSymmetric {N d : ℕ} (f : Config N d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (X : Config N d), f (X ∘ σ) = f X

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Infra/WeakGrad.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ContDiff ENNReal

namespace SharpLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g` is a weak gradient of `f` on the torus `𝕋^ι` (tested on the periodic lift). -/

structure IsWeakGrad (f : UnitAddTorus ι → ℝ) (g : UnitAddTorus ι → ι → ℝ) : Prop where
  locInt : LocallyIntegrable (f ∘ liftT)
  locInt_grad : ∀ k, LocallyIntegrable (fun x => g (liftT x) k)
  ibp : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k : ι,
    ∫ x, f (liftT x) * fderiv ℝ φ x (Pi.single k 1) = -∫ x, g (liftT x) k * φ x

/-- `f` has a weak gradient. -/

def HasWeakGrad (f : UnitAddTorus ι → ℝ) : Prop := ∃ g, IsWeakGrad f g

open Classical in

/-- A chosen weak gradient (`0` if none exists). -/

noncomputable def weakGrad (f : UnitAddTorus ι → ℝ) : UnitAddTorus ι → ι → ℝ :=
  if h : HasWeakGrad f then h.choose else 0

/-- Squared Euclidean norm `|v|² = ∑ₖ vₖ²`. -/

def sqNorm (v : ι → ℝ) : ℝ := ∑ k, v k ^ 2

/-- The weighted Sobolev space `H^1(P)` on the torus `𝕋^ι`. -/

def MemH1 (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : Prop :=
  HasWeakGrad f ∧ MemLp f 2 P ∧ MemLp (fun x => Real.sqrt (sqNorm (weakGrad f x))) 2 P

/-- The Dirichlet integral `∫ |∇f|² dP`, in `ℝ≥0∞`. -/

noncomputable def dirichlet (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (sqNorm (weakGrad f x)) ∂P

variable {N d : ℕ}

/-- `H^1(P)` on `(𝕋^d)^N`, through the identification with `𝕋^{N × d}`. -/

def MemH1C (P : Measure (Config N d)) (f : Config N d → ℝ) : Prop :=
  MemH1 (P.map flat) (f ∘ unflat)

/-- The weak partial gradient `∇_i f (X) ∈ ℝ^d` on `(𝕋^d)^N`: component `k` of `∇_i f`. -/

noncomputable def weakGradC (f : Config N d → ℝ) (X : Config N d) (i : Fin N) (k : Fin d) : ℝ :=
  weakGrad (f ∘ unflat) (flat X) (i, k)

/-- `∑ᵢ |∇ᵢ f (X)|²`, the squared full product gradient. -/

noncomputable def gradSqC (f : Config N d → ℝ) (X : Config N d) : ℝ :=
  ∑ i, ∑ k, weakGradC f X i k ^ 2

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Infra/Entropy.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory InformationTheory

open scoped ENNReal

namespace SharpLSI

section Ent

variable {α : Type*} [MeasurableSpace α]

open Classical in

/-- `Ent_P(u)` (manuscript (1.3)), in `ℝ≥0∞`. -/

noncomputable def ent (P : Measure α) (u : α → ℝ) : ℝ≥0∞ :=
  if Integrable u P then
    ∫⁻ x, ENNReal.ofReal ((∫ y, u y ∂P) * klFun (u x / ∫ y, u y ∂P)) ∂P
  else ⊤

/-- `Var_P(f)`, in `ℝ≥0∞`. -/

noncomputable abbrev var (P : Measure α) (f : α → ℝ) : ℝ≥0∞ := ProbabilityTheory.evariance f P

end Ent

section Fisher

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in

/-- Fisher information `I(ν|P) = 4 ∫ |∇√(dν/dP)|² dP` on a torus (manuscript (1.4)),
`⊤` unless `ν ≪ P` and `√(dν/dP) ∈ H^1(P)`. -/

noncomputable def fisherInfo (ν P : Measure (UnitAddTorus ι)) : ℝ≥0∞ :=
  if ν ≪ P ∧ MemH1 P (fun x => Real.sqrt (ν.rnDeriv P x).toReal) then
    4 * dirichlet P (fun x => Real.sqrt (ν.rnDeriv P x).toReal)
  else ⊤

/-- Fisher information on a configuration space `(𝕋^d)^N`. -/

noncomputable def fisherInfoC {N d : ℕ} (ν P : Measure (Config N d)) : ℝ≥0∞ :=
  fisherInfo (ν.map flat) (P.map flat)

end Fisher

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D02_Hypotheses.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ContDiff

namespace SharpLSI

/-- The second directional derivative `∂_ξ ∂_ξ φ (x)`. -/

noncomputable def secondDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (ξ : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ

/-- Hypotheses (1.2) with constants `K_V`, `K_W`. -/

structure Hyp {d : ℕ} (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (KV KW : ℝ) : Prop where
  KV_nonneg : 0 ≤ KV
  KW_nonneg : 0 ≤ KW
  continuous_V : Continuous V
  continuous_W : Continuous (Function.uncurry W)
  /-- `D²V ≥ -K_V I_d` in the sense of distributions on the whole torus. -/
  semiconvex_V : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x) → ∀ ξ : Fin d → ℝ,
      -KV * (∑ k, ξ k ^ 2) * ∫ x, φ x ≤ ∫ x, V (liftT x) * secondDirDeriv φ ξ x
  /-- `D²W ≥ -K_W I_{2d}` in the sense of distributions on the whole torus `𝕋^d × 𝕋^d`. -/
  semiconvex_W : ∀ φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ p, 0 ≤ φ p) → ∀ ξ : (Fin d → ℝ) × (Fin d → ℝ),
      -KW * (∑ k, ξ.1 k ^ 2 + ∑ k, ξ.2 k ^ 2) * ∫ p, φ p ≤
        ∫ p, W (liftT p.1) (liftT p.2) * secondDirDeriv φ ξ p
  symm : ∀ x y, W x y = W y x
  diag : ∀ x, W x x = 0

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D05_FreeEnergy.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory InformationTheory

namespace SharpLSI

variable {d : ℕ}

/-- `ρ(V) = ∫ V dρ`. -/

noncomputable def potE (V : Torus d → ℝ) (ρ : Measure (Torus d)) : ℝ := ∫ x, V x ∂ρ

/-- `W(ρ,η) = ∬ W(x,y) dρ(x) dη(y)`. -/

noncomputable def interE (W : Torus d → Torus d → ℝ) (ρ η : Measure (Torus d)) : ℝ :=
  ∫ y, ∫ x, W x y ∂ρ ∂η

/-- The mean-field free energy `F(ρ) = H(ρ|m) + ρ(V) + ½ W(ρ,ρ)` (manuscript (1.5)). -/

noncomputable def freeEnergy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  ((klDiv ρ (haar d) : ENNReal) : EReal) + ((potE V ρ + interE W ρ ρ / 2 : ℝ) : EReal)

/-- `F_* = inf_{𝒫(𝕋^d)} F` (a minimum by `exists_minimizer`). -/

noncomputable def Fstar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : EReal :=
  ⨅ ρ : ProbabilityMeasure (Torus d), freeEnergy V W ρ

/-- The free-energy gap `G(ρ) = F(ρ) - F_*` (manuscript (1.5)). -/

noncomputable def gap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  freeEnergy V W ρ - Fstar V W

/-- `μ` minimizes `F` over `𝒫(𝕋^d)`. -/

def IsMinimizer (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (μ : ProbabilityMeasure (Torus d)) : Prop :=
  freeEnergy V W μ = Fstar V W

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D06_Dissipation.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The measure `ρ m` with density `ρ` w.r.t. Haar measure. -/

noncomputable def densMeasure (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (haar d).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a density `ρ` (manuscript (1.6)). -/

noncomputable def convDens (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ y, W x y * ρ y ∂haar d

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a measure `ρ`. -/

noncomputable def convMeas (W : Torus d → Torus d → ℝ) (ρ : Measure (Torus d)) (x : Torus d) :
    ℝ :=
  ∫ y, W x y ∂ρ

open Classical in

/-- The dissipation `D(ρ)` (manuscript (1.6)), `⊤` unless `√ρ ∈ H^1(m)`. -/

noncomputable def dissipation (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D07_rStar.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The admissible densities of (1.7). -/

def Admissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂haar d = 1 ∧ MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
    0 < gap V W (densMeasure ρ)

/-- `r_*` (manuscript (1.7)). -/

noncomputable def rStar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ {ρ | Admissible V W ρ}, dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal)

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D08_Gibbs.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

namespace SharpLSI

variable {d : ℕ}

/-- The Hamiltonian `H_N` (manuscript (1.1)). -/

noncomputable def hamiltonian (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (X : Config N d) : ℝ :=
  ∑ i, V (X i) + 1 / (2 * (N : ℝ)) * ∑ i, ∑ j, W (X i) (X j)

/-- The partition function `Z_N = ∫ e^{-H_N} dm^{⊗N}`. -/

noncomputable def partitionFn (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ :=
  ∫ X : Config N d, Real.exp (-hamiltonian V W N X)

/-- The canonical Gibbs measure `P_N` (manuscript (1.1)). -/

noncomputable def gibbs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) :
    Measure (Config N d) :=
  (volume : Measure (Config N d)).withDensity
    (fun X => ENNReal.ofReal (Real.exp (-hamiltonian V W N X) / partitionFn V W N))

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D09_ParticleRates.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- `ℰ_N(f) = ∫ ∑ᵢ |∇ᵢ f|² dP_N` (manuscript (1.8)). -/

noncomputable def energy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (f : Config N d → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (gradSqC f X) ∂gibbs V W N

/-- `r_N^sym` (manuscript (1.8)). -/

noncomputable def rSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

/-- `r_N^all` (manuscript (3.2)): `r_N^sym` without the symmetry condition. -/

noncomputable def rAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

/-- `λ_N^sym` (manuscript (2.8)). -/

noncomputable def lamSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < var (gibbs V W N) f},
    energy V W N f / var (gibbs V W N) f

/-- `λ_N^all`: `λ_N^sym` without the symmetry condition (manuscript (3.24) for the cosine
model). -/

noncomputable def lamAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ 0 < var (gibbs V W N) f},
    energy V W N f / var (gibbs V W N) f

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D13_Equilibrium.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

namespace SharpLSI

variable {d : ℕ}

/-- `h ∈ L²_0(μ)`. -/

def MemL20 (μ : Measure (Torus d)) (h : Torus d → ℝ) : Prop :=
  MemLp h 2 μ ∧ ∫ x, h x ∂μ = 0

/-- `T h = P_{μ,0}[W*(μh)]` (manuscript (2.1)). -/

noncomputable def Top (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) (h : Torus d → ℝ)
    (x : Torus d) : ℝ :=
  (∫ y, W x y * h y ∂μ) - ∫ x', (∫ y, W x' y * h y ∂μ) ∂μ

/-- The quadratic form `⟨h, (I+T)h⟩_{L²(μ)}` of the second variation (manuscript (2.1)). -/

noncomputable def secondVar (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (h : Torus d → ℝ) : ℝ :=
  ∫ x, h x * (h x + Top W μ h x) ∂μ

/-- The centered kernel `K` (manuscript (4.14)). -/

noncomputable def centeredKernel (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (x y : Torus d) : ℝ :=
  W x y - convMeas W μ x - convMeas W μ y + interE W μ μ

/-- `J(ρ) = ½ K(ρ,ρ)` (manuscript (4.14)). -/

noncomputable def Jfun (W : Torus d → Torus d → ℝ) (μ ρ : Measure (Torus d)) : ℝ :=
  interE (centeredKernel W μ) ρ ρ / 2

/-- `U_N = N J(L_N) = (1/(2N)) ∑_{i,j} K(xᵢ,xⱼ)` (manuscript (4.15)). -/

noncomputable def Ucentered (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) (N : ℕ)
    (X : Config N d) : ℝ :=
  1 / (2 * (N : ℝ)) * ∑ i, ∑ j, centeredKernel W μ (X i) (X j)

/-- The centered partition function `K_N = ∫ e^{-U_N} dμ^{⊗N}` (manuscript (4.15)). -/

noncomputable def centeredPartition (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (N : ℕ) : ℝ :=
  ∫ X, Real.exp (-Ucentered W μ N X) ∂Measure.pi (fun _ : Fin N => μ)

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D16_GaussianLimit.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory ProbabilityTheory

namespace SharpLSI

variable {d : ℕ}

/-- `(e, lam)` is a reference eigenbasis of `-L_μ` in `L²(μ)` (manuscript (6.1)). -/

structure IsRefEigenbasis (μ : Measure (Torus d)) (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) :
    Prop where
  zero : e 0 = fun _ => 1
  memH1 : ∀ j, MemH1 μ (e j)
  orthonormal : ∀ i j, ∫ x, e i x * e j x ∂μ = if i = j then 1 else 0
  complete : ∀ f : Torus d → ℝ, MemLp f 2 μ → (∀ j, ∫ x, f x * e j x ∂μ = 0) → f =ᵐ[μ] 0
  eigen : ∀ j (φ : Torus d → ℝ), MemH1 μ φ →
    ∫ x, ∑ k, weakGrad (e j) x k * weakGrad φ x k ∂μ = lam j * ∫ x, e j x * φ x ∂μ
  mono : Monotone lam

/-- `λ_{n+1}` (shift to the manuscript's indexing `j ≥ 1`). -/

def lamShift (lam : ℕ → ℝ) (n : ℕ) : ℝ := lam (n + 1)

/-- The matrix `T_{i+1,j+1}` of `T` in the reference basis (manuscript (6.2)). -/

noncomputable def Tmat (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (e : ℕ → Torus d → ℝ) (i j : ℕ) : ℝ :=
  ∫ x, ∫ y, centeredKernel W μ x y * e (i + 1) x * e (j + 1) y ∂μ ∂μ

/-- `C = (I+T)^{-1}` as an infinite matrix (manuscript (6.11)). -/

def IsInverseOfIPlus (T C : ℕ → ℕ → ℝ) : Prop :=
  ∀ j, Summable (fun k => C k j ^ 2) ∧
    ∀ i, Summable (fun k => |((if i = k then 1 else 0) + T i k) * C k j|) ∧
      ∑' k, ((if i = k then 1 else 0) + T i k) * C k j = if i = j then 1 else 0

/-- `γ` is a centered Gaussian probability on `ℝ^ℕ` with covariance `C`. -/

def IsCenteredGaussianCov (γ : Measure (ℕ → ℝ)) (C : ℕ → ℕ → ℝ) : Prop :=
  IsProbabilityMeasure γ ∧ ∀ (s : Finset ℕ) (v : ℕ → ℝ),
    γ.map (fun z => ∑ i ∈ s, v i * z i) =
      gaussianReal 0 (∑ i ∈ s, ∑ j ∈ s, v i * C i j * v j).toNNReal

/-- `Z_{N,n+1} = N^{-1/2} ∑_l e_{n+1}(X_l)` (manuscript (6.5); Lean index `n` ↔ `j = n+1`). -/

noncomputable def fluct (e : ℕ → Torus d → ℝ) (N : ℕ) (n : ℕ) (X : Config N d) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ l, e (n + 1) (X l)

/-- The product standard Gaussian `γ` on `ℝ^ℕ` (manuscript, after (6.5)). -/

noncomputable def gammaRef : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

/-- `Q` is the centered second Gaussian chaos `Q_T` of the Hilbert–Schmidt matrix `T` under `γ`
(manuscript (6.8)): the `L²(γ)` limit of `∑_{i,j<n} T_{ij}(z_i z_j - δ_{ij})`. This is the
coordinate-truncation characterization; it is independent of the orthonormal representation. -/

def IsSecondChaos (T : ℕ → ℕ → ℝ) (Q : (ℕ → ℝ) → ℝ) : Prop :=
  MemLp Q 2 gammaRef ∧
  Filter.Tendsto (fun n => eLpNorm (fun z => (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      T i j * (z i * z j - if i = j then 1 else 0)) - Q z) 2 gammaRef) Filter.atTop (nhds 0)

/-- `d_K = ∫ K(x,x) dμ(x)` (manuscript (6.9)). -/

noncomputable def diagMean (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) : ℝ :=
  ∫ x, centeredKernel W μ x x ∂μ

/-- `U_∞ = ½ Q_T + ½ d_K` (manuscript (6.9)). -/

noncomputable def Uinf (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (Q : (ℕ → ℝ) → ℝ) (z : ℕ → ℝ) : ℝ :=
  Q z / 2 + diagMean W μ / 2

/-- `K_∞ = ∫ e^{-U_∞} dγ` (manuscript (6.10)). -/

noncomputable def Kinf (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (Q : (ℕ → ℝ) → ℝ) : ℝ :=
  ∫ z, Real.exp (-Uinf W μ Q z) ∂gammaRef

/-- `γ_∞ = p_∞ γ`, `p_∞ = K_∞^{-1} e^{-U_∞}` (manuscript (6.10)). -/

noncomputable def gammaInfOf (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (Q : (ℕ → ℝ) → ℝ) : Measure (ℕ → ℝ) :=
  gammaRef.withDensity (fun z => ENNReal.ofReal (Real.exp (-Uinf W μ Q z) / Kinf W μ Q))

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D18_GaussianForm.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ContDiff ENNReal

namespace SharpLSI

/-- A compactly supported smooth cylindrical function on `ℝ^ℕ`. -/

structure Cyl where
  J : ℕ
  φ : (Fin J → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ

namespace Cyl

/-- Evaluation `z ↦ φ(z_0, …, z_{J-1})`. -/

def eval (c : Cyl) (z : ℕ → ℝ) : ℝ := c.φ (fun i => z i)

/-- The pre-closure Gaussian form (manuscript (8.1)) on a cylindrical function. -/

noncomputable def form (lam' : ℕ → ℝ) (γ : Measure (ℕ → ℝ)) (c : Cyl) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal
    (∑ i : Fin c.J, lam' i * (fderiv ℝ c.φ (fun j => z j) (Pi.single i 1)) ^ 2) ∂γ

end Cyl

/-- `ℰ_∞`, the closure of (8.1) in `L²(γ)`, as its lower-semicontinuous relaxation. -/

noncomputable def gaussForm (lam' : ℕ → ℝ) (γ : Measure (ℕ → ℝ)) (f : (ℕ → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ (u : ℕ → Cyl) (_ : Tendsto (fun n => eLpNorm (fun z => (u n).eval z - f z) 2 γ) atTop
      (𝓝 0)),
    liminf (fun n => (u n).form lam' γ) atTop

/-- `λ_G` (manuscript (8.9)): infimum of `⟨v,Λv⟩/⟨v,Cv⟩` over nonzero `v ∈ ℓ²` with
`∑ λ_j v_j² < ∞`. -/

noncomputable def lamG (lam' : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ v ∈ {v : ℕ → ℝ | Summable (fun i => v i ^ 2) ∧ Summable (fun i => lam' i * v i ^ 2) ∧
      v ≠ 0},
    ENNReal.ofReal (∑' i, lam' i * v i ^ 2) / ENNReal.ofReal (∑' i, v i * ∑' j, C i j * v j)

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Infra/Classical.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ContDiff ComplexConjugate

namespace SharpLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier coefficient `f̂(k) = ∫ f · conj(e_k) dm^{⊗ι}`. -/

noncomputable def fourierCoeffT (f : UnitAddTorus ι → ℝ) (k : ι → ℤ) : ℂ :=
  ∫ y, (f y : ℂ) * conj (UnitAddTorus.mFourier k y)

variable {N d : ℕ}

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Infra/Heat.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped Real ENNReal

namespace SharpLSI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `W^{1,∞}` distance `‖f-g‖_∞ + ‖∇(f-g)‖_∞` (w.r.t. Haar measure). -/

noncomputable def w1infDist (f g : UnitAddTorus ι → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => f x - g x) ⊤ volume +
    eLpNorm (fun x => Real.sqrt (sqNorm (weakGrad (fun y => f y - g y) x))) ⊤ volume

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Defs/D12_Cosine.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped Real

namespace SharpLSI

/-- `a = 4π²`, the first positive eigenvalue of `-∂²` on the unit circle. -/

noncomputable def aCos : ℝ := 4 * π ^ 2

/-- `e^{2πix}` on `𝕋`. -/

noncomputable def expT (x : Torus 1) : ℂ := fourier 1 (x 0)

/-- `g(x) = cos(2πx)`. -/

noncomputable def gCos (x : Torus 1) : ℝ := (expT x).re

/-- `V = 0`. -/

def cosV : Torus 1 → ℝ := fun _ => 0

/-- `W_κ(x,y) = κ(cos(2π(x-y)) - 1)` (manuscript (3.1)). -/

noncomputable def cosW (κ : ℝ) (x y : Torus 1) : ℝ := κ * (gCos (x - y) - 1)

/-- `Q(ρ) = |∫ e^{2πix} ρ(x) dm(x)|²` for a density `ρ` (manuscript (3.3)). -/

noncomputable def firstMode (ρ : Torus 1 → ℝ) : ℝ :=
  Complex.normSq (∫ x, expT x * (ρ x : ℂ) ∂haar 1)

end SharpLSI


end

/-! ## Definitions from `FullLabeledLSI/Defs/F01_Species.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory InformationTheory

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- A finite family of prescribed groups of labels: `q` groups, fractions `θ`, densities `ρ`
(manuscript, Section 1.2). -/

structure Family (d : ℕ) where
  /-- The number of groups. -/
  q : ℕ
  /-- The fractions `θₐ`. -/
  θ : Fin q → ℝ
  /-- The one-particle densities `ρₐ` with respect to Haar measure. -/
  ρ : Fin q → Torus d → ℝ

/-- The average density `ρ̄ = ∑ₐ θₐ ρₐ` (manuscript (1.10)). -/

noncomputable def Family.bar (F : Family d) (x : Torus d) : ℝ :=
  ∑ a, F.θ a * F.ρ a x

/-- An admissible finite family (manuscript, after (1.13)): positive fractions summing to one,
probability densities `ρₐ` with `√ρₐ ∈ H^1(m)`. -/

def Family.Admissible (F : Family d) : Prop :=
  (∀ a, 0 < F.θ a) ∧ ∑ a, F.θ a = 1 ∧
    ∀ a, (∀ x, 0 ≤ F.ρ a x) ∧ ∫ x, F.ρ a x ∂haar d = 1 ∧
      MemH1 (haar d) (fun x => Real.sqrt (F.ρ a x))

/-- The multi-species free-energy gap `G_θ(ρ)` (manuscript (1.11)). -/

noncomputable def msGap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : EReal :=
  ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (haar d) : ℝ≥0∞) : EReal) +
    ((potE V (densMeasure F.bar) +
        interE W (densMeasure F.bar) (densMeasure F.bar) / 2 : ℝ) : EReal) - Fstar V W

open Classical in

/-- One species term of (1.12): `∫ |2∇√ρₐ + √ρₐ ∇(V + W*ρ̄)|² dm`, `⊤` unless `√ρₐ ∈ H^1(m)`
and `V + W*ρ̄` has a weak gradient (the convention of `dissipation`). -/

noncomputable def speciesDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρa ρbar : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρa x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρbar x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρa y)) x k +
      Real.sqrt (ρa x) * weakGrad (fun y => V y + convDens W ρbar y) x k) ^ 2) ∂haar d
  else ⊤

/-- The multi-species dissipation `D_θ(ρ)` (manuscript (1.12)). -/

noncomputable def msDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) :
    ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal (F.θ a) * speciesDiss V W (F.ρ a) F.bar

/-- The admissible families of (1.13): admissible with positive gap. -/

def MsAdmissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : Prop :=
  F.Admissible ∧ 0 < msGap V W F

/-- `r_ms` (manuscript (1.13)). -/

noncomputable def rMs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ F ∈ {F : Family d | MsAdmissible V W F},
    msDiss V W F / (2 * (msGap V W F).toENNReal)

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Defs/F02_Constants.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- `r_LS(μ)`, the one-particle logarithmic Sobolev constant (rate normalization). -/

noncomputable def rLS (μ : Measure (Torus d)) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Torus d → ℝ | MemH1 μ f ∧ 0 < ent μ (fun x => f x ^ 2)},
    2 * dirichlet μ f / ent μ (fun x => f x ^ 2)

/-- The ordinary Poincaré constant of a probability `ρ` on `𝕋^d`. -/

noncomputable def poincareConst (ρ : Measure (Torus d)) : ℝ≥0∞ :=
  ⨅ h ∈ {h : Torus d → ℝ | MemH1 ρ h ∧ 0 < var ρ h}, dirichlet ρ h / var ρ h

/-- `b = min{r_LS(μ), λ_G}` (manuscript (1.21)) for a reference eigenbasis with eigenvalues `lam`
and a covariance `C = (I+T)^{-1}`. -/

noncomputable def bRate (μ : Measure (Torus d)) (lam : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  min (rLS μ) (lamG (lamShift lam) C)

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Defs/F03_RelFisher.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

open Classical in

/-- The score `2∇√ρ/√ρ` of a density `ρ` on `{ρ > 0}`, `0` elsewhere. -/

noncomputable def score (ρ : Torus d → ℝ) (x : Torus d) (k : Fin d) : ℝ :=
  if 0 < ρ x then 2 * weakGrad (fun y => Real.sqrt (ρ y)) x k / Real.sqrt (ρ x) else 0

open Classical in

/-- `I(ρa|ρb)` in the weighted-score form of Section 3.1. -/

noncomputable def relFisher (ρa ρb : Torus d → ℝ) : ℝ≥0∞ :=
  if densMeasure ρa ≪ densMeasure ρb ∧ MemH1 (haar d) (fun x => Real.sqrt (ρa x)) ∧
      MemH1 (haar d) (fun x => Real.sqrt (ρb x)) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρa y)) x k -
      Real.sqrt (ρa x) * score ρb x k) ^ 2) ∂haar d
  else ⊤

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Defs/F06_Hybrid.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- The polynomial (7.1) with coefficient array `c`. -/

noncomputable def polyEval (e : ℕ → Torus d → ℝ) {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ)
    (X : Config N d) : ℝ :=
  ∑ j, c j * ∏ i, e (j i) (X i)

/-- The coefficients are supported on multi-indices with `∑ᵢ λ_{jᵢ} ≤ L` (7.1). -/

def SpectralCoeff (lam : ℕ → ℝ) (L : ℝ) {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ) : Prop :=
  ∀ j, c j ≠ 0 → ∑ i, lam (j i) ≤ L

/-- The influence `Inf_i = ∑_{j : jᵢ ≠ 0} c_j²` (7.4). -/

noncomputable def infl {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N → Fin (J + 1) => j i ≠ 0), c j ^ 2

/-- The retained labels `B_N = {i : Inf_i > δ}` (7.6). -/

noncomputable def retained {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ) (δ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => δ < infl c i)

/-- `n = N - |B_N|`, the number of replaced labels. -/

noncomputable def lowCount {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ) (δ : ℝ) : ℕ :=
  N - (retained c δ).card

/-- The hybrid reference probability (7.7), realized on `Config N d × (Fin N → Fin J → ℝ)`. -/

noncomputable def hybMeasure (μ : Measure (Torus d)) (N J : ℕ) :
    Measure (Config N d × (Fin N → Fin J → ℝ)) :=
  (Measure.pi fun _ : Fin N => μ).prod
    (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin J => ProbabilityTheory.gaussianReal 0 1)

/-- One factor of `F̃_N`: `e_m(Xᵢ)` on retained labels; `1` for `m = 0` and `y_{i,m}` for `m ≥ 1`
on replaced labels. -/

noncomputable def hybFactor (e : ℕ → Torus d → ℝ) {N J : ℕ} (B : Finset (Fin N)) (i : Fin N)
    (m : Fin (J + 1)) (ω : Config N d × (Fin N → Fin J → ℝ)) : ℝ :=
  if i ∈ B then e m (ω.1 i)
  else if h : (m : ℕ) = 0 then 1 else ω.2 i ⟨(m : ℕ) - 1, by omega⟩

/-- `F̃_N`, the polynomial (7.1) evaluated on the hybrid space (Section 7.1). -/

noncomputable def hybEval (e : ℕ → Torus d → ℝ) {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ)
    (δ : ℝ) (ω : Config N d × (Fin N → Fin J → ℝ)) : ℝ :=
  ∑ j, c j * ∏ i, hybFactor e (retained c δ) i (j i) ω

/-- `Z^low_{N,m+1} = n^{-1/2} ∑_{i ∉ B_N} e_{m+1}(Xᵢ)` (7.10). -/

noncomputable def Zlow (e : ℕ → Torus d → ℝ) {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ)
    (δ : ℝ) (X : Config N d) (m : Fin J) : ℝ :=
  (Real.sqrt (lowCount c δ))⁻¹ * ∑ i ∈ (retained c δ)ᶜ, e ((m : ℕ) + 1) (X i)

/-- `G_{N,m+1} = n^{-1/2} ∑_{i ∉ B_N} y_{i,m+1}`, the replacement of `Z^low` (Section 7.3). -/

noncomputable def Glow {N J : ℕ} (c : (Fin N → Fin (J + 1)) → ℝ) (δ : ℝ)
    (ω : Config N d × (Fin N → Fin J → ℝ)) (m : Fin J) : ℝ :=
  (Real.sqrt (lowCount c δ))⁻¹ * ∑ i ∈ (retained c δ)ᶜ, ω.2 i m

end SharpLSI.FL


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R06_Upper_Bound.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology InformationTheory

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- `∇₁W(x,y)`: the weak gradient of `(x,y) ↦ W(x,y)` on `(𝕋^d)²` in the first variable. -/

noncomputable def grad1W (W : Torus d → Torus d → ℝ) (x y : Torus d) (k : Fin d) : ℝ :=
  weakGradC (fun X : Config 2 d => W (X 0) (X 1)) ![x, y] 0 k

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R13_Lemma_4_1.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

namespace SharpLSI

variable {d : ℕ}

/-- The Euler–Lagrange density `e^{-V-W*μ}/∫ e^{-V-W*μ} dm` (manuscript (4.1)). -/

noncomputable def elDensity (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (x : Torus d) : ℝ :=
  Real.exp (-V x - convMeas W μ x) / ∫ y, Real.exp (-V y - convMeas W μ y) ∂haar d

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R02_Prop_2_1.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology InformationTheory

namespace SharpLSI

variable {d : ℕ}

/-- `μ` has a strictly positive Lipschitz density `p` w.r.t. Haar measure. -/

def HasPosLipDensity (μ : ProbabilityMeasure (Torus d)) (p : Torus d → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ (∃ L, LipschitzWith L p) ∧ (μ : Measure (Torus d)) = densMeasure p

/-- The conclusion of Proposition 2.1. -/

def EquilibriumConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  (∃! μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧
  ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
    ∃ p : Torus d → ℝ, HasPosLipDensity μ p ∧
      -- second variation in the coordinate `ρ = μ(1+h)` is `⟨h,(I+T)h⟩`
      (∀ h : Torus d → ℝ, Measurable h → (∃ B, ∀ x, |h x| ≤ B) → ∫ x, h x ∂(μ : Measure (Torus d)) = 0 →
        Tendsto (fun t : ℝ => (gap V W (densMeasure (fun x => p x * (1 + t * h x)))).toReal / t ^ 2)
          (𝓝[≠] 0) (𝓝 (secondVar W μ h / 2))) ∧
      ∃ σ : ℝ, 0 < σ ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
        (∀ h, MemL20 μ h → σ * ∫ x, h x ^ 2 ∂(μ : Measure (Torus d)) ≤ secondVar W μ h) ∧
        ∀ ρ : ProbabilityMeasure (Torus d), klDiv (ρ : Measure (Torus d)) (haar d) ≠ ⊤ →
          (c : EReal) * ((klDiv (ρ : Measure (Torus d)) (μ : Measure (Torus d)) : ENNReal) : EReal) ≤
            gap V W ρ

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R01_Theorem_1_1.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The finite-`N` conclusion (1.10) of Theorem 1.1. -/

def FiniteNConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
    ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f → IsSymmetric f →
        ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R03_Prop_2_2.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- The conclusion of Proposition 2.2. -/

def DefectiveConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
    ∃ B : NNReal, ∀ N : ℕ, 1 ≤ N → ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f → IsSymmetric f →
        ent (gibbs V W N) (fun X => f X ^ 2) ≤
          ENNReal.ofReal (2 / r) * energy V W N f +
            (B : ℝ≥0∞) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs V W N

end SharpLSI


end

/-! ## Definitions from `SharpSymmetricLSI/Statements/R04_Prop_2_3.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ENNReal BoundedContinuousFunction

namespace SharpLSI

variable {d : ℕ}

/-- The compactness statement (2.5)–(2.7) of Proposition 2.3 for a given `γ_∞` and `ℰ_∞`. -/

def CompactnessProperty (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (γ : Measure (ℕ → ℝ))
    (EInf : ((ℕ → ℝ) → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (Ns : ℕ → ℕ), Tendsto Ns atTop atTop → ∀ f : (k : ℕ) → Config (Ns k) d → ℝ,
    (∀ k, MemH1C (gibbs V W (Ns k)) (f k) ∧ IsSymmetric (f k)) →
    (∃ B : NNReal, ∀ k,
      (∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k)) + energy V W (Ns k) (f k) ≤ B) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : (ℕ → ℝ) → ℝ, MemLp F 2 γ ∧
      (∀ g : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ X, g (f (φ k) X) ∂gibbs V W (Ns (φ k))) atTop
        (𝓝 (∫ z, g (F z) ∂γ))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ k,
        ∫⁻ X in {X | M < f (φ k) X ^ 2}, ENNReal.ofReal (f (φ k) X ^ 2) ∂gibbs V W (Ns (φ k))
          ≤ ENNReal.ofReal ε) ∧
      Tendsto (fun k => ∫ X, f (φ k) X ∂gibbs V W (Ns (φ k))) atTop (𝓝 (∫ z, F z ∂γ)) ∧
      Tendsto (fun k => ∫ X, f (φ k) X ^ 2 ∂gibbs V W (Ns (φ k))) atTop
        (𝓝 (∫ z, F z ^ 2 ∂γ)) ∧
      EInf F ≤ liminf (fun k => energy V W (Ns (φ k)) (f (φ k))) atTop ∧
      ∀ χ : ℝ → ℝ, (∃ L, LipschitzWith L χ) →
        EInf (χ ∘ F) ≤ liminf (fun k => energy V W (Ns (φ k)) (χ ∘ f (φ k))) atTop

/-- The properties (2.4)–(2.8) asserted by Proposition 2.3 for given `γ_∞`, `ℰ_∞`, `λ_G`. -/

def GaussianInputProperties (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (γ : Measure (ℕ → ℝ)) (EInf : ((ℕ → ℝ) → ℝ) → ℝ≥0∞) (lG : ℝ≥0∞) : Prop :=
  rStar V W ≤ lG ∧
  (∀ f : (ℕ → ℝ) → ℝ, MemLp f 2 γ →
    ent γ (fun z => f z ^ 2) ≤ 2 / lG * EInf f ∧ var γ f ≤ EInf f / lG) ∧
  CompactnessProperty V W γ EInf ∧
  Tendsto (fun N => lamSym V W N) atTop (𝓝 lG)

/-- The conclusion of Proposition 2.3, about the concrete objects of Sections 6 and 8. -/

def CompactnessConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
    (∃ e lam, IsRefEigenbasis (μ : Measure (Torus d)) e lam) ∧
    ∀ e lam, IsRefEigenbasis (μ : Measure (Torus d)) e lam →
      (∃ C, IsInverseOfIPlus (Tmat W μ e) C) ∧
      ∀ C, IsInverseOfIPlus (Tmat W μ e) C →
        (∃ γ, IsCenteredGaussianCov γ C) ∧
        ∀ γ, IsCenteredGaussianCov γ C →
          GaussianInputProperties V W γ (gaussForm (lamShift lam) γ) (lamG (lamShift lam) C)

/-- Proposition 2.3 in the manuscript's existential wording: there exist a centered Gaussian
probability `γ_∞` on `ℝ^ℕ`, a form `ℰ_∞` (the closure of a gradient form (8.1) with weights
`λ_j > 0`), and `λ_G ≥ r_*` with properties (2.4)–(2.8). -/

def CompactnessExistsConclusion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∃ (C : ℕ → ℕ → ℝ) (γ : Measure (ℕ → ℝ)) (lam' : ℕ → ℝ),
    IsCenteredGaussianCov γ C ∧ (∀ j, 0 < lam' j) ∧
    GaussianInputProperties V W γ (gaussForm lam' γ) (lamG lam' C)

end SharpLSI


end

/-! ## Definitions from `FullLabeledLSI/Statements/S01_Theorem_1_1.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- The eventual inequality (1.15) for every rate below `r_ms`. -/

def FiniteNConclusionAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
    ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f →
        ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Statements/S03_Prop_2_2.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- The conclusion of Proposition 2.2. -/

def DefectiveConclusionAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
    ∃ B : NNReal, ∀ N : ℕ, 1 ≤ N → ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f →
        ent (gibbs V W N) (fun X => f X ^ 2) ≤
          ENNReal.ofReal (2 / r) * energy V W N f +
            (B : ℝ≥0∞) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs V W N

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Statements/S04_Prop_2_3.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- The bounded-observable comparison at rate `b` (2.4), along particle numbers `Ns k → ∞`. -/

def BoundedComparison (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ (Ns : ℕ → ℕ), Tendsto Ns atTop atTop → ∀ f : (k : ℕ) → Config (Ns k) d → ℝ,
    (∀ k, MemH1C (gibbs V W (Ns k)) (f k)) →
    (∃ B : NNReal, ∀ k, (∀ᵐ X ∂gibbs V W (Ns k), |f k X| ≤ B) ∧
      energy V W (Ns k) (f k) ≤ B) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      b / 2 * ent (gibbs V W (Ns k)) (fun X => f k X ^ 2) ≤
        energy V W (Ns k) (f k) + ENNReal.ofReal ε

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Statements/S12_Cor_8_1.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory InformationTheory Filter Topology

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- The criterion (8.2) for one family. -/

def AgreementCriterion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : Prop :=
  -((dissipation V W F.bar).toReal - 2 * (rStar V W).toReal * (gap V W (densMeasure F.bar)).toReal)
    ≤ ∑ a, F.θ a * ((relFisher (F.ρ a) F.bar).toReal -
      2 * (rStar V W).toReal * (klDiv (densMeasure (F.ρ a)) (densMeasure F.bar)).toReal)

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Statements/S14_Linearization.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace SharpLSI.FL

variable {d : ℕ}

/-- An admissible perturbation family for Section 8.3: `q` groups, fractions `θ`, perturbations `h`. -/

def IsLinFamily (μ : Measure (Torus d)) (q : ℕ) (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) :
    Prop :=
  (∀ a, 0 < θ a) ∧ ∑ a, θ a = 1 ∧
    ∀ a, (∃ L, LipschitzWith L (h a)) ∧ (∃ B, ∀ x, |h a x| ≤ B) ∧ ∫ x, h a x ∂μ = 0

/-- `h̄ = ∑ₐ θₐ hₐ`. -/

noncomputable def hBar {q : ℕ} (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) (x : Torus d) : ℝ :=
  ∑ a, θ a * h a x

/-- The family `ρₐ = p(1 + t hₐ)`. -/

noncomputable def linFamily (p : Torus d → ℝ) {q : ℕ} (θ : Fin q → ℝ)
    (h : Fin q → Torus d → ℝ) (t : ℝ) : Family d :=
  ⟨q, θ, fun a x => p x * (1 + t * h a x)⟩

/-- The quadratic form of (8.9). -/

noncomputable def linGapForm (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) {q : ℕ}
    (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) : ℝ :=
  secondVar W μ (hBar θ h) + ∑ a, θ a * ∫ x, (h a x - hBar θ h x) ^ 2 ∂μ

/-- The quadratic form of (8.10). -/

noncomputable def linDissForm (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) {q : ℕ}
    (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) : ℝ :=
  (dirichlet μ (fun x => hBar θ h x + Top W μ (hBar θ h) x)).toReal +
    ∑ a, θ a * (dirichlet μ (fun x => h a x - hBar θ h x)).toReal

end SharpLSI.FL


end

/-! ## Definitions from `FullLabeledLSI/Nonvacuity/Prop82/Model.lean` -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section

open MeasureTheory InformationTheory Filter Topology

open scoped ENNReal Real ContDiff

namespace SharpLSI.FL.Prop82

noncomputable abbrev mfRate : ENNReal := rStar cosV (cosW 1)

noncomputable def entropy (rho : Torus 1 → Real) : Real :=
  (klDiv (densMeasure rho) (haar 1)).toReal

noncomputable def realGap (rho : Torus 1 → Real) : Real :=
  entropy rho + firstMode rho / 2

namespace SmoothProbability

end SmoothProbability

/-- Exactly the density-dependent antecedents of S13 in the explicit model. -/

def Nonvacuous : Prop :=
  ∃ rho : Torus 1 → Real,
    IsSmoothT rho ∧ (∀ x, 0 < rho x) ∧
    (∫ x, rho x ∂haar 1 = 1) ∧
    0 < gap cosV (cosW 1) (densMeasure rho) ∧
    dissipation cosV (cosW 1) rho =
      2 * mfRate * (gap cosV (cosW 1) (densMeasure rho)).toENNReal ∧
    poincareConst (densMeasure rho) < mfRate

end SharpLSI.FL.Prop82


end

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open MeasureTheory InformationTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ContDiff Real ComplexConjugate BoundedContinuousFunction
open SharpLSI SharpLSI.FL SharpLSI.FL.Prop82

namespace SharpMeanFieldLSIChallenge

/-- Target `SharpLSI.sharp_symmetric_lsi_limit`. -/
def R01_sharp_symmetric_lsi_limit_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W))


/-- Target `SharpLSI.equilibrium_of_rStar_pos`. -/
def R01_equilibrium_of_rStar_pos_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    (∃! μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧
    ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∃ p, HasPosLipDensity μ p) ∧
      ∀ h : Torus d → ℝ, MemL20 μ h → ¬ (h =ᵐ[(μ : Measure (Torus d))] 0) →
        0 < secondVar W μ h


/-- Target `SharpLSI.sharp_symmetric_lsi_finiteN`. -/
def R01_sharp_symmetric_lsi_finiteN_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    FiniteNConclusion V W


/-- Target `SharpLSI.prop_equilibrium`. -/
def R02_prop_equilibrium_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    EquilibriumConclusion V W


/-- Target `SharpLSI.prop_defective`. -/
def R03_prop_defective_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    DefectiveConclusion V W


/-- Target `SharpLSI.prop_compactness`. -/
def R04_prop_compactness_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    CompactnessConclusion V W


/-- Target `SharpLSI.prop_compactness_exists`. -/
def R04_prop_compactness_exists_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    CompactnessExistsConclusion V W


/-- Target `SharpLSI.prop_cosine`. -/
def R08_prop_cosine_statement : Prop :=
  ∀ {κ : ℝ} (hκ : 0 < κ),
    (∃ KV KW : ℝ, Hyp cosV (cosW κ) KV KW) ∧
    0 < ⨅ N ∈ {N : ℕ | 1 ≤ N}, rAll cosV (cosW κ) N ∧
    (∀ N : ℕ, 1 ≤ N → rAll cosV (cosW κ) N ≤ ENNReal.ofReal aCos) ∧
    ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
    Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ))) ∧
    rStar cosV (cosW κ) ≤ ENNReal.ofReal (aCos * min (1 + κ / 2) 4)


/-- Target `SharpLSI.minimizers_regular`. -/
def R13_minimizers_regular_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (μ : Measure (Torus d)) = densMeasure (elDensity V W μ)) ∧
    (∃ (c C : ℝ) (L : NNReal), 0 < c ∧ ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∀ x, c ≤ elDensity V W μ x ∧ elDensity V W μ x ≤ C) ∧ LipschitzWith L (elDensity V W μ)) ∧
    (∀ μs : ℕ → ProbabilityMeasure (Torus d), (∀ n, IsMinimizer V W (μs n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ ∧
        Tendsto (fun n => w1infDist (elDensity V W (μs (φ n))) (elDensity V W μ)) atTop
          (𝓝 0))


/-- Target `SharpLSI.FL.full_labeled_lsi_limit`. -/
def S01_full_labeled_lsi_limit_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W))


/-- Target `SharpLSI.FL.full_labeled_lsi_finiteN`. -/
def S01_full_labeled_lsi_finiteN_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    0 < rMs V W ∧ FiniteNConclusionAll V W


/-- Target `SharpLSI.FL.rMs_eq_zero_of_rStar_eq_zero`. -/
def S01_rMs_eq_zero_of_rStar_eq_zero_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ}
    {KV KW : ℝ} (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : rStar V W = 0),
    rMs V W = 0


/-- Target `SharpLSI.FL.upper_comparison`. -/
def S02_upper_comparison_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    limsup (fun N => rAll V W N) atTop ≤ rMs V W ∧ rMs V W ≤ rStar V W


/-- Target `SharpLSI.FL.rMs_pos_le_rLS`. -/
def S02_rMs_pos_le_rLS_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    0 < rMs V W ∧ rMs V W ≤ rLS (μ : Measure (Torus d))


/-- Target `SharpLSI.FL.rMs_eq_smooth_inf`. -/
def S02_rMs_eq_smooth_inf_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rMs V W = ⨅ F ∈ {F : Family d | MsAdmissible V W F ∧
        ∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x},
      msDiss V W F / (2 * (msGap V W F).toENNReal)


/-- Target `SharpLSI.FL.prop_defective_all`. -/
def S03_prop_defective_all_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    DefectiveConclusionAll V W


/-- Target `SharpLSI.FL.prop_bounded`. -/
def S04_prop_bounded_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    BoundedComparison V W (bRate (μ : Measure (Torus d)) lam C)


/-- Target `SharpLSI.FL.liminf_lamAll_ge`. -/
def S06_liminf_lamAll_ge_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    bRate (μ : Measure (Torus d)) lam C ≤ liminf (fun N => lamAll V W N) atTop


/-- Target `SharpLSI.FL.species_decomposition`. -/
def S07_species_decomposition_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    msGap V W F = gap V W (densMeasure F.bar) +
      ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) : ℝ≥0∞) :
        EReal) ∧
    msDiss V W F = dissipation V W F.bar + ∑ a, ENNReal.ofReal (F.θ a) * relFisher (F.ρ a) F.bar ∧
    0 ≤ msGap V W F


/-- Target `SharpLSI.FL.product_recovery`. -/
def S08_product_recovery_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (F : Family d) (hF : MsAdmissible V W F),
    ∃ dens : (N : ℕ) → Fin N → Torus d → ℝ,
      (∀ N i, Measurable (dens N i) ∧ (∀ x, 0 ≤ dens N i x) ∧ ∫ x, dens N i x ∂haar d = 1) ∧
      Tendsto (fun N : ℕ => klDiv (Measure.pi fun i => densMeasure (dens N i)) (gibbs V W N) / N)
        atTop (𝓝 (msGap V W F).toENNReal) ∧
      Tendsto (fun N : ℕ =>
          fisherInfoC (Measure.pi fun i => densMeasure (dens N i)) (gibbs V W N) / N)
        atTop (𝓝 (msDiss V W F))


/-- Target `SharpLSI.FL.le_rMs_of_uniform_defective`. -/
def S08_le_rMs_of_uniform_defective_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C),
    ENNReal.ofReal r ≤ rMs V W


/-- Target `SharpLSI.FL.equilibrium_families`. -/
def S09_equilibrium_families_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    (⨅ F ∈ {F : Family d | MsAdmissible V W F ∧ densMeasure F.bar = (μ : Measure (Torus d))},
      msDiss V W F / (2 * (msGap V W F).toENNReal)) = rLS (μ : Measure (Torus d))


/-- Target `SharpLSI.FL.rMs_lower_bound`. -/
def S10_rMs_lower_bound_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hcoer : ∀ ρ : ProbabilityMeasure (Torus d), klDiv (ρ : Measure (Torus d)) (haar d) ≠ ⊤ →
      (c : EReal) * ((klDiv (ρ : Measure (Torus d)) (μ : Measure (Torus d)) : ℝ≥0∞) : EReal) ≤
        gap V W ρ)
    (B : ℝ) (hB : ∀ᵐ X ∂(volume : Measure (Config 2 d)),
      sqNorm (fun k => grad1W W (X 0) (X 1) k) ≤ B ^ 2),
    0 < rMs V W ∧
      ((rStar V W)⁻¹ + 2 * (rLS (μ : Measure (Torus d)))⁻¹ *
          (1 + ENNReal.ofReal (B ^ 2 / c) * (rStar V W)⁻¹))⁻¹ ≤ rMs V W


/-- Target `SharpLSI.FL.criterion_terms_finite`. -/
def S12_criterion_terms_finite_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    rStar V W < ⊤ ∧ dissipation V W F.bar < ⊤ ∧ gap V W (densMeasure F.bar) < ⊤ ∧
      ⊥ < gap V W (densMeasure F.bar) ∧
      ∀ a, relFisher (F.ρ a) F.bar < ⊤ ∧ klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) < ⊤


/-- Target `SharpLSI.FL.agreement_iff`. -/
def S12_agreement_iff_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)) ↔
      ∀ F : Family d, F.Admissible → AgreementCriterion V W F


/-- Target `SharpLSI.FL.agreement_smooth_suffices`. -/
def S12_agreement_smooth_suffices_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∀ F : Family d, F.Admissible → AgreementCriterion V W F) ↔
      ∀ F : Family d, F.Admissible → (∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x) →
        AgreementCriterion V W F


/-- Target `SharpLSI.FL.agreement_necessary`. -/
def S12_agreement_necessary_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (hagree : ∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)),
    rStar V W ≤ rLS (μ : Measure (Torus d))


/-- Target `SharpLSI.FL.quotient_optimizer_obstruction`. -/
def S13_quotient_optimizer_obstruction_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (ρ : Torus d → ℝ) (hρs : IsSmoothT ρ)
    (hρp : ∀ x, 0 < ρ x) (hρ1 : ∫ x, ρ x ∂haar d = 1) (hG : 0 < gap V W (densMeasure ρ))
    (hatt : dissipation V W ρ = 2 * rStar V W * (gap V W (densMeasure ρ)).toENNReal)
    (hP : poincareConst (densMeasure ρ) < rStar V W),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) ∧ rMs V W < rStar V W ∧
      Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W))


/-- Target `SharpLSI.FL.linearization_expansions`. -/
def S14_linearization_expansions_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ) (p : Torus d → ℝ)
    (hp : HasPosLipDensity μ p) {q : ℕ} (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ)
    (hh : IsLinFamily (μ : Measure (Torus d)) q θ h),
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), (linFamily p θ h t).Admissible ∧
      msGap V W (linFamily p θ h t) < ⊤ ∧ msDiss V W (linFamily p θ h t) < ⊤) ∧
    Tendsto (fun t : ℝ => (msGap V W (linFamily p θ h t)).toReal / t ^ 2) (𝓝[≠] 0)
        (𝓝 (linGapForm W (μ : Measure (Torus d)) θ h / 2)) ∧
      Tendsto (fun t : ℝ => (msDiss V W (linFamily p θ h t)).toReal / t ^ 2) (𝓝[≠] 0)
        (𝓝 (linDissForm W (μ : Measure (Torus d)) θ h))


/-- Target `SharpLSI.FL.linearized_minimum`. -/
def S14_linearized_minimum_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    (⨅ (q : ℕ) (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ)
        (_ : IsLinFamily (μ : Measure (Torus d)) q θ h ∧
          0 < linGapForm W (μ : Measure (Torus d)) θ h),
        ENNReal.ofReal (linDissForm W (μ : Measure (Torus d)) θ h /
          linGapForm W (μ : Measure (Torus d)) θ h)) =
      min (lamG (lamShift lam) C) (ENNReal.ofReal (lam 1))


/-- Target `SharpLSI.FL.cosine_full_labeled_limit`. -/
def S15_cosine_full_labeled_limit_statement : Prop :=
  ∀ {κ : ℝ} (hκ : 0 < κ),
    rMs cosV (cosW κ) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll cosV (cosW κ) N) atTop (𝓝 (ENNReal.ofReal aCos)) ∧
      ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
      Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ)))


/-- Target `SharpLSI.FL.fourier_positive_type_limit`. -/
def S16_fourier_positive_type_limit_statement : Prop :=
  ∀ {d : ℕ} (hd : 1 ≤ d) (G : Torus d → ℝ) (hGs : IsSmoothT G)
    (hGe : ∀ x, G (-x) = G x) (hGk : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ (fourierCoeffT G k).re),
    rMs (fun _ => 0) (fun x y => G (x - y) - G 0) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll (fun _ => 0) (fun x y => G (x - y) - G 0) N) atTop
        (𝓝 (ENNReal.ofReal aCos))


/-- Target `SharpLSI.FL.no_interaction`. -/
def S17_no_interaction_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {KV KW : ℝ} (hd : 1 ≤ d)
    (hyp : Hyp V (fun _ _ => 0) KV KW) (μ : ProbabilityMeasure (Torus d))
    (hμ : IsMinimizer V (fun _ _ => 0) μ),
    (∀ N : ℕ, 1 ≤ N → rAll V (fun _ _ => 0) N = rLS (μ : Measure (Torus d))) ∧
      rMs V (fun _ _ => 0) = rLS (μ : Measure (Torus d)) ∧
      rStar V (fun _ _ => 0) = rLS (μ : Measure (Torus d))


/-- Target `SharpLSI.FL.joint_rate`. -/
def S26_joint_rate_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (J JR : ℕ) (hJ : JR ≤ J) (Φ : ℝ × (Fin JR → ℝ) → ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (L B : ℝ),
    ∃ C : ℝ, ∀ (N : ℕ) (c : (Fin N → Fin (J + 1)) → ℝ), SpectralCoeff lam L c →
      ∑ j, c j ^ 2 ≤ B ^ 2 → ∀ δ : ℝ, 0 < δ → 0 < lowCount c δ →
        |∫ X, Φ (polyEval e c X, fun m => Zlow e c δ X (Fin.castLE hJ m))
            ∂Measure.pi (fun _ : Fin N => (μ : Measure (Torus d))) -
          ∫ w, Φ (hybEval e c δ w, fun m => Glow c δ w (Fin.castLE hJ m))
            ∂hybMeasure (μ : Measure (Torus d)) N J| ≤
        C * (Real.sqrt δ + (Real.sqrt (lowCount c δ))⁻¹)


/-- Target `SharpLSI.FL.joint_replace`. -/
def S26_joint_replace_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (J JR : ℕ) (hJ : JR ≤ J) (Φ : ℝ × (Fin JR → ℝ) → ℝ) (hΦ : Continuous Φ)
    (hgrowth : ∃ (K : ℝ) (k : ℕ), ∀ p, |Φ p| ≤ K * (1 + ‖p‖) ^ k)
    (L B : ℝ),
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ᶠ N in atTop, ∀ c : (Fin N → Fin (J + 1)) → ℝ, SpectralCoeff lam L c →
        ∑ j, c j ^ 2 ≤ B ^ 2 →
          |∫ X, Φ (polyEval e c X, fun m => Zlow e c δ X (Fin.castLE hJ m))
              ∂Measure.pi (fun _ : Fin N => (μ : Measure (Torus d))) -
            ∫ w, Φ (hybEval e c δ w, fun m => Glow c δ w (Fin.castLE hJ m))
              ∂hybMeasure (μ : Measure (Torus d)) N J| ≤ ε


/-- Target `SharpLSI.gibbs_compactness`. -/
def R30_gibbs_compactness_statement : Prop :=
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    {μ : ProbabilityMeasure (Torus d)} (hμ : IsMinimizer V W μ)
    {e : ℕ → Torus d → ℝ} {lam : ℕ → ℝ} (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    {Q : (ℕ → ℝ) → ℝ} (hQ : IsSecondChaos (Tmat W μ e) Q)
    (Ns : ℕ → ℕ) (hNs : Tendsto Ns atTop atTop) (f : (k : ℕ) → Config (Ns k) d → ℝ)
    (hf : ∀ k, MemH1C (gibbs V W (Ns k)) (f k) ∧ IsSymmetric (f k))
    (hB : ∃ B : NNReal, ∀ k,
      (∫⁻ X, ENNReal.ofReal (f k X ^ 2) ∂gibbs V W (Ns k)) + energy V W (Ns k) (f k) ≤ B),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : (ℕ → ℝ) → ℝ, MemLp F 2 (gammaInfOf W μ Q) ∧
      (∀ (J : ℕ) (g : ℝ × (Fin J → ℝ) →ᵇ ℝ),
        Tendsto (fun k => ∫ X, g (f (φ k) X, fun n => fluct e (Ns (φ k)) n X)
            ∂gibbs V W (Ns (φ k))) atTop
          (𝓝 (∫ z, g (F z, fun n => z n) ∂gammaInfOf W μ Q))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ k,
        ∫⁻ X in {X | M < f (φ k) X ^ 2}, ENNReal.ofReal (f (φ k) X ^ 2) ∂gibbs V W (Ns (φ k))
          ≤ ENNReal.ofReal ε) ∧
      Tendsto (fun k => ∫ X, f (φ k) X ^ 2 ∂gibbs V W (Ns (φ k))) atTop
        (𝓝 (∫ z, F z ^ 2 ∂gammaInfOf W μ Q)) ∧
      Tendsto (fun k => ∫ X, f (φ k) X ∂gibbs V W (Ns (φ k))) atTop
        (𝓝 (∫ z, F z ∂gammaInfOf W μ Q))


/-- Target `SharpLSI.FL.Prop82.nonvacuous`. -/
def NV01_nonvacuous_statement : Prop :=
  Nonvacuous


/-- Target `SharpLSI.FL.Prop82.prop82_applies`. -/
def NV01_prop82_applies_statement : Prop :=
  Tendsto (fun N => rAll cosV (cosW 1) N) atTop (𝓝 (rMs cosV (cosW 1))) ∧
    rMs cosV (cosW 1) < rStar cosV (cosW 1) ∧
    Tendsto (fun N => rSym cosV (cosW 1) N) atTop (𝓝 (rStar cosV (cosW 1)))


/-! ## Proof targets -/

theorem R01_sharp_symmetric_lsi_limit : R01_sharp_symmetric_lsi_limit_statement := by
  sorry

theorem R01_equilibrium_of_rStar_pos : R01_equilibrium_of_rStar_pos_statement := by
  sorry

theorem R01_sharp_symmetric_lsi_finiteN : R01_sharp_symmetric_lsi_finiteN_statement := by
  sorry

theorem R02_prop_equilibrium : R02_prop_equilibrium_statement := by
  sorry

theorem R03_prop_defective : R03_prop_defective_statement := by
  sorry

theorem R04_prop_compactness : R04_prop_compactness_statement := by
  sorry

theorem R04_prop_compactness_exists : R04_prop_compactness_exists_statement := by
  sorry

theorem R08_prop_cosine : R08_prop_cosine_statement := by
  sorry

theorem R13_minimizers_regular : R13_minimizers_regular_statement := by
  sorry

theorem S01_full_labeled_lsi_limit : S01_full_labeled_lsi_limit_statement := by
  sorry

theorem S01_full_labeled_lsi_finiteN : S01_full_labeled_lsi_finiteN_statement := by
  sorry

theorem S01_rMs_eq_zero_of_rStar_eq_zero : S01_rMs_eq_zero_of_rStar_eq_zero_statement := by
  sorry

theorem S02_upper_comparison : S02_upper_comparison_statement := by
  sorry

theorem S02_rMs_pos_le_rLS : S02_rMs_pos_le_rLS_statement := by
  sorry

theorem S02_rMs_eq_smooth_inf : S02_rMs_eq_smooth_inf_statement := by
  sorry

theorem S03_prop_defective_all : S03_prop_defective_all_statement := by
  sorry

theorem S04_prop_bounded : S04_prop_bounded_statement := by
  sorry

theorem S06_liminf_lamAll_ge : S06_liminf_lamAll_ge_statement := by
  sorry

theorem S07_species_decomposition : S07_species_decomposition_statement := by
  sorry

theorem S08_product_recovery : S08_product_recovery_statement := by
  sorry

theorem S08_le_rMs_of_uniform_defective : S08_le_rMs_of_uniform_defective_statement := by
  sorry

theorem S09_equilibrium_families : S09_equilibrium_families_statement := by
  sorry

theorem S10_rMs_lower_bound : S10_rMs_lower_bound_statement := by
  sorry

theorem S12_criterion_terms_finite : S12_criterion_terms_finite_statement := by
  sorry

theorem S12_agreement_iff : S12_agreement_iff_statement := by
  sorry

theorem S12_agreement_smooth_suffices : S12_agreement_smooth_suffices_statement := by
  sorry

theorem S12_agreement_necessary : S12_agreement_necessary_statement := by
  sorry

theorem S13_quotient_optimizer_obstruction : S13_quotient_optimizer_obstruction_statement := by
  sorry

theorem S14_linearization_expansions : S14_linearization_expansions_statement := by
  sorry

theorem S14_linearized_minimum : S14_linearized_minimum_statement := by
  sorry

theorem S15_cosine_full_labeled_limit : S15_cosine_full_labeled_limit_statement := by
  sorry

theorem S16_fourier_positive_type_limit : S16_fourier_positive_type_limit_statement := by
  sorry

theorem S17_no_interaction : S17_no_interaction_statement := by
  sorry

theorem S26_joint_rate : S26_joint_rate_statement := by
  sorry

theorem S26_joint_replace : S26_joint_replace_statement := by
  sorry

theorem R30_gibbs_compactness : R30_gibbs_compactness_statement := by
  sorry

theorem NV01_nonvacuous : NV01_nonvacuous_statement := by
  sorry

theorem NV01_prop82_applies : NV01_prop82_applies_statement := by
  sorry

end SharpMeanFieldLSIChallenge
