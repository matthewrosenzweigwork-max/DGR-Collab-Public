module

public import Mathlib

/-!
# Sharp log Sobolev constants for mean-field Gibbs measures

We consider particles on the unit flat torus. The main theorems give the limits of the log
Sobolev constants for symmetric and unrestricted observables. A cosine interaction on the
circle separates these limits at every positive coupling.

All definitions used in the statements appear below or come from Mathlib. We clear Lean’s
cache of auxiliary lemmas between groups of definitions to preserve the names of proofs
that Lean generates automatically in separate files.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal NNReal Real ContDiff ComplexConjugate

namespace SharpLSI

universe u_1
variable {ι : Type u_1} [Fintype ι] [DecidableEq ι]
variable {N d : ℕ} {α : Type u_1} [MeasurableSpace α]

/-! ## The torus and particle configurations -/

abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

abbrev Config (N d : ℕ) := Fin N → Torus d

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- Normalised Haar measure on the unit flat torus. -/
noncomputable abbrev haar (d : ℕ) : Measure (Torus d) := volume

def liftT {ι : Type u_1} (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

/-- View an N-particle configuration as a point of a single torus. -/
def flat {N d : ℕ} (X : Config N d) : UnitAddTorus (Fin N × Fin d) := fun p => X p.1 p.2

def unflat {N d : ℕ} (Y : UnitAddTorus (Fin N × Fin d)) : Config N d := fun i k => Y (i, k)

/-- Smoothness means smoothness of the periodic lift. -/
def IsSmoothT {ι : Type u_1} [Fintype ι] (f : UnitAddTorus ι → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ liftT)

def IsSymmetric {N d : ℕ} (f : Config N d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (X : Config N d), f (X ∘ σ) = f X

/-- Invariance of the measure under permutations of the particle labels. -/
def IsSymmetricMeasure {d N : ℕ} (ν : Measure (Config N d)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), ν.map (fun X => X ∘ σ) = ν

/-! ## Weak gradients and the Dirichlet integral -/

/-- We define the weak gradient using integration by parts on the periodic lift. -/
structure IsWeakGrad (f : UnitAddTorus ι → ℝ) (g : UnitAddTorus ι → ι → ℝ) : Prop where
  locInt : LocallyIntegrable (f ∘ liftT)
  locInt_grad : ∀ k, LocallyIntegrable (fun x => g (liftT x) k)
  ibp : ∀ φ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ k : ι,
    ∫ x, f (liftT x) * fderiv ℝ φ x (Pi.single k 1) = -∫ x, g (liftT x) k * φ x

def HasWeakGrad (f : UnitAddTorus ι → ℝ) : Prop := ∃ g, IsWeakGrad f g

open Classical in
noncomputable def weakGrad (f : UnitAddTorus ι → ℝ) : UnitAddTorus ι → ι → ℝ :=
  if h : HasWeakGrad f then h.choose else 0

def sqNorm (v : ι → ℝ) : ℝ := ∑ k, v k ^ 2

/-- Both the function and its weak gradient must be square integrable with respect to P. -/
def MemH1 (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : Prop :=
  HasWeakGrad f ∧ MemLp f 2 P ∧ MemLp (fun x => Real.sqrt (sqNorm (weakGrad f x))) 2 P

noncomputable def dirichlet (P : Measure (UnitAddTorus ι)) (f : UnitAddTorus ι → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (sqNorm (weakGrad f x)) ∂P

def MemH1C (P : Measure (Config N d)) (f : Config N d → ℝ) : Prop :=
  MemH1 (P.map flat) (f ∘ unflat)

noncomputable def weakGradC (f : Config N d → ℝ) (X : Config N d) (i : Fin N) (k : Fin d) : ℝ :=
  weakGrad (f ∘ unflat) (flat X) (i, k)

noncomputable def gradSqC (f : Config N d → ℝ) (X : Config N d) : ℝ :=
  ∑ i, ∑ k, weakGradC f X i k ^ 2

/-! ## Entropy, variance, and Fisher information -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- Entropy of a nonnegative function with respect to P. -/
noncomputable def ent (P : Measure α) (u : α → ℝ) : ℝ≥0∞ :=
  if Integrable u P then
    ∫⁻ x, ENNReal.ofReal ((∫ y, u y ∂P) * klFun (u x / ∫ y, u y ∂P)) ∂P
  else ⊤

noncomputable abbrev var (P : Measure α) (f : α → ℝ) : ℝ≥0∞ := ProbabilityTheory.evariance f P

open Classical in
/-- Relative Fisher information, with value ∞ outside the domain of the Dirichlet integral. -/
noncomputable def fisherInfo (ν P : Measure (UnitAddTorus ι)) : ℝ≥0∞ :=
  if ν ≪ P ∧ MemH1 P (fun x => Real.sqrt (ν.rnDeriv P x).toReal) then
    4 * dirichlet P (fun x => Real.sqrt (ν.rnDeriv P x).toReal)
  else ⊤

noncomputable def fisherInfoC {N d : ℕ} (ν P : Measure (Config N d)) : ℝ≥0∞ :=
  fisherInfo (ν.map flat) (P.map flat)

/-! ## Hypotheses on the potentials -/

noncomputable def secondDirDeriv {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (ξ : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ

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

/-! ## Free energy and dissipation -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def potE (V : Torus d → ℝ) (ρ : Measure (Torus d)) : ℝ := ∫ x, V x ∂ρ

noncomputable def interE (W : Torus d → Torus d → ℝ) (ρ η : Measure (Torus d)) : ℝ :=
  ∫ y, ∫ x, W x y ∂ρ ∂η

/-- Free energy, with entropy relative to Haar measure. -/
noncomputable def freeEnergy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  ((klDiv ρ (haar d) : ENNReal) : EReal) + ((potE V ρ + interE W ρ ρ / 2 : ℝ) : EReal)

noncomputable def Fstar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : EReal :=
  ⨅ ρ : ProbabilityMeasure (Torus d), freeEnergy V W ρ

/-- Free energy above the infimum over all probability measures. -/
noncomputable def gap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  freeEnergy V W ρ - Fstar V W

def IsMinimizer (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (μ : ProbabilityMeasure (Torus d)) : Prop :=
  freeEnergy V W μ = Fstar V W

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The measure with density ρ with respect to Haar measure. -/
noncomputable def densMeasure (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (haar d).withDensity (fun x => ENNReal.ofReal (ρ x))

noncomputable def convDens (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ y, W x y * ρ y ∂haar d

noncomputable def convMeas (W : Torus d → Torus d → ℝ) (ρ : Measure (Torus d)) (x : Torus d) :
    ℝ :=
  ∫ y, W x y ∂ρ

open Classical in
noncomputable def dissipation (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- The single-density quotient requires a strictly positive free-energy gap. -/
def Admissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂haar d = 1 ∧ MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
    0 < gap V W (densMeasure ρ)

/-- The single-density variational constant. -/
noncomputable def rStar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ {ρ | Admissible V W ρ}, dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal)

/-! ## The Gibbs measure and the particle constants -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def hamiltonian (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (X : Config N d) : ℝ :=
  ∑ i, V (X i) + 1 / (2 * (N : ℝ)) * ∑ i, ∑ j, W (X i) (X j)

noncomputable def partitionFn (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ :=
  ∫ X : Config N d, Real.exp (-hamiltonian V W N X)

noncomputable def gibbs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) :
    Measure (Config N d) :=
  (volume : Measure (Config N d)).withDensity
    (fun X => ENNReal.ofReal (Real.exp (-hamiltonian V W N X) / partitionFn V W N))

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def energy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (f : Config N d → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (gradSqC f X) ∂gibbs V W N

/-- The log Sobolev constant restricted to symmetric observables. -/
noncomputable def rSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

/-- The unrestricted log Sobolev constant. -/
noncomputable def rAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

noncomputable def lamSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < var (gibbs V W N) f},
    energy V W N f / var (gibbs V W N) f

/-- The unrestricted Poincaré constant. -/
noncomputable def lamAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ 0 < var (gibbs V W N) f},
    energy V W N f / var (gibbs V W N) f

/-! ## The minimiser and the second variation -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
def MemL20 (μ : Measure (Torus d)) (h : Torus d → ℝ) : Prop :=
  MemLp h 2 μ ∧ ∫ x, h x ∂μ = 0

/-- Convolution against hμ followed by subtraction of its μ-mean. -/
noncomputable def Top (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) (h : Torus d → ℝ)
    (x : Torus d) : ℝ :=
  (∫ y, W x y * h y ∂μ) - ∫ x', (∫ y, W x' y * h y ∂μ) ∂μ

noncomputable def secondVar (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (h : Torus d → ℝ) : ℝ :=
  ∫ x, h x * (h x + Top W μ h x) ∂μ

noncomputable def centeredKernel (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (x y : Torus d) : ℝ :=
  W x y - convMeas W μ x - convMeas W μ y + interE W μ μ

noncomputable def elDensity (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (x : Torus d) : ℝ :=
  Real.exp (-V x - convMeas W μ x) / ∫ y, Real.exp (-V y - convMeas W μ y) ∂haar d

def HasPosLipDensity (μ : ProbabilityMeasure (Torus d)) (p : Torus d → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ (∃ L, LipschitzWith L p) ∧ (μ : Measure (Torus d)) = densMeasure p

/-- The sum of the essential suprema of the function difference and its gradient. -/
noncomputable def w1infDist (f g : UnitAddTorus ι → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => f x - g x) ⊤ volume +
    eLpNorm (fun x => Real.sqrt (sqNorm (weakGrad (fun y => f y - g y) x))) ⊤ volume

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- Weak gradient of W with respect to the first spatial variable. -/
noncomputable def grad1W (W : Torus d → Torus d → ℝ) (x y : Torus d) (k : Fin d) : ℝ :=
  weakGradC (fun X : Config 2 d => W (X 0) (X 1)) ![x, y] 0 k

/-! ## The reference basis and the limiting quadratic form -/

/-- An orthonormal eigenbasis indexed from the constant eigenfunction. -/
structure IsRefEigenbasis (μ : Measure (Torus d)) (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) :
    Prop where
  zero : e 0 = fun _ => 1
  memH1 : ∀ j, MemH1 μ (e j)
  orthonormal : ∀ i j, ∫ x, e i x * e j x ∂μ = if i = j then 1 else 0
  complete : ∀ f : Torus d → ℝ, MemLp f 2 μ → (∀ j, ∫ x, f x * e j x ∂μ = 0) → f =ᵐ[μ] 0
  eigen : ∀ j (φ : Torus d → ℝ), MemH1 μ φ →
    ∫ x, ∑ k, weakGrad (e j) x k * weakGrad φ x k ∂μ = lam j * ∫ x, e j x * φ x ∂μ
  mono : Monotone lam

/-- Omit the constant eigenfunction. -/
def lamShift (lam : ℕ → ℝ) (n : ℕ) : ℝ := lam (n + 1)

noncomputable def Tmat (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d))
    (e : ℕ → Torus d → ℝ) (i j : ℕ) : ℝ :=
  ∫ x, ∫ y, centeredKernel W μ x y * e (i + 1) x * e (j + 1) y ∂μ ∂μ

def IsInverseOfIPlus (T C : ℕ → ℕ → ℝ) : Prop :=
  ∀ j, Summable (fun k => C k j ^ 2) ∧
    ∀ i, Summable (fun k => |((if i = k then 1 else 0) + T i k) * C k j|) ∧
      ∑' k, ((if i = k then 1 else 0) + T i k) * C k j = if i = j then 1 else 0

/-- Infimum of the quotient of the diagonal energy and the covariance form. -/
noncomputable def lamG (lam' : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ v ∈ {v : ℕ → ℝ | Summable (fun i => v i ^ 2) ∧ Summable (fun i => lam' i * v i ^ 2) ∧
      v ≠ 0},
    ENNReal.ofReal (∑' i, lam' i * v i ^ 2) / ENNReal.ofReal (∑' i, v i * ∑' j, C i j * v j)

/-! ## The cosine interaction and Fourier coefficients -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def aCos : ℝ := 4 * π ^ 2

noncomputable def expT (x : Torus 1) : ℂ := fourier 1 (x 0)

noncomputable def gCos (x : Torus 1) : ℝ := (expT x).re

def cosV : Torus 1 → ℝ := fun _ => 0

noncomputable def cosW (κ : ℝ) (x y : Torus 1) : ℝ := κ * (gCos (x - y) - 1)

/-- A measurable representative of each point of the torus. -/
noncomputable def secT {ι : Type u_1} (y : UnitAddTorus ι) : ι → ℝ :=
  fun i => ((AddCircle.measurableEquivIoc 1 0) (y i) : ℝ)

noncomputable def dpart_appA {ι : Type} [DecidableEq ι]
    (v : UnitAddTorus ι → ℝ) (j : ι) (y : UnitAddTorus ι) : ℝ :=
  fderiv ℝ (v ∘ liftT) (secT y) (Pi.single j 1)

namespace FL.Ex

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def cosMode (k : ℕ) (x : Torus 1) : ℝ := (fourier (k : ℤ) (x 0)).re

noncomputable def rep (x : Torus 1) : ℝ :=
  (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) (x 0)).choose

noncomputable def dT (f : Torus 1 → ℝ) (x : Torus 1) : ℝ :=
  deriv (fun t : ℝ => f (liftT (fun _ : Fin 1 => t))) (rep x)

end FL.Ex

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def fourierCoeffT (f : UnitAddTorus ι → ℝ) (k : ι → ℤ) : ℂ :=
  ∫ y, (f y : ℂ) * conj (UnitAddTorus.mFourier k y)

/-! ## Free energy and dissipation at inverse temperature β -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

noncomputable def physFreeEnergy (β : ℝ) (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  ((β⁻¹ : ℝ) : EReal) * ((klDiv ρ (haar d) : ENNReal) : EReal) +
    ((potE V ρ + interE W ρ ρ / 2 : ℝ) : EReal)

noncomputable def physGap (β : ℝ) (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  physFreeEnergy β V W ρ - ⨅ η : ProbabilityMeasure (Torus d), physFreeEnergy β V W η

open Classical in
noncomputable def physDiss (β : ℝ) (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * β⁻¹ * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

namespace FL

/-! ## Finite families of densities -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
structure Family (d : ℕ) where
  /-- The number of groups. -/
  q : ℕ
  /-- The fractions `θₐ`. -/
  θ : Fin q → ℝ
  /-- The one-particle densities `ρₐ` with respect to Haar measure. -/
  ρ : Fin q → Torus d → ℝ

/-- The mean density of the family. -/
noncomputable def Family.bar (F : Family d) (x : Torus d) : ℝ :=
  ∑ a, F.θ a * F.ρ a x

def Family.Admissible (F : Family d) : Prop :=
  (∀ a, 0 < F.θ a) ∧ ∑ a, F.θ a = 1 ∧
    ∀ a, (∀ x, 0 ≤ F.ρ a x) ∧ ∫ x, F.ρ a x ∂haar d = 1 ∧
      MemH1 (haar d) (fun x => Real.sqrt (F.ρ a x))

noncomputable def msGap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : EReal :=
  ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (haar d) : ℝ≥0∞) : EReal) +
    ((potE V (densMeasure F.bar) +
        interE W (densMeasure F.bar) (densMeasure F.bar) / 2 : ℝ) : EReal) - Fstar V W

open Classical in
/-- Dissipation of a species in the potential induced by the mean density. -/
noncomputable def speciesDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρa ρbar : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρa x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρbar x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρa y)) x k +
      Real.sqrt (ρa x) * weakGrad (fun y => V y + convDens W ρbar y) x k) ^ 2) ∂haar d
  else ⊤

noncomputable def msDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) :
    ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal (F.θ a) * speciesDiss V W (F.ρ a) F.bar

def MsAdmissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : Prop :=
  F.Admissible ∧ 0 < msGap V W F

/-- Infimum over all finite admissible families with a strictly positive gap. -/
noncomputable def rMs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ F ∈ {F : Family d | MsAdmissible V W F},
    msDiss V W F / (2 * (msGap V W F).toENNReal)

/-! ## One-particle constants and relative Fisher information -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
noncomputable def rLS (μ : Measure (Torus d)) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Torus d → ℝ | MemH1 μ f ∧ 0 < ent μ (fun x => f x ^ 2)},
    2 * dirichlet μ f / ent μ (fun x => f x ^ 2)

noncomputable def poincareConst (ρ : Measure (Torus d)) : ℝ≥0∞ :=
  ⨅ h ∈ {h : Torus d → ℝ | MemH1 ρ h ∧ 0 < var ρ h}, dirichlet ρ h / var ρ h

noncomputable def bRate (μ : Measure (Torus d)) (lam : ℕ → ℝ) (C : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  min (rLS μ) (lamG (lamShift lam) C)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
open Classical in
/-- The logarithmic gradient on the positive set, extended by zero. -/
noncomputable def score (ρ : Torus d → ℝ) (x : Torus d) (k : Fin d) : ℝ :=
  if 0 < ρ x then 2 * weakGrad (fun y => Real.sqrt (ρ y)) x k / Real.sqrt (ρ x) else 0

open Classical in
noncomputable def relFisher (ρa ρb : Torus d → ℝ) : ℝ≥0∞ :=
  if densMeasure ρa ≪ densMeasure ρb ∧ MemH1 (haar d) (fun x => Real.sqrt (ρa x)) ∧
      MemH1 (haar d) (fun x => Real.sqrt (ρb x)) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρa y)) x k -
      Real.sqrt (ρa x) * score ρb x k) ^ 2) ∂haar d
  else ⊤

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
/-- A single additive constant must work for all particle numbers. -/
def UniformDefectiveRate (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
    fisherInfoC ν (gibbs V W N) < ⊤ →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
def BoundedComparison (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (b : ℝ≥0∞) : Prop :=
  ∀ (Ns : ℕ → ℕ), Tendsto Ns atTop atTop → ∀ f : (k : ℕ) → Config (Ns k) d → ℝ,
    (∀ k, MemH1C (gibbs V W (Ns k)) (f k)) →
    (∃ B : NNReal, ∀ k, (∀ᵐ X ∂gibbs V W (Ns k), |f k X| ≤ B) ∧
      energy V W (Ns k) (f k) ≤ B) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      b / 2 * ent (gibbs V W (Ns k)) (fun X => f k X ^ 2) ≤
        energy V W (Ns k) (f k) + ENNReal.ofReal ε

/-! ## Agreement of the two limits and linearisation -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
def AgreementCriterion (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : Prop :=
  -((dissipation V W F.bar).toReal - 2 * (rStar V W).toReal * (gap V W (densMeasure F.bar)).toReal)
    ≤ ∑ a, F.θ a * ((relFisher (F.ρ a) F.bar).toReal -
      2 * (rStar V W).toReal * (klDiv (densMeasure (F.ρ a)) (densMeasure F.bar)).toReal)

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
def IsLinFamily (μ : Measure (Torus d)) (q : ℕ) (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) :
    Prop :=
  (∀ a, 0 < θ a) ∧ ∑ a, θ a = 1 ∧
    ∀ a, (∃ L, LipschitzWith L (h a)) ∧ (∃ B, ∀ x, |h a x| ≤ B) ∧ ∫ x, h a x ∂μ = 0

noncomputable def hBar {q : ℕ} (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) (x : Torus d) : ℝ :=
  ∑ a, θ a * h a x

noncomputable def linFamily (p : Torus d → ℝ) {q : ℕ} (θ : Fin q → ℝ)
    (h : Fin q → Torus d → ℝ) (t : ℝ) : Family d :=
  ⟨q, θ, fun a x => p x * (1 + t * h a x)⟩

/-- Twice the quadratic term in the expansion of the free-energy gap. -/
noncomputable def linGapForm (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) {q : ℕ}
    (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) : ℝ :=
  secondVar W μ (hBar θ h) + ∑ a, θ a * ∫ x, (h a x - hBar θ h x) ^ 2 ∂μ

/-- The quadratic term in the expansion of the dissipation. -/
noncomputable def linDissForm (W : Torus d → Torus d → ℝ) (μ : Measure (Torus d)) {q : ℕ}
    (θ : Fin q → ℝ) (h : Fin q → Torus d → ℝ) : ℝ :=
  (dirichlet μ (fun x => hBar θ h x + Top W μ (hBar θ h) x)).toReal +
    ∑ a, θ a * (dirichlet μ (fun x => h a x - hBar θ h x)).toReal

end FL

end SharpLSI

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open SharpLSI SharpLSI.FL

namespace SharpMeanFieldLSIChallenge

/-! ## Sharp limits and eventual inequalities -/

/-- The limiting constant for symmetric observables is the single-density infimum. -/
theorem R01_sharp_symmetric_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  sorry

/-- For unrestricted observables the limit is the infimum over all finite families of densities. -/
theorem S01_full_labeled_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) := by
  sorry

theorem R01_sharp_symmetric_lsi_finiteN :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
      ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f → IsSymmetric f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f := by
  sorry

theorem S01_full_labeled_lsi_finiteN :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    0 < rMs V W ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
      ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f := by
  sorry

theorem S01_rMs_eq_zero_of_rStar_eq_zero :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ}
    {KV KW : ℝ} (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : rStar V W = 0),
    rMs V W = 0 := by
  sorry

/-! ## Decomposition, recovery, and smooth approximation -/

theorem S07_species_decomposition :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    msGap V W F = gap V W (densMeasure F.bar) +
      ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) : ℝ≥0∞) :
        EReal) ∧
    msDiss V W F = dissipation V W F.bar + ∑ a, ENNReal.ofReal (F.θ a) * relFisher (F.ρ a) F.bar ∧
    0 ≤ msGap V W F := by
  sorry

/-- Product measures with smooth positive factors recover both limits simultaneously. -/
theorem S08_product_recovery_full :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    ∃ dens : (N : ℕ) → Fin N → Torus d → ℝ,
      (∀ N i, IsSmoothT (dens N i) ∧ (∀ x, 0 < dens N i x) ∧ ∫ x, dens N i x ∂haar d = 1) ∧
      (F.q = 1 → ∀ N (i j : Fin N), dens N i = dens N j) ∧
      Tendsto (fun N : ℕ => klDiv (Measure.pi fun i => densMeasure (dens N i)) (gibbs V W N) / N)
        atTop (𝓝 (msGap V W F).toENNReal) ∧
      Tendsto (fun N : ℕ =>
          fisherInfoC (Measure.pi fun i => densMeasure (dens N i)) (gibbs V W N) / N)
        atTop (𝓝 (msDiss V W F)) := by
  sorry

theorem R35_rStar_eq_smooth_inf :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rStar V W = ⨅ ρ ∈ {ρ | Admissible V W ρ ∧ IsSmoothT ρ ∧ ∀ x, 0 < ρ x},
      dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal) := by
  sorry

theorem S02_rMs_eq_smooth_inf :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rMs V W = ⨅ F ∈ {F : Family d | MsAdmissible V W F ∧
        ∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x},
      msDiss V W F / (2 * (msGap V W F).toENNReal) := by
  sorry

theorem S02_upper_comparison :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    limsup (fun N => rAll V W N) atTop ≤ rMs V W ∧ rMs V W ≤ rStar V W := by
  sorry

/-! ## Regularity, uniqueness, and comparison with the one-particle constant -/

theorem R13_minimizers_regular :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (μ : Measure (Torus d)) = densMeasure (elDensity V W μ)) ∧
    (∃ (c C : ℝ) (L : NNReal), 0 < c ∧ ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∀ x, c ≤ elDensity V W μ x ∧ elDensity V W μ x ≤ C) ∧ LipschitzWith L (elDensity V W μ)) ∧
    (∀ μs : ℕ → ProbabilityMeasure (Torus d), (∀ n, IsMinimizer V W (μs n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ ∧
        Tendsto (fun n => w1infDist (elDensity V W (μs (φ n))) (elDensity V W μ)) atTop
          (𝓝 0)) := by
  sorry

theorem R01_equilibrium_of_rStar_pos :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    (∃! μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧
    ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∃ p, HasPosLipDensity μ p) ∧
      ∀ h : Torus d → ℝ, MemL20 μ h → ¬ (h =ᵐ[(μ : Measure (Torus d))] 0) →
        0 < secondVar W μ h := by
  sorry

/-- Positivity of the symmetric limit implies uniqueness and both coercivity estimates. -/
theorem R02_prop_equilibrium :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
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
              gap V W ρ := by
  sorry

theorem S02_rMs_pos_le_rLS :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    0 < rMs V W ∧ rMs V W ≤ rLS (μ : Measure (Torus d)) := by
  sorry

/-- Restricting the mean density to the minimiser gives its one-particle log Sobolev constant. -/
theorem S09_equilibrium_families :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    (⨅ F ∈ {F : Family d | MsAdmissible V W F ∧ densMeasure F.bar = (μ : Measure (Torus d))},
      msDiss V W F / (2 * (msGap V W F).toENNReal)) = rLS (μ : Measure (Torus d)) := by
  sorry

theorem S10_rMs_lower_bound :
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
          (1 + ENNReal.ofReal (B ^ 2 / c) * (rStar V W)⁻¹))⁻¹ ≤ rMs V W := by
  sorry

/-! ## Defective inequalities and optimality of the rates -/

theorem R03_prop_defective :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
      ∃ B : NNReal, ∀ N : ℕ, 1 ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f → IsSymmetric f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤
            ENNReal.ofReal (2 / r) * energy V W N f +
              (B : ℝ≥0∞) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs V W N := by
  sorry

theorem S03_prop_defective_all :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
      ∃ B : NNReal, ∀ N : ℕ, 1 ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤
            ENNReal.ofReal (2 / r) * energy V W N f +
              (B : ℝ≥0∞) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs V W N := by
  sorry

theorem R03_le_rStar_of_uniform_defective :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      IsSymmetricMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C),
    ENNReal.ofReal r ≤ rStar V W := by
  sorry

theorem S08_le_rMs_of_uniform_defective :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C),
    ENNReal.ofReal r ≤ rMs V W := by
  sorry

theorem S11_defective_optimal :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rMs V W = ⨆ r ∈ {r : ℝ | UniformDefectiveRate V W r}, ENNReal.ofReal r := by
  sorry

/-! ## Comparison for bounded observables and the Poincaré lower bound -/

theorem R04_symmetric_bounded_comparison :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW)
    (hr : 0 < rStar V W) {μ : ProbabilityMeasure (Torus d)} (hμ : IsMinimizer V W μ)
    {e : ℕ → Torus d → ℝ} {lam : ℕ → ℝ} (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    {C : ℕ → ℕ → ℝ} (hC : IsInverseOfIPlus (Tmat W μ e) C)
    (M E₀ ε : ℝ) (hε : 0 < ε),
    ∀ᶠ N : ℕ in atTop, ∀ f : Config N d → ℝ,
      MemH1C (gibbs V W N) f → IsSymmetric f →
      (∀ᵐ X ∂gibbs V W N, |f X| ≤ M) → energy V W N f ≤ ENNReal.ofReal E₀ →
      lamG (lamShift lam) C / 2 * ent (gibbs V W N) (fun X => f X ^ 2) ≤
        energy V W N f + ENNReal.ofReal ε := by
  sorry

theorem S04_prop_bounded :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    BoundedComparison V W (bRate (μ : Measure (Torus d)) lam C) := by
  sorry

theorem R04_symmetric_poincare_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    rStar V W ≤ lamG (lamShift lam) C ∧
      Tendsto (fun N => lamSym V W N) atTop (𝓝 (lamG (lamShift lam) C)) := by
  sorry

theorem S06_liminf_lamAll_ge :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    bRate (μ : Measure (Torus d)) lam C ≤ liminf (fun N => lamAll V W N) atTop := by
  sorry

/-! ## When the two limits agree -/

theorem S12_criterion_terms_finite :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    rStar V W < ⊤ ∧ dissipation V W F.bar < ⊤ ∧ gap V W (densMeasure F.bar) < ⊤ ∧
      ⊥ < gap V W (densMeasure F.bar) ∧
      ∀ a, relFisher (F.ρ a) F.bar < ⊤ ∧ klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) < ⊤ := by
  sorry

theorem S12_agreement_iff :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)) ↔
      ∀ F : Family d, F.Admissible → AgreementCriterion V W F := by
  sorry

theorem S12_agreement_smooth_suffices :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∀ F : Family d, F.Admissible → AgreementCriterion V W F) ↔
      ∀ F : Family d, F.Admissible → (∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x) →
        AgreementCriterion V W F := by
  sorry

theorem S12_agreement_necessary :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (hagree : ∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)),
    rStar V W ≤ rLS (μ : Measure (Torus d)) := by
  sorry

/-- A sufficiently small Poincaré constant at an optimiser forces strict separation. -/
theorem S13_quotient_optimizer_obstruction :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (ρ : Torus d → ℝ) (hρs : IsSmoothT ρ)
    (hρp : ∀ x, 0 < ρ x) (hρ1 : ∫ x, ρ x ∂haar d = 1) (hG : 0 < gap V W (densMeasure ρ))
    (hatt : dissipation V W ρ = 2 * rStar V W * (gap V W (densMeasure ρ)).toENNReal)
    (hP : poincareConst (densMeasure ρ) < rStar V W),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) ∧ rMs V W < rStar V W ∧
      Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  sorry

/-! ## Linearisation at the minimiser -/

theorem S14_linearization_expansions :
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
        (𝓝 (linDissForm W (μ : Measure (Torus d)) θ h)) := by
  sorry

theorem S14_linearized_minimum :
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
      min (lamG (lamShift lam) C) (ENNReal.ofReal (lam 1)) := by
  sorry

/-! ## Zero interaction and interactions of positive type -/

theorem S17_no_interaction :
  ∀ {d : ℕ} {V : Torus d → ℝ} {KV KW : ℝ} (hd : 1 ≤ d)
    (hyp : Hyp V (fun _ _ => 0) KV KW) (μ : ProbabilityMeasure (Torus d))
    (hμ : IsMinimizer V (fun _ _ => 0) μ),
    (∀ N : ℕ, 1 ≤ N → rAll V (fun _ _ => 0) N = rLS (μ : Measure (Torus d))) ∧
      rMs V (fun _ _ => 0) = rLS (μ : Measure (Torus d)) ∧
      rStar V (fun _ _ => 0) = rLS (μ : Measure (Torus d)) := by
  sorry

theorem S16_fourier_positive_type_limit :
  ∀ {d : ℕ} (hd : 1 ≤ d) (G : Torus d → ℝ) (hGs : IsSmoothT G)
    (hGe : ∀ x, G (-x) = G x) (hGk : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ (fourierCoeffT G k).re),
    rMs (fun _ => 0) (fun x y => G (x - y) - G 0) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll (fun _ => 0) (fun x y => G (x - y) - G 0) N) atTop
        (𝓝 (ENNReal.ofReal aCos)) := by
  sorry

/-! ## Strict separation for the cosine interaction on the circle -/

/-- At every positive coupling the unrestricted limit is 4π² and the symmetric limit is larger. -/
theorem S15_cosine_full_labeled_limit :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    rMs cosV (cosW κ) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll cosV (cosW κ) N) atTop (𝓝 (ENNReal.ofReal aCos)) ∧
      ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
      Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ))) := by
  sorry

theorem R08_prop_cosine :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    (∃ KV KW : ℝ, Hyp cosV (cosW κ) KV KW) ∧
    0 < ⨅ N ∈ {N : ℕ | 1 ≤ N}, rAll cosV (cosW κ) N ∧
    (∀ N : ℕ, 1 ≤ N → rAll cosV (cosW κ) N ≤ ENNReal.ofReal aCos) ∧
    ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
    Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ))) ∧
    rStar cosV (cosW κ) ≤ ENNReal.ofReal (aCos * min (1 + κ / 2) 4) := by
  sorry

/-- A nonnegative normalised weak solution on the circle has a strictly positive C² representative. -/
theorem E01_logarithmic_equation :
  ∀ {B : Torus 1 → ℝ} (hB : Continuous B) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {f : Torus 1 → ℝ} (hf : MemH1 (haar 1) f) (hf0 : ∀ᵐ x ∂haar 1, 0 ≤ f x)
    (hf1 : ∫ x, f x ^ 2 ∂haar 1 = 1)
    (hweak : ∀ φ : Torus 1 → ℝ, IsSmoothT φ →
      ∫ x, (weakGrad f x 0 * dpart_appA φ 0 x +
        f x * (B x - ℓ * Real.log (f x)) * φ x) ∂haar 1 = 0),
    ∃ g : Torus 1 → ℝ, g =ᵐ[haar 1] f ∧ (∀ x, 0 < g x) ∧
      ContDiff ℝ 2 (g ∘ liftT) ∧ (IsSmoothT B → IsSmoothT g) ∧
      ∀ x, Ex.dT (Ex.dT g) x = g x * (B x - ℓ * Real.log (g x)) := by
  sorry

/-- At unit coupling a smooth positive optimiser has Poincaré constant below the symmetric limit. -/
theorem NV01_nonvacuous :
  ∃ ρ : Torus 1 → ℝ,
    IsSmoothT ρ ∧ (∀ x, 0 < ρ x) ∧
    (∫ x, ρ x ∂haar 1 = 1) ∧
    0 < gap cosV (cosW 1) (densMeasure ρ) ∧
    dissipation cosV (cosW 1) ρ =
      2 * rStar cosV (cosW 1) * (gap cosV (cosW 1) (densMeasure ρ)).toENNReal ∧
    poincareConst (densMeasure ρ) < rStar cosV (cosW 1) := by
  sorry

/-- At this coupling the unrestricted and symmetric constants have distinct limits. -/
theorem NV01_prop82_applies :
  Tendsto (fun N => rAll cosV (cosW 1) N) atTop (𝓝 (rMs cosV (cosW 1))) ∧
    rMs cosV (cosW 1) < rStar cosV (cosW 1) ∧
    Tendsto (fun N => rSym cosV (cosW 1) N) atTop (𝓝 (rStar cosV (cosW 1))) := by
  sorry

/-! ## Bounds for the cosine interaction at finite particle number -/

theorem R40_cosine_defective :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) {f : Config N 1 → ℝ}
    (hf : MemH1C (gibbs cosV (cosW κ) N) f),
    ent (gibbs cosV (cosW κ) N) (fun X => f X ^ 2) ≤
      ENNReal.ofReal (2 / aCos) * energy cosV (cosW κ) N f +
        ENNReal.ofReal κ * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs cosV (cosW κ) N := by
  sorry

theorem R39_cosine_labeled_poincare :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    ENNReal.ofReal (aCos * max (Real.exp (-κ * N / 2)) (Real.exp (-2 * κ) - κ / N)) ≤
      lamAll cosV (cosW κ) N := by
  sorry

theorem R39_cosine_labeled_lsi :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    2 * ENNReal.ofReal aCos * lamAll cosV (cosW κ) N /
        (4 * lamAll cosV (cosW κ) N + ENNReal.ofReal ((2 * κ + 8) * aCos)) ≤
      rAll cosV (cosW κ) N := by
  sorry

theorem R39_cosine_uniform_all :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    ENNReal.ofReal (aCos * min (Real.exp (-2 * κ) / 2) (Real.exp (-κ ^ 2 * Real.exp (2 * κ))))
        ≤ ⨅ N ∈ {N : ℕ | 1 ≤ N}, lamAll cosV (cosW κ) N ∧
      0 < aCos * min (Real.exp (-2 * κ) / 2) (Real.exp (-κ ^ 2 * Real.exp (2 * κ))) ∧
      0 < ⨅ N ∈ {N : ℕ | 1 ≤ N}, rAll cosV (cosW κ) N := by
  sorry

theorem R43_cosine_labeled_constants :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N)
    (hNκ : 2 * κ * Real.exp (2 * κ) ≤ N),
    ENNReal.ofReal (aCos * Real.exp (-2 * κ) / 2) ≤ lamAll cosV (cosW κ) N ∧
      ENNReal.ofReal (aCos / (2 + (2 * κ + 8) * Real.exp (2 * κ))) ≤ rAll cosV (cosW κ) N := by
  sorry

theorem R43_cosine_labeled_lsi_rothaus :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    2 * ENNReal.ofReal aCos * lamAll cosV (cosW κ) N /
        (2 * lamAll cosV (cosW κ) N + ENNReal.ofReal ((κ + 2) * aCos)) ≤
      rAll cosV (cosW κ) N ∧
    (2 * κ * Real.exp (2 * κ) ≤ N →
      ENNReal.ofReal (aCos / (1 + (κ + 2) * Real.exp (2 * κ))) ≤ rAll cosV (cosW κ) N) := by
  sorry

theorem R43_bb_hypothesis_fails :
  ∀ {κ : ℝ} (hκ : 2 ≤ κ) {N : ℕ} (hN : 2 ≤ N),
    ¬ ∃ δ : Fin N → ℝ,
      ((κ / N) • (Matrix.of fun _ _ => (1 : ℝ)) + Matrix.diagonal δ).PosDef ∧
      ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ((κ / N) • (Matrix.of fun _ _ => (1 : ℝ)) + Matrix.diagonal δ)).PosDef := by
  sorry

/-! ## Dependence on the inverse temperature -/

theorem R37_physical_convention :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) {β : ℝ} (hβ : 0 < β),
    (∀ ρ : ProbabilityMeasure (Torus d),
      freeEnergy (fun x => β * V x) (fun x y => β * W x y) ρ =
        ((β : ℝ) : EReal) * physFreeEnergy β V W ρ) ∧
    (∀ ρ : Torus d → ℝ,
      dissipation (fun x => β * V x) (fun x y => β * W x y) ρ =
        ENNReal.ofReal (β ^ 2) * physDiss β V W ρ) ∧
    (⨅ ρ ∈ {ρ | Admissible (fun x => β * V x) (fun x y => β * W x y) ρ},
        physDiss β V W ρ / (physGap β V W (densMeasure ρ)).toENNReal) =
      2 * rStar (fun x => β * V x) (fun x y => β * W x y) / ENNReal.ofReal β ∧
    ∀ N : ℕ, 1 ≤ N →
      (⨅ ν ∈ {ν : Measure (Config N d) | IsProbabilityMeasure ν ∧ IsSymmetricMeasure ν ∧
          ν ≪ gibbs (fun x => β * V x) (fun x y => β * W x y) N ∧
          0 < klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) ∧
          klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) < ⊤},
        ENNReal.ofReal β⁻¹ * fisherInfoC ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) /
          klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N)) =
        2 * rSym (fun x => β * V x) (fun x y => β * W x y) N / ENNReal.ofReal β ∧
      (⨅ ν ∈ {ν : Measure (Config N d) | IsProbabilityMeasure ν ∧
          ν ≪ gibbs (fun x => β * V x) (fun x y => β * W x y) N ∧
          0 < klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) ∧
          klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) < ⊤},
        ENNReal.ofReal β⁻¹ * fisherInfoC ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N) /
          klDiv ν (gibbs (fun x => β * V x) (fun x y => β * W x y) N)) =
        2 * rAll (fun x => β * V x) (fun x y => β * W x y) N / ENNReal.ofReal β ∧
      2 * rAll (fun x => β * V x) (fun x y => β * W x y) N / ENNReal.ofReal β ≤
        2 * rSym (fun x => β * V x) (fun x y => β * W x y) N / ENNReal.ofReal β := by
  sorry

end SharpMeanFieldLSIChallenge
