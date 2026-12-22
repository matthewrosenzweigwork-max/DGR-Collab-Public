module

public import FullLabeledLSI.Statements.S01_Theorem_1_1
public import FullLabeledLSI.Statements.S04_Prop_2_3
public import FullLabeledLSI.Statements.S14_Linearization
public import FullLabeledLSI.Defs.F07_Sanity
public import SharpSymmetricLSI.Defs.D12_Cosine

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace SharpLSI.FL
namespace Ex

/-- Haar measure on the circle as a probability measure (the uniform density `m`). -/
noncomputable def haarPM : ProbabilityMeasure (Torus 1) := ⟨haar 1, haar_isProbabilityMeasure 1⟩

/-- `V = 0`. -/
def zeroV : Torus 1 → ℝ := fun _ => 0

/-- `cos(2π k x)` on `𝕋 = 𝕋^1` (real part of `e^{2πikx}`). -/
noncomputable def cosMode (k : ℕ) (x : Torus 1) : ℝ := (fourier (k : ℤ) (x 0)).re

/-- `C(x) = 2a cos(2π k x)` (9.9), (9.12) and, with `k = 2`, the kernel of Proposition 9.4. -/
noncomputable def harmKernel (k : ℕ) (a : ℝ) (x : Torus 1) : ℝ := 2 * a * cosMode k x

/-- `W(x,y) = C(0) - C(x-y)` (9.1). -/
def attrW (C : Torus 1 → ℝ) (x y : Torus 1) : ℝ := C 0 - C (x - y)

/-- The Poisson-type kernel of (9.28):
`C(x) = 16 ((1-r²)/(1-2r cos(4πx)+r²) - 1)`, `r = 1/100`. -/
noncomputable def poissonKernel (x : Torus 1) : ℝ :=
  16 * ((1 - (1 / 100 : ℝ) ^ 2) / (1 - 2 * (1 / 100 : ℝ) * cosMode 2 x + (1 / 100 : ℝ) ^ 2) - 1)

/-- A representative in `ℝ` of a point of the circle (used only to differentiate periodic functions). -/
noncomputable def rep (x : Torus 1) : ℝ := (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) (x 0)).choose

/-- Classical derivative of a function on the circle, read through its periodic lift. -/
noncomputable def dT (f : Torus 1 → ℝ) (x : Torus 1) : ℝ :=
  deriv (fun t : ℝ => f (liftT (fun _ : Fin 1 => t))) (rep x)

/-- `(g * ρ)(x) = ∫ g(x-y) ρ(y) dm(y)` for a density `ρ`. -/
noncomputable def convT (g ρ : Torus 1 → ℝ) (x : Torus 1) : ℝ := ∫ y, g (x - y) * ρ y ∂haar 1

/-- `λ_G` of the interaction `W` at Haar measure equals `v`, for every reference eigenbasis and
inverse covariance, and such data exist (so the statement is not vacuous). -/
def LamGValue (W : Torus 1 → Torus 1 → ℝ) (v : ℝ≥0∞) : Prop :=
  (∃ (e : ℕ → Torus 1 → ℝ) (lam : ℕ → ℝ) (C : ℕ → ℕ → ℝ),
      IsRefEigenbasis (haar 1) e lam ∧ IsInverseOfIPlus (Tmat W (haar 1) e) C) ∧
    ∀ (e : ℕ → Torus 1 → ℝ) (lam : ℕ → ℝ) (C : ℕ → ℕ → ℝ),
      IsRefEigenbasis (haar 1) e lam → IsInverseOfIPlus (Tmat W (haar 1) e) C →
        lamG (lamShift lam) C = v

/-- The shared conclusion of Propositions 9.2, 9.4, 9.7 (the common value `ℓ` of `r_ms`, `r_*`,
`λ_G`) together with the equality of the two particle limits (Theorem 1.1, the symmetric limit,
and the remark closing Section 9.2). -/
def AgreementAt (W : Torus 1 → Torus 1 → ℝ) (ℓ : ℝ) : Prop :=
  rMs zeroV W = ENNReal.ofReal ℓ ∧ rStar zeroV W = ENNReal.ofReal ℓ ∧
    LamGValue W (ENNReal.ofReal ℓ) ∧
    Tendsto (fun N => rAll zeroV W N) atTop (𝓝 (ENNReal.ofReal ℓ)) ∧
    Tendsto (fun N => rSym zeroV W N) atTop (𝓝 (ENNReal.ofReal ℓ))

/-- Haar measure is the unique free-energy minimizer. -/
def HaarUniqueMinimizer (W : Torus 1 → Torus 1 → ℝ) : Prop :=
  IsMinimizer zeroV W haarPM ∧ ∀ μ : ProbabilityMeasure (Torus 1), IsMinimizer zeroV W μ → μ = haarPM

/-- The deficit `D_θ - 2r G_θ` of a finite family, in real form (finite for admissible families by
`msGap_msDiss_lt_top`). -/
noncomputable def deficit (W : Torus 1 → Torus 1 → ℝ) (r : ℝ) (F : Family 1) : ℝ :=
  (msDiss zeroV W F).toReal - 2 * r * (msGap zeroV W F).toReal

/-- The functional `S_{r,A}(f) = 4∫|f'|² dm + ∫ A f² dm - 2r H(f²|m)` of (9.20). -/
noncomputable def sFunctional (r : ℝ) (A : Torus 1 → ℝ) (f : Torus 1 → ℝ) : ℝ :=
  4 * ∫ x, weakGrad f x 0 ^ 2 ∂haar 1 + ∫ x, A x * f x ^ 2 ∂haar 1 -
    2 * r * (klDiv (densMeasure (fun x => f x ^ 2)) (haar 1)).toReal

/-- `f` is a minimizer of `S_{r,A}` over `f ≥ 0`, `f ∈ H¹(m)`, `∫ f² dm = 1`. -/
def IsSMin (r : ℝ) (A : Torus 1 → ℝ) (f : Torus 1 → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ MemH1 (haar 1) f ∧ ∫ x, f x ^ 2 ∂haar 1 = 1 ∧
    ∀ g : Torus 1 → ℝ, (∀ x, 0 ≤ g x) → MemH1 (haar 1) g → ∫ x, g x ^ 2 ∂haar 1 = 1 →
      sFunctional r A f ≤ sFunctional r A g

/-- A finite signed measure `α - β` is encoded by a pair of finite measures (`α`, `β`); this is the
Fourier coefficient `σ̂(n) = ∫ e^{-2πinx} d(α-β)`. -/
noncomputable def sigmaHat (α β : Measure (Torus 1)) (n : ℤ) : ℂ :=
  ∫ x, fourier (-n) (x 0) ∂α - ∫ x, fourier (-n) (x 0) ∂β

/-- `Q_C(σ) = ∑_{k≠0} 4π²k² Ĉ(k) |σ̂(k)|²` (9.15), for a pair `(α, β)` encoding `σ = α - β`;
`Ĉ(k) = ∫ C e^{-2πikx} dm`. -/
noncomputable def QC (C : Torus 1 → ℝ) (α β : Measure (Torus 1)) : ℝ :=
  ∑' n : {n : ℤ // n ≠ 0},
    aCos * (n.1 : ℝ) ^ 2 * (∫ x, fourier (-n.1) (x 0) * (C x : ℂ) ∂haar 1).re *
      Complex.normSq (sigmaHat α β n.1)

/-- Evaluate `∫ f d(α - β)`. -/
noncomputable def intS (f : Torus 1 → ℝ) (α β : Measure (Torus 1)) : ℝ := ∫ x, f x ∂α - ∫ x, f x ∂β

/-- `(g * σ)(x) = ∫ g(x-y) dσ(y)` for `σ = α - β`. -/
noncomputable def convS (g : Torus 1 → ℝ) (α β : Measure (Torus 1)) (x : Torus 1) : ℝ :=
  intS (fun y => g (x - y)) α β

/-- The interaction contribution `𝒰_ℓ(ρ)` of (9.14), extended to `ρ = α - β` by polynomial
expansion: `2∫ C''*ρ dρ + ∫ |C'*ρ|² dρ + ℓ ∫ C*ρ dρ`. -/
noncomputable def Uint (C : Torus 1 → ℝ) (ℓ : ℝ) (α β : Measure (Torus 1)) : ℝ :=
  2 * intS (fun x => convS (dT (dT C)) α β x) α β + intS (fun x => convS (dT C) α β x ^ 2) α β +
    ℓ * intS (fun x => convS C α β x) α β

/-- Second derivative at `s = 0⁺` of `s ↦ 𝒰_ℓ(ρ + sσ)` for `ρ` a probability and `σ = α₁ - β₁`:
the Hessian `𝒰_ℓ''(ρ)[σ,σ]` of (9.15). -/
noncomputable def UintHess (C : Torus 1 → ℝ) (ℓ : ℝ) (ρ α₁ β₁ : Measure (Torus 1)) : ℝ :=
  iteratedDerivWithin 2
    (fun s : ℝ => Uint C ℓ (ρ + ENNReal.ofReal s • α₁) (ENNReal.ofReal s • β₁)) (Set.Ici 0) 0

/-- Concavity of `𝒰_ℓ` on probability measures, along mixtures. -/
def UintConcave (C : Torus 1 → ℝ) (ℓ : ℝ) : Prop :=
  ∀ (ρ₀ ρ₁ : Measure (Torus 1)), IsProbabilityMeasure ρ₀ → IsProbabilityMeasure ρ₁ →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * Uint C ℓ ρ₀ 0 + t * Uint C ℓ ρ₁ 0 ≤
        Uint C ℓ (ENNReal.ofReal (1 - t) • ρ₀ + ENNReal.ofReal t • ρ₁) 0

/-- Smooth, even, mean-zero kernel `C` (standing hypotheses of Section 9.4). -/
structure GoodKernel (C : Torus 1 → ℝ) : Prop where
  smooth : IsSmoothT C
  even : ∀ x, C (-x) = C x
  meanZero : ∫ x, C x ∂haar 1 = 0

end Ex
end SharpLSI.FL
