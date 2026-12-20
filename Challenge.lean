module

public import Mathlib

/-!
# Sharp log Sobolev constants for mean-field Gibbs measures

We consider a system of particles on the unit flat torus. The theorem statements at the
end of this file give the limits of the log Sobolev constants with and without the symmetry
restriction on the observables. For a cosine interaction on the circle the two limits differ.

All definitions used in these statements appear below or come from Mathlib. Where the
original development uses separate files, we clear Lean’s cache of auxiliary lemmas between
groups of definitions to preserve the names of automatically generated proofs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

/-! ## The torus and particle configurations -/

section
open MeasureTheory
open scoped ContDiff
namespace SharpLSI

/-- The unit flat torus `𝕋^d = ℝ^d/ℤ^d`. -/
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

/-- Particle configurations `X_N = (x_1, …, x_N) ∈ (𝕋^d)^N`. -/
abbrev Config (N d : ℕ) := Fin N → Torus d

/-- The Haar measure on `ℝ/ℤ` (total mass `1`) is a probability measure. -/
instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The normalised Haar measure `m` on `𝕋^d`. -/
noncomputable abbrev haar (d : ℕ) : Measure (Torus d) := volume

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
coordinates. -/
def IsSymmetric {N d : ℕ} (f : Config N d → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (X : Config N d), f (X ∘ σ) = f X

end SharpLSI
end

/-! ## Weak derivatives and the Dirichlet integral -/

section
open MeasureTheory
open scoped ContDiff ENNReal
namespace SharpLSI
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g` is a weak gradient of `f` on the torus `𝕋^ι` (in the sense of distributions on the periodic lift). -/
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

/-! ## Entropy and variance -/

section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SharpLSI
section Ent
variable {α : Type*} [MeasurableSpace α]

open Classical in
/-- `Ent_P(u)`, in `ℝ≥0∞`. -/
noncomputable def ent (P : Measure α) (u : α → ℝ) : ℝ≥0∞ :=
  if Integrable u P then
    ∫⁻ x, ENNReal.ofReal ((∫ y, u y ∂P) * klFun (u x / ∫ y, u y ∂P)) ∂P
  else ⊤

/-- `Var_P(f)`, in `ℝ≥0∞`. -/
noncomputable abbrev var (P : Measure α) (f : α → ℝ) : ℝ≥0∞ := ProbabilityTheory.evariance f P

end Ent

end SharpLSI
end

/-! ## Hypotheses on the potentials -/

section
open MeasureTheory
open scoped ContDiff
namespace SharpLSI

/-- The second directional derivative `∂_ξ ∂_ξ φ (x)`. -/
noncomputable def secondDirDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (ξ : E) (x : E) : ℝ :=
  fderiv ℝ (fun y => fderiv ℝ φ y ξ) x ξ

/-- Hypotheses with constants `K_V`, `K_W`. -/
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

/-! ## Free energy and its minimum -/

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

/-- The mean-field free energy `F(ρ) = H(ρ|m) + ρ(V) + ½ W(ρ,ρ)`. -/
noncomputable def freeEnergy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  ((klDiv ρ (haar d) : ENNReal) : EReal) + ((potE V ρ + interE W ρ ρ / 2 : ℝ) : EReal)

/-- `F_* = inf_{𝒫(𝕋^d)} F`. -/
noncomputable def Fstar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : EReal :=
  ⨅ ρ : ProbabilityMeasure (Torus d), freeEnergy V W ρ

/-- The free-energy gap `G(ρ) = F(ρ) - F_*`. -/
noncomputable def gap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Measure (Torus d)) : EReal :=
  freeEnergy V W ρ - Fstar V W

end SharpLSI
end

/-! ## Dissipation -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open MeasureTheory
open scoped ENNReal
namespace SharpLSI
variable {d : ℕ}

/-- The measure `ρ m`, where `m` is normalised Haar measure. -/
noncomputable def densMeasure (ρ : Torus d → ℝ) : Measure (Torus d) :=
  (haar d).withDensity (fun x => ENNReal.ofReal (ρ x))

/-- `(W*ρ)(x) = ∫ W(x,y) dρ(y)` for a density `ρ`. -/
noncomputable def convDens (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) (x : Torus d) : ℝ :=
  ∫ y, W x y * ρ y ∂haar d

open Classical in
/-- We set `D(ρ) = ⊤` unless `√ρ ∈ H^1(m)` and `V + W*ρ` has a weak gradient. -/
noncomputable def dissipation (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρ : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρ x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρ y)) x k +
      Real.sqrt (ρ x) * weakGrad (fun y => V y + convDens W ρ y) x k) ^ 2) ∂haar d
  else ⊤

end SharpLSI
end

/-! ## The single-density variational problem -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open MeasureTheory
open scoped ENNReal
namespace SharpLSI
variable {d : ℕ}

/-- The admissible densities in the single-density problem. -/
def Admissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (ρ : Torus d → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂haar d = 1 ∧ MemH1 (haar d) (fun x => Real.sqrt (ρ x)) ∧
    0 < gap V W (densMeasure ρ)

/-- `r_*`. -/
noncomputable def rStar (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ ρ ∈ {ρ | Admissible V W ρ}, dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal)

end SharpLSI
end

/-! ## The Gibbs measure -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open MeasureTheory
namespace SharpLSI
variable {d : ℕ}

/-- The Hamiltonian `H_N`. -/
noncomputable def hamiltonian (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (X : Config N d) : ℝ :=
  ∑ i, V (X i) + 1 / (2 * (N : ℝ)) * ∑ i, ∑ j, W (X i) (X j)

/-- The partition function `Z_N = ∫ e^{-H_N} dm^{⊗N}`. -/
noncomputable def partitionFn (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ :=
  ∫ X : Config N d, Real.exp (-hamiltonian V W N X)

/-- The canonical Gibbs measure `P_N`. -/
noncomputable def gibbs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) :
    Measure (Config N d) :=
  (volume : Measure (Config N d)).withDensity
    (fun X => ENNReal.ofReal (Real.exp (-hamiltonian V W N X) / partitionFn V W N))

end SharpLSI
end

/-! ## The two particle constants -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open MeasureTheory
open scoped ENNReal
namespace SharpLSI
variable {d : ℕ}

/-- `ℰ_N(f) = ∫ ∑ᵢ |∇ᵢ f|² dP_N`. -/
noncomputable def energy (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ)
    (f : Config N d → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, ENNReal.ofReal (gradSqC f X) ∂gibbs V W N

/-- `r_N^sym`. -/
noncomputable def rSym (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧ IsSymmetric f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

/-- `r_N^all`: `r_N^sym` without the symmetry condition. -/
noncomputable def rAll (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (N : ℕ) : ℝ≥0∞ :=
  ⨅ f ∈ {f : Config N d → ℝ | MemH1C (gibbs V W N) f ∧
      0 < ent (gibbs V W N) (fun X => f X ^ 2)},
    2 * energy V W N f / ent (gibbs V W N) (fun X => f X ^ 2)

end SharpLSI
end

/-! ## The multispecies variational problem -/

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
open MeasureTheory InformationTheory
open scoped ENNReal
namespace SharpLSI.FL
variable {d : ℕ}

/-- A finite family of prescribed groups of labels: `q` groups, fractions `θ`, densities `ρ`. -/
structure Family (d : ℕ) where
  /-- The number of groups. -/
  q : ℕ
  /-- The fractions `θₐ`. -/
  θ : Fin q → ℝ
  /-- The one-particle densities `ρₐ` with respect to Haar measure. -/
  ρ : Fin q → Torus d → ℝ

/-- The average density `ρ̄ = ∑ₐ θₐ ρₐ`. -/
noncomputable def Family.bar (F : Family d) (x : Torus d) : ℝ :=
  ∑ a, F.θ a * F.ρ a x

/-- An admissible finite family: positive fractions summing to one,
probability densities `ρₐ` with `√ρₐ ∈ H^1(m)`. -/
def Family.Admissible (F : Family d) : Prop :=
  (∀ a, 0 < F.θ a) ∧ ∑ a, F.θ a = 1 ∧
    ∀ a, (∀ x, 0 ≤ F.ρ a x) ∧ ∫ x, F.ρ a x ∂haar d = 1 ∧
      MemH1 (haar d) (fun x => Real.sqrt (F.ρ a x))

/-- The multispecies free-energy gap `G_θ(ρ)`. -/
noncomputable def msGap (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : EReal :=
  ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (haar d) : ℝ≥0∞) : EReal) +
    ((potE V (densMeasure F.bar) +
        interE W (densMeasure F.bar) (densMeasure F.bar) / 2 : ℝ) : EReal) - Fstar V W

open Classical in
/-- The contribution of one species: `∫ |2∇√ρₐ + √ρₐ ∇(V + W*ρ̄)|² dm`, `⊤` unless `√ρₐ ∈ H^1(m)`
and `V + W*ρ̄` has a weak gradient (the convention of `dissipation`). -/
noncomputable def speciesDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ)
    (ρa ρbar : Torus d → ℝ) : ℝ≥0∞ :=
  if MemH1 (haar d) (fun x => Real.sqrt (ρa x)) ∧
      HasWeakGrad (fun x => V x + convDens W ρbar x) then
    ∫⁻ x, ENNReal.ofReal (∑ k, (2 * weakGrad (fun y => Real.sqrt (ρa y)) x k +
      Real.sqrt (ρa x) * weakGrad (fun y => V y + convDens W ρbar y) x k) ^ 2) ∂haar d
  else ⊤

/-- The multispecies dissipation `D_θ(ρ)`. -/
noncomputable def msDiss (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) :
    ℝ≥0∞ :=
  ∑ a, ENNReal.ofReal (F.θ a) * speciesDiss V W (F.ρ a) F.bar

/-- We restrict the quotient to admissible families with positive free-energy gap. -/
def MsAdmissible (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) (F : Family d) : Prop :=
  F.Admissible ∧ 0 < msGap V W F

/-- `r_ms`. -/
noncomputable def rMs (V : Torus d → ℝ) (W : Torus d → Torus d → ℝ) : ℝ≥0∞ :=
  ⨅ F ∈ {F : Family d | MsAdmissible V W F},
    msDiss V W F / (2 * (msGap V W F).toENNReal)

end SharpLSI.FL
end

/-! ## The one-particle Poincaré constant -/

section
open MeasureTheory
open scoped ENNReal
namespace SharpLSI.FL
variable {d : ℕ}

/-- The Poincaré constant of a probability measure `ρ` on `𝕋^d`. -/
noncomputable def poincareConst (ρ : Measure (Torus d)) : ℝ≥0∞ :=
  ⨅ h ∈ {h : Torus d → ℝ | MemH1 ρ h ∧ 0 < var ρ h}, dirichlet ρ h / var ρ h

end SharpLSI.FL
end

/-! ## The cosine interaction on the circle -/

section
open MeasureTheory
open scoped Real
namespace SharpLSI

/-- `e^{2πix}` on `𝕋`. -/
noncomputable def expT (x : Torus 1) : ℂ := fourier 1 (x 0)

/-- `g(x) = cos(2πx)`. -/
noncomputable def gCos (x : Torus 1) : ℝ := (expT x).re

/-- `V = 0`. -/
def cosV : Torus 1 → ℝ := fun _ => 0

/-- `W_κ(x,y) = κ(cos(2π(x-y)) - 1)`. -/
noncomputable def cosW (κ : ℝ) (x y : Torus 1) : ℝ := κ * (gCos (x - y) - 1)

end SharpLSI
end

/-! ## The two limits and their strict separation -/

open MeasureTheory Filter Topology
open scoped ENNReal
open SharpLSI SharpLSI.FL

namespace SharpMeanFieldLSIChallenge

/-- For symmetric observables the limiting log Sobolev constant is the single-density infimum. -/
theorem R01_sharp_symmetric_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  sorry

/-- Without the symmetry restriction the limit is the infimum over all finite families of densities. -/
theorem S01_full_labeled_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) := by
  sorry

/-- For the cosine interaction at unit coupling, a smooth positive density attains the single-density
infimum, and its Poincaré constant is strictly smaller than this infimum. -/
theorem NV01_nonvacuous :
  ∃ ρ : Torus 1 → ℝ,
    IsSmoothT ρ ∧ (∀ x, 0 < ρ x) ∧
    (∫ x, ρ x ∂haar 1 = 1) ∧
    0 < gap cosV (cosW 1) (densMeasure ρ) ∧
    dissipation cosV (cosW 1) ρ =
      2 * rStar cosV (cosW 1) * (gap cosV (cosW 1) (densMeasure ρ)).toENNReal ∧
    poincareConst (densMeasure ρ) < rStar cosV (cosW 1) := by
  sorry

/-- For this same interaction, the unrestricted limiting constant is strictly smaller than the
symmetric limiting constant. -/
theorem NV01_prop82_applies :
  Tendsto (fun N => rAll cosV (cosW 1) N) atTop (𝓝 (rMs cosV (cosW 1))) ∧
    rMs cosV (cosW 1) < rStar cosV (cosW 1) ∧
    Tendsto (fun N => rSym cosV (cosW 1) N) atTop (𝓝 (rStar cosV (cosW 1))) := by
  sorry

end SharpMeanFieldLSIChallenge
