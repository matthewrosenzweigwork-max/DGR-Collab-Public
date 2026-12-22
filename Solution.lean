module

public import FullLabeledLSI.ManuscriptImports
public import SharpSymmetricLSI.ManuscriptComparison
public import FullLabeledLSI.ManuscriptRecovery
public import FullLabeledLSI.ManuscriptSharpness
public import FullLabeledLSI.ManuscriptRegularity
public import FullLabeledLSI.Statements.S11_Cor_5_6

/-! # Sharp log Sobolev constants for mean-field Gibbs measures -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal NNReal Real ContDiff ComplexConjugate
open SharpLSI SharpLSI.FL

namespace SharpMeanFieldLSIChallenge

/-! ## Sharp limits and eventual inequalities -/

/-- The limiting constant for symmetric observables is the single-density infimum. -/
theorem R01_sharp_symmetric_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  exact @SharpLSI.sharp_symmetric_lsi_limit

/-- For unrestricted observables the limit is the infimum over all finite families of densities. -/
theorem S01_full_labeled_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) := by
  exact @SharpLSI.FL.full_labeled_lsi_limit

theorem R01_sharp_symmetric_lsi_finiteN :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rStar V W →
      ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f → IsSymmetric f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f := by
  exact @SharpLSI.sharp_symmetric_lsi_finiteN

theorem S01_full_labeled_lsi_finiteN :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    0 < rMs V W ∧
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
      ∃ Nr : ℕ, ∀ N : ℕ, Nr ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤ ENNReal.ofReal (2 / r) * energy V W N f := by
  exact @SharpLSI.FL.full_labeled_lsi_finiteN

theorem S01_rMs_eq_zero_of_rStar_eq_zero :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ}
    {KV KW : ℝ} (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : rStar V W = 0),
    rMs V W = 0 := by
  exact @SharpLSI.FL.rMs_eq_zero_of_rStar_eq_zero

/-! ## Decomposition, recovery, and smooth approximation -/

theorem S07_species_decomposition :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    msGap V W F = gap V W (densMeasure F.bar) +
      ((∑ a, ENNReal.ofReal (F.θ a) * klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) : ℝ≥0∞) :
        EReal) ∧
    msDiss V W F = dissipation V W F.bar + ∑ a, ENNReal.ofReal (F.θ a) * relFisher (F.ρ a) F.bar ∧
    0 ≤ msGap V W F := by
  exact @SharpLSI.FL.species_decomposition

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
  exact @SharpLSI.FL.product_recovery_full

theorem R35_rStar_eq_smooth_inf :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rStar V W = ⨅ ρ ∈ {ρ | Admissible V W ρ ∧ IsSmoothT ρ ∧ ∀ x, 0 < ρ x},
      dissipation V W ρ / (2 * (gap V W (densMeasure ρ)).toENNReal) := by
  intro d V W KV KW hd hyp
  exact (SharpLSI.rStar_smooth_approx hd hyp).1

theorem S02_rMs_eq_smooth_inf :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rMs V W = ⨅ F ∈ {F : Family d | MsAdmissible V W F ∧
        ∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x},
      msDiss V W F / (2 * (msGap V W F).toENNReal) := by
  exact @SharpLSI.FL.rMs_eq_smooth_inf

theorem S02_upper_comparison :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    limsup (fun N => rAll V W N) atTop ≤ rMs V W ∧ rMs V W ≤ rStar V W := by
  exact @SharpLSI.FL.upper_comparison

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
  exact @SharpLSI.minimizers_regular

theorem R01_equilibrium_of_rStar_pos :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    (∃! μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ) ∧
    ∀ μ : ProbabilityMeasure (Torus d), IsMinimizer V W μ →
      (∃ p, HasPosLipDensity μ p) ∧
      ∀ h : Torus d → ℝ, MemL20 μ h → ¬ (h =ᵐ[(μ : Measure (Torus d))] 0) →
        0 < secondVar W μ h := by
  exact @SharpLSI.equilibrium_of_rStar_pos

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
  exact @SharpLSI.prop_equilibrium

theorem S02_rMs_pos_le_rLS :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    0 < rMs V W ∧ rMs V W ≤ rLS (μ : Measure (Torus d)) := by
  exact @SharpLSI.FL.rMs_pos_le_rLS

/-- Restricting the mean density to the minimiser gives its one-particle log Sobolev constant. -/
theorem S09_equilibrium_families :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ),
    (⨅ F ∈ {F : Family d | MsAdmissible V W F ∧ densMeasure F.bar = (μ : Measure (Torus d))},
      msDiss V W F / (2 * (msGap V W F).toENNReal)) = rLS (μ : Measure (Torus d)) := by
  exact @SharpLSI.FL.equilibrium_families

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
  exact @SharpLSI.FL.rMs_lower_bound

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
  exact @SharpLSI.prop_defective

theorem S03_prop_defective_all :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W),
    ∀ r : ℝ, 0 < r → ENNReal.ofReal r < rMs V W →
      ∃ B : NNReal, ∀ N : ℕ, 1 ≤ N → ∀ f : Config N d → ℝ,
        MemH1C (gibbs V W N) f →
          ent (gibbs V W N) (fun X => f X ^ 2) ≤
            ENNReal.ofReal (2 / r) * energy V W N f +
              (B : ℝ≥0∞) * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs V W N := by
  exact @SharpLSI.FL.prop_defective_all

theorem R03_le_rStar_of_uniform_defective :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      IsSymmetricMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C),
    ENNReal.ofReal r ≤ rStar V W := by
  exact @SharpLSI.le_rStar_of_uniform_defective

theorem S08_le_rMs_of_uniform_defective :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C),
    ENNReal.ofReal r ≤ rMs V W := by
  exact @SharpLSI.FL.le_rMs_of_uniform_defective

theorem S11_defective_optimal :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    rMs V W = ⨆ r ∈ {r : ℝ | UniformDefectiveRate V W r}, ENNReal.ofReal r := by
  exact @SharpLSI.FL.defective_optimal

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
  exact @SharpLSI.symmetric_bounded_comparison

theorem S04_prop_bounded :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    BoundedComparison V W (bRate (μ : Measure (Torus d)) lam C) := by
  exact @SharpLSI.FL.prop_bounded

theorem R04_symmetric_poincare_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    rStar V W ≤ lamG (lamShift lam) C ∧
      Tendsto (fun N => lamSym V W N) atTop (𝓝 (lamG (lamShift lam) C)) := by
  intro d V W KV KW hd hyp hr μ hμ e lam he C hC
  obtain ⟨⟨γ, hγ⟩, hG⟩ := (((SharpLSI.prop_compactness hd hyp hr μ hμ).2 e lam he).2 C hC)
  exact ⟨(hG γ hγ).1, (hG γ hγ).2.2.2⟩

theorem S06_liminf_lamAll_ge :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (e : ℕ → Torus d → ℝ) (lam : ℕ → ℝ) (he : IsRefEigenbasis (μ : Measure (Torus d)) e lam)
    (C : ℕ → ℕ → ℝ) (hC : IsInverseOfIPlus (Tmat W μ e) C),
    bRate (μ : Measure (Torus d)) lam C ≤ liminf (fun N => lamAll V W N) atTop := by
  exact @SharpLSI.FL.liminf_lamAll_ge

/-! ## When the two limits agree -/

theorem S12_criterion_terms_finite :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (F : Family d) (hF : F.Admissible),
    rStar V W < ⊤ ∧ dissipation V W F.bar < ⊤ ∧ gap V W (densMeasure F.bar) < ⊤ ∧
      ⊥ < gap V W (densMeasure F.bar) ∧
      ∀ a, relFisher (F.ρ a) F.bar < ⊤ ∧ klDiv (densMeasure (F.ρ a)) (densMeasure F.bar) < ⊤ := by
  exact @SharpLSI.FL.criterion_terms_finite

theorem S12_agreement_iff :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)) ↔
      ∀ F : Family d, F.Admissible → AgreementCriterion V W F := by
  exact @SharpLSI.FL.agreement_iff

theorem S12_agreement_smooth_suffices :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    (∀ F : Family d, F.Admissible → AgreementCriterion V W F) ↔
      ∀ F : Family d, F.Admissible → (∀ a, IsSmoothT (F.ρ a) ∧ ∀ x, 0 < F.ρ a x) →
        AgreementCriterion V W F := by
  exact @SharpLSI.FL.agreement_smooth_suffices

theorem S12_agreement_necessary :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (hr : 0 < rStar V W)
    (μ : ProbabilityMeasure (Torus d)) (hμ : IsMinimizer V W μ)
    (hagree : ∃ L : ℝ≥0∞, Tendsto (fun N => rAll V W N) atTop (𝓝 L) ∧
        Tendsto (fun N => rSym V W N) atTop (𝓝 L)),
    rStar V W ≤ rLS (μ : Measure (Torus d)) := by
  exact @SharpLSI.FL.agreement_necessary

/-- A sufficiently small Poincaré constant at an optimiser forces strict separation. -/
theorem S13_quotient_optimizer_obstruction :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (ρ : Torus d → ℝ) (hρs : IsSmoothT ρ)
    (hρp : ∀ x, 0 < ρ x) (hρ1 : ∫ x, ρ x ∂haar d = 1) (hG : 0 < gap V W (densMeasure ρ))
    (hatt : dissipation V W ρ = 2 * rStar V W * (gap V W (densMeasure ρ)).toENNReal)
    (hP : poincareConst (densMeasure ρ) < rStar V W),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) ∧ rMs V W < rStar V W ∧
      Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  exact @SharpLSI.FL.quotient_optimizer_obstruction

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
  exact @SharpLSI.FL.linearization_expansions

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
  exact @SharpLSI.FL.linearized_minimum

/-! ## Zero interaction and interactions of positive type -/

theorem S17_no_interaction :
  ∀ {d : ℕ} {V : Torus d → ℝ} {KV KW : ℝ} (hd : 1 ≤ d)
    (hyp : Hyp V (fun _ _ => 0) KV KW) (μ : ProbabilityMeasure (Torus d))
    (hμ : IsMinimizer V (fun _ _ => 0) μ),
    (∀ N : ℕ, 1 ≤ N → rAll V (fun _ _ => 0) N = rLS (μ : Measure (Torus d))) ∧
      rMs V (fun _ _ => 0) = rLS (μ : Measure (Torus d)) ∧
      rStar V (fun _ _ => 0) = rLS (μ : Measure (Torus d)) := by
  exact @SharpLSI.FL.no_interaction

theorem S16_fourier_positive_type_limit :
  ∀ {d : ℕ} (hd : 1 ≤ d) (G : Torus d → ℝ) (hGs : IsSmoothT G)
    (hGe : ∀ x, G (-x) = G x) (hGk : ∀ k : Fin d → ℤ, k ≠ 0 → 0 ≤ (fourierCoeffT G k).re),
    rMs (fun _ => 0) (fun x y => G (x - y) - G 0) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll (fun _ => 0) (fun x y => G (x - y) - G 0) N) atTop
        (𝓝 (ENNReal.ofReal aCos)) := by
  exact @SharpLSI.FL.fourier_positive_type_limit

/-! ## Strict separation for the cosine interaction on the circle -/

/-- At every positive coupling the unrestricted limit is 4π² and the symmetric limit is larger. -/
theorem S15_cosine_full_labeled_limit :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    rMs cosV (cosW κ) = ENNReal.ofReal aCos ∧
      Tendsto (fun N => rAll cosV (cosW κ) N) atTop (𝓝 (ENNReal.ofReal aCos)) ∧
      ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
      Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ))) := by
  exact @SharpLSI.FL.cosine_full_labeled_limit

theorem R08_prop_cosine :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    (∃ KV KW : ℝ, Hyp cosV (cosW κ) KV KW) ∧
    0 < ⨅ N ∈ {N : ℕ | 1 ≤ N}, rAll cosV (cosW κ) N ∧
    (∀ N : ℕ, 1 ≤ N → rAll cosV (cosW κ) N ≤ ENNReal.ofReal aCos) ∧
    ENNReal.ofReal aCos < rStar cosV (cosW κ) ∧
    Tendsto (fun N => rSym cosV (cosW κ) N) atTop (𝓝 (rStar cosV (cosW κ))) ∧
    rStar cosV (cosW κ) ≤ ENNReal.ofReal (aCos * min (1 + κ / 2) 4) := by
  exact @SharpLSI.prop_cosine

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
  exact @SharpLSI.FL.logarithmic_equation

/-- At unit coupling a smooth positive optimiser has Poincaré constant below the symmetric limit. -/
theorem NV01_nonvacuous :
  ∃ ρ : Torus 1 → ℝ,
    IsSmoothT ρ ∧ (∀ x, 0 < ρ x) ∧
    (∫ x, ρ x ∂haar 1 = 1) ∧
    0 < gap cosV (cosW 1) (densMeasure ρ) ∧
    dissipation cosV (cosW 1) ρ =
      2 * rStar cosV (cosW 1) * (gap cosV (cosW 1) (densMeasure ρ)).toENNReal ∧
    poincareConst (densMeasure ρ) < rStar cosV (cosW 1) := by
  exact @SharpLSI.FL.Prop82.nonvacuous

/-- At this coupling the unrestricted and symmetric constants have distinct limits. -/
theorem NV01_prop82_applies :
  Tendsto (fun N => rAll cosV (cosW 1) N) atTop (𝓝 (rMs cosV (cosW 1))) ∧
    rMs cosV (cosW 1) < rStar cosV (cosW 1) ∧
    Tendsto (fun N => rSym cosV (cosW 1) N) atTop (𝓝 (rStar cosV (cosW 1))) := by
  exact @SharpLSI.FL.Prop82.prop82_applies

/-! ## Bounds for the cosine interaction at finite particle number -/

theorem R40_cosine_defective :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N) {f : Config N 1 → ℝ}
    (hf : MemH1C (gibbs cosV (cosW κ) N) f),
    ent (gibbs cosV (cosW κ) N) (fun X => f X ^ 2) ≤
      ENNReal.ofReal (2 / aCos) * energy cosV (cosW κ) N f +
        ENNReal.ofReal κ * ∫⁻ X, ENNReal.ofReal (f X ^ 2) ∂gibbs cosV (cosW κ) N := by
  exact @SharpLSI.cosine_defective

theorem R39_cosine_labeled_poincare :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    ENNReal.ofReal (aCos * max (Real.exp (-κ * N / 2)) (Real.exp (-2 * κ) - κ / N)) ≤
      lamAll cosV (cosW κ) N := by
  exact @SharpLSI.cosine_labeled_poincare

theorem R39_cosine_labeled_lsi :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    2 * ENNReal.ofReal aCos * lamAll cosV (cosW κ) N /
        (4 * lamAll cosV (cosW κ) N + ENNReal.ofReal ((2 * κ + 8) * aCos)) ≤
      rAll cosV (cosW κ) N := by
  exact @SharpLSI.cosine_labeled_lsi

theorem R39_cosine_uniform_all :
  ∀ {κ : ℝ} (hκ : 0 < κ),
    ENNReal.ofReal (aCos * min (Real.exp (-2 * κ) / 2) (Real.exp (-κ ^ 2 * Real.exp (2 * κ))))
        ≤ ⨅ N ∈ {N : ℕ | 1 ≤ N}, lamAll cosV (cosW κ) N ∧
      0 < aCos * min (Real.exp (-2 * κ) / 2) (Real.exp (-κ ^ 2 * Real.exp (2 * κ))) ∧
      0 < ⨅ N ∈ {N : ℕ | 1 ≤ N}, rAll cosV (cosW κ) N := by
  exact @SharpLSI.cosine_uniform_all

theorem R43_cosine_labeled_constants :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N)
    (hNκ : 2 * κ * Real.exp (2 * κ) ≤ N),
    ENNReal.ofReal (aCos * Real.exp (-2 * κ) / 2) ≤ lamAll cosV (cosW κ) N ∧
      ENNReal.ofReal (aCos / (2 + (2 * κ + 8) * Real.exp (2 * κ))) ≤ rAll cosV (cosW κ) N := by
  exact @SharpLSI.cosine_labeled_constants

theorem R43_cosine_labeled_lsi_rothaus :
  ∀ {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (hN : 1 ≤ N),
    2 * ENNReal.ofReal aCos * lamAll cosV (cosW κ) N /
        (2 * lamAll cosV (cosW κ) N + ENNReal.ofReal ((κ + 2) * aCos)) ≤
      rAll cosV (cosW κ) N ∧
    (2 * κ * Real.exp (2 * κ) ≤ N →
      ENNReal.ofReal (aCos / (1 + (κ + 2) * Real.exp (2 * κ))) ≤ rAll cosV (cosW κ) N) := by
  exact @SharpLSI.cosine_labeled_lsi_rothaus

theorem R43_bb_hypothesis_fails :
  ∀ {κ : ℝ} (hκ : 2 ≤ κ) {N : ℕ} (hN : 2 ≤ N),
    ¬ ∃ δ : Fin N → ℝ,
      ((κ / N) • (Matrix.of fun _ _ => (1 : ℝ)) + Matrix.diagonal δ).PosDef ∧
      ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) -
        ((κ / N) • (Matrix.of fun _ _ => (1 : ℝ)) + Matrix.diagonal δ)).PosDef := by
  exact @SharpLSI.bb_hypothesis_fails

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
  exact @SharpLSI.physical_convention

end SharpMeanFieldLSIChallenge
