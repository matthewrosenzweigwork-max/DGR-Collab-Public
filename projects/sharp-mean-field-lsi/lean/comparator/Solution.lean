import SharpSymmetricLSI.Statements.R01_Theorem_1_1
import SharpSymmetricLSI.Statements.R02_Prop_2_1
import SharpSymmetricLSI.Statements.R03_Prop_2_2
import SharpSymmetricLSI.Statements.R04_Prop_2_3
import SharpSymmetricLSI.Statements.R08_Prop_3_1
import SharpSymmetricLSI.Statements.R13_Lemma_4_1
import FullLabeledLSI.Statements.S01_Theorem_1_1
import FullLabeledLSI.Statements.S02_Prop_2_1
import FullLabeledLSI.Statements.S03_Prop_2_2
import FullLabeledLSI.Statements.S04_Prop_2_3
import FullLabeledLSI.Statements.S06_Lemma_2_5
import FullLabeledLSI.Statements.S07_Prop_3_1
import FullLabeledLSI.Statements.S08_Prop_3_2
import FullLabeledLSI.Statements.S09_Prop_3_3
import FullLabeledLSI.Statements.S10_Prop_3_4
import FullLabeledLSI.Statements.S12_Cor_8_1
import FullLabeledLSI.Statements.S13_Prop_8_2
import FullLabeledLSI.Statements.S14_Linearization
import FullLabeledLSI.Statements.S15_Cor_8_3
import FullLabeledLSI.Statements.S16_Cor_8_4
import FullLabeledLSI.Statements.S17_Remark_W0
import FullLabeledLSI.Statements.S26_Lemma_7_1
import SharpSymmetricLSI.Statements.R30_Gibbs_Compactness
import FullLabeledLSI.Nonvacuity.Prop82.Final

/-!
# Solutions for the independent sharp mean-field LSI challenge

The mathematical objects and target propositions are exactly those in
Challenge.lean. Imported original definitions replace the identical copies in
the challenge. Each target is discharged by its existing formalised proof.
No mathematical source file or previously proved theorem is changed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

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


/-! ## Verified proof targets -/

theorem R01_sharp_symmetric_lsi_limit : R01_sharp_symmetric_lsi_limit_statement := by
  exact @SharpLSI.sharp_symmetric_lsi_limit

theorem R01_equilibrium_of_rStar_pos : R01_equilibrium_of_rStar_pos_statement := by
  exact @SharpLSI.equilibrium_of_rStar_pos

theorem R01_sharp_symmetric_lsi_finiteN : R01_sharp_symmetric_lsi_finiteN_statement := by
  exact @SharpLSI.sharp_symmetric_lsi_finiteN

theorem R02_prop_equilibrium : R02_prop_equilibrium_statement := by
  exact @SharpLSI.prop_equilibrium

theorem R03_prop_defective : R03_prop_defective_statement := by
  exact @SharpLSI.prop_defective

theorem R04_prop_compactness : R04_prop_compactness_statement := by
  exact @SharpLSI.prop_compactness

theorem R04_prop_compactness_exists : R04_prop_compactness_exists_statement := by
  exact @SharpLSI.prop_compactness_exists

theorem R08_prop_cosine : R08_prop_cosine_statement := by
  exact @SharpLSI.prop_cosine

theorem R13_minimizers_regular : R13_minimizers_regular_statement := by
  exact @SharpLSI.minimizers_regular

theorem S01_full_labeled_lsi_limit : S01_full_labeled_lsi_limit_statement := by
  exact @SharpLSI.FL.full_labeled_lsi_limit

theorem S01_full_labeled_lsi_finiteN : S01_full_labeled_lsi_finiteN_statement := by
  exact @SharpLSI.FL.full_labeled_lsi_finiteN

theorem S01_rMs_eq_zero_of_rStar_eq_zero : S01_rMs_eq_zero_of_rStar_eq_zero_statement := by
  exact @SharpLSI.FL.rMs_eq_zero_of_rStar_eq_zero

theorem S02_upper_comparison : S02_upper_comparison_statement := by
  exact @SharpLSI.FL.upper_comparison

theorem S02_rMs_pos_le_rLS : S02_rMs_pos_le_rLS_statement := by
  exact @SharpLSI.FL.rMs_pos_le_rLS

theorem S02_rMs_eq_smooth_inf : S02_rMs_eq_smooth_inf_statement := by
  exact @SharpLSI.FL.rMs_eq_smooth_inf

theorem S03_prop_defective_all : S03_prop_defective_all_statement := by
  exact @SharpLSI.FL.prop_defective_all

theorem S04_prop_bounded : S04_prop_bounded_statement := by
  exact @SharpLSI.FL.prop_bounded

theorem S06_liminf_lamAll_ge : S06_liminf_lamAll_ge_statement := by
  exact @SharpLSI.FL.liminf_lamAll_ge

theorem S07_species_decomposition : S07_species_decomposition_statement := by
  exact @SharpLSI.FL.species_decomposition

theorem S08_product_recovery : S08_product_recovery_statement := by
  exact @SharpLSI.FL.product_recovery

theorem S08_le_rMs_of_uniform_defective : S08_le_rMs_of_uniform_defective_statement := by
  exact @SharpLSI.FL.le_rMs_of_uniform_defective

theorem S09_equilibrium_families : S09_equilibrium_families_statement := by
  exact @SharpLSI.FL.equilibrium_families

theorem S10_rMs_lower_bound : S10_rMs_lower_bound_statement := by
  exact @SharpLSI.FL.rMs_lower_bound

theorem S12_criterion_terms_finite : S12_criterion_terms_finite_statement := by
  exact @SharpLSI.FL.criterion_terms_finite

theorem S12_agreement_iff : S12_agreement_iff_statement := by
  exact @SharpLSI.FL.agreement_iff

theorem S12_agreement_smooth_suffices : S12_agreement_smooth_suffices_statement := by
  exact @SharpLSI.FL.agreement_smooth_suffices

theorem S12_agreement_necessary : S12_agreement_necessary_statement := by
  exact @SharpLSI.FL.agreement_necessary

theorem S13_quotient_optimizer_obstruction : S13_quotient_optimizer_obstruction_statement := by
  exact @SharpLSI.FL.quotient_optimizer_obstruction

theorem S14_linearization_expansions : S14_linearization_expansions_statement := by
  exact @SharpLSI.FL.linearization_expansions

theorem S14_linearized_minimum : S14_linearized_minimum_statement := by
  exact @SharpLSI.FL.linearized_minimum

theorem S15_cosine_full_labeled_limit : S15_cosine_full_labeled_limit_statement := by
  exact @SharpLSI.FL.cosine_full_labeled_limit

theorem S16_fourier_positive_type_limit : S16_fourier_positive_type_limit_statement := by
  exact @SharpLSI.FL.fourier_positive_type_limit

theorem S17_no_interaction : S17_no_interaction_statement := by
  exact @SharpLSI.FL.no_interaction

theorem S26_joint_rate : S26_joint_rate_statement := by
  exact @SharpLSI.FL.joint_rate

theorem S26_joint_replace : S26_joint_replace_statement := by
  exact @SharpLSI.FL.joint_replace

theorem R30_gibbs_compactness : R30_gibbs_compactness_statement := by
  exact @SharpLSI.gibbs_compactness

theorem NV01_nonvacuous : NV01_nonvacuous_statement := by
  exact @SharpLSI.FL.Prop82.nonvacuous

theorem NV01_prop82_applies : NV01_prop82_applies_statement := by
  exact @SharpLSI.FL.Prop82.prop82_applies

end SharpMeanFieldLSIChallenge
