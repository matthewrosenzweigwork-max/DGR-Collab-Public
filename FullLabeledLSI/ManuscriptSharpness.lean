module

public import SharpSymmetricLSI.Statements.R06_Upper_Bound
public import SharpSymmetricLSI.Statements.R35_Appendix_A1
public import SharpSymmetricLSI.Paper.Sec5_2

@[expose] public section

/-! # Sharpness of the symmetric defective inequality, end of Section 3 -/

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace SharpLSI

variable {d : ℕ}

/-- A defective inequality with a uniform additive constant on symmetric probability
measures has rate at most the single-density variational constant. -/
theorem le_rStar_of_uniform_defective {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ}
    {KV KW : ℝ} (hd : 1 ≤ d) (hyp : Hyp V W KV KW) (r : ℝ) (hr : 0 ≤ r) (C : ℝ)
    (h : ∀ N : ℕ, 1 ≤ N → ∀ ν : Measure (Config N d), IsProbabilityMeasure ν →
      IsSymmetricMeasure ν →
      ENNReal.ofReal (2 * r) * klDiv ν (gibbs V W N) ≤
        fisherInfoC ν (gibbs V W N) + ENNReal.ofReal C) :
    ENNReal.ofReal r ≤ rStar V W := by
  rw [(rStar_smooth_approx hd hyp).1]
  refine le_iInf₂ fun ρ hρ => ?_
  obtain ⟨hadm, hs, hp⟩ := hρ
  have ht : IsProductTest V W ρ := ⟨hs, hp, hadm.2.1, hadm.2.2.2⟩
  haveI : IsProbabilityMeasure (densMeasure ρ) :=
    isProbabilityMeasure_densMeasure' hadm.1 hadm.2.1
  have hprob (N : ℕ) : IsProbabilityMeasure (productState ρ N) := by
    unfold productState
    infer_instance
  have hsym (N : ℕ) : IsSymmetricMeasure (productState ρ N) :=
    fun σ => pi_map_perm (densMeasure ρ) σ
  obtain ⟨-, hGt, hKL⟩ := product_state_entropy hd hyp ht
  obtain ⟨hF, hDt, hFI⟩ := product_state_fisher hd hyp ht
  -- Divide by N on the identical products. The additive constant disappears in the limit.
  have hlim : 2 * r * (gap V W (densMeasure ρ)).toReal ≤ (dissipation V W ρ).toReal := by
    have hsum := hFI.add (tendsto_const_div_atTop_nhds_zero_nat (ENNReal.ofReal C).toReal)
    rw [add_zero] at hsum
    refine le_of_tendsto_of_tendsto (hKL.const_mul (2 * r)) hsum ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hF N hN).1, ENNReal.ofReal_ne_top⟩)
      (h N hN _ (hprob N) (hsym N))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (hF N hN).1 ENNReal.ofReal_ne_top] at hNle
    simpa only [mul_div_assoc, add_div] using
      div_le_div_of_nonneg_right hNle (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hg0 := (EReal.toENNReal_pos_iff.2 hadm.2.2.2).ne'
  have hgt : (gap V W (densMeasure ρ)).toENNReal ≠ ⊤ :=
    fun he => hGt (EReal.toENNReal_eq_top_iff.1 he)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hg0))
    (Or.inl (ENNReal.mul_ne_top (by simp) hgt))]
  have hg : (gap V W (densMeasure ρ)).toENNReal =
      ENNReal.ofReal (gap V W (densMeasure ρ)).toReal := by
    simp [EReal.toENNReal, hGt]
  calc
    ENNReal.ofReal r * (2 * (gap V W (densMeasure ρ)).toENNReal)
        = ENNReal.ofReal (2 * r) * (gap V W (densMeasure ρ)).toENNReal := by
            rw [ENNReal.ofReal_mul (by norm_num), mul_comm (ENNReal.ofReal 2), mul_assoc]
            simp
    _ = ENNReal.ofReal (2 * r * (gap V W (densMeasure ρ)).toReal) := by
          rw [hg, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    _ ≤ dissipation V W ρ := (ENNReal.ofReal_le_ofReal hlim).trans_eq (ENNReal.ofReal_toReal hDt)

end SharpLSI
