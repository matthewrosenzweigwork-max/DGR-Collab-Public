module

public import FullLabeledLSI.Examples.Paper.Sec9Regularity

@[expose] public section

/-! # Regularity of the logarithmic equation on the circle (Lemma 7.2) -/

open MeasureTheory Filter
open scoped Real ContDiff

namespace SharpLSI.FL

open SharpLSI

/-- A nonnegative normalised weak solution of `f'' = f (B - ℓ log f)` has a strictly
positive C² representative. The same representative is smooth when `B` is smooth.
The equation includes `ℓ = 0`, and the product `f log f` vanishes at zero. -/
theorem logarithmic_equation {B : Torus 1 → ℝ} (hB : Continuous B) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {f : Torus 1 → ℝ} (hf : MemH1 (haar 1) f) (hf0 : ∀ᵐ x ∂haar 1, 0 ≤ f x)
    (hf1 : ∫ x, f x ^ 2 ∂haar 1 = 1)
    (hweak : ∀ φ : Torus 1 → ℝ, IsSmoothT φ →
      ∫ x, (weakGrad f x 0 * dpart_appA φ 0 x +
        f x * (B x - ℓ * Real.log (f x)) * φ x) ∂haar 1 = 0) :
    ∃ g : Torus 1 → ℝ, g =ᵐ[haar 1] f ∧ (∀ x, 0 < g x) ∧
      ContDiff ℝ 2 (g ∘ liftT) ∧ (IsSmoothT B → IsSmoothT g) ∧
      ∀ x, Ex.dT (Ex.dT g) x = g x * (B x - ℓ * Real.log (g x)) := by
  let u : Torus 1 → ℝ := fun x => max (f x) 0
  have hu0 : ∀ x, 0 ≤ u x := fun _ => le_max_right _ _
  have hfu : f =ᵐ[haar 1] u := by
    filter_upwards [hf0] with x hx
    exact (max_eq_left hx).symm
  obtain ⟨hu, hgrad⟩ := Ex.Reg.memH1_congr_ae' hf hfu
  have hu1 : ∫ x, u x ^ 2 ∂haar 1 = 1 := by
    refine Eq.trans (integral_congr_ae ?_) hf1
    filter_upwards [hfu] with x hx
    rw [hx]
  -- The Euler equation uses the coefficient 4 in front of the Dirichlet integral.
  have hweak' : Ex.Reg.WeakEL ℓ (fun x => 4 * B x) u 0 := by
    intro φ hφ
    calc
      _ = ∫ x, 4 * (weakGrad f x 0 * dpart_appA φ 0 x +
          f x * (B x - ℓ * Real.log (f x)) * φ x) ∂haar 1 := by
        refine integral_congr_ae ?_
        filter_upwards [hfu, hgrad] with x hx hx'
        rw [hx', ← hx]
        ring
      _ = _ := by rw [integral_const_mul, hweak φ hφ, mul_zero, zero_mul]
  have hA : Continuous (fun x => 4 * B x) := continuous_const.mul hB
  obtain ⟨F, hF2, hp, hpos, hode, hsm, hae⟩ :=
    Ex.Reg.weakEL_master hℓ hA hu0 hu hu1 hweak'
  refine ⟨fun y => F (secT y 0), hae.trans hfu.symm, fun _ => hpos _, ?_, ?_, ?_⟩
  · rw [Ex.Reg.comp_secT_lift hp]
    exact hF2.comp (contDiff_apply ℝ ℝ 0)
  · intro hs
    have hAs : IsSmoothT (fun x => 4 * B x) := by
      show ContDiff ℝ ∞ (fun x : Fin 1 → ℝ => (4 : ℝ) * (B ∘ liftT) x)
      exact contDiff_const.mul (show ContDiff ℝ ∞ (B ∘ liftT) from hs)
    show ContDiff ℝ ∞ ((fun y : Torus 1 => F (secT y 0)) ∘ liftT)
    rw [Ex.Reg.comp_secT_lift hp]
    exact (hsm hAs).comp (contDiff_apply ℝ ℝ 0)
  · intro x
    rw [Ex.Reg.dT_dT_comp_secT hp x, hode (secT x 0), Ex.Reg.lineT_secT]
    ring

end SharpLSI.FL
