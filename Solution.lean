module

public import SharpSymmetricLSI.Statements.R01_Theorem_1_1
public import FullLabeledLSI.Statements.S01_Theorem_1_1
public import FullLabeledLSI.Nonvacuity.Prop82.Final

/-! # Proofs of the limiting log Sobolev constants and their strict separation -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
open SharpLSI SharpLSI.FL

namespace SharpMeanFieldLSIChallenge

/-- For symmetric observables the limiting log Sobolev constant is the single-density infimum. -/
theorem R01_sharp_symmetric_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rSym V W N) atTop (𝓝 (rStar V W)) := by
  exact @SharpLSI.sharp_symmetric_lsi_limit

/-- Without the symmetry restriction the limit is the infimum over all finite families of densities. -/
theorem S01_full_labeled_lsi_limit :
  ∀ {d : ℕ} {V : Torus d → ℝ} {W : Torus d → Torus d → ℝ} {KV KW : ℝ}
    (hd : 1 ≤ d) (hyp : Hyp V W KV KW),
    Tendsto (fun N => rAll V W N) atTop (𝓝 (rMs V W)) := by
  exact @SharpLSI.FL.full_labeled_lsi_limit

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
  exact @SharpLSI.FL.Prop82.nonvacuous

/-- For this same interaction, the unrestricted limiting constant is strictly smaller than the
symmetric limiting constant. -/
theorem NV01_prop82_applies :
  Tendsto (fun N => rAll cosV (cosW 1) N) atTop (𝓝 (rMs cosV (cosW 1))) ∧
    rMs cosV (cosW 1) < rStar cosV (cosW 1) ∧
    Tendsto (fun N => rSym cosV (cosW 1) N) atTop (𝓝 (rStar cosV (cosW 1))) := by
  exact @SharpLSI.FL.Prop82.prop82_applies

end SharpMeanFieldLSIChallenge
