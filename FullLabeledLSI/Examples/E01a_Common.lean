module

public import FullLabeledLSI.Examples.E01_AttractiveStatements

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace SharpLSI.FL
namespace Ex

/-- The Fourier coefficient `Ĉ(n) = ∫ C e^{-2πinx} dm` (real part, as in `QC`, `hCpos`, `hsup`). -/
noncomputable def chat (C : Torus 1 → ℝ) (n : ℤ) : ℝ :=
  (∫ x, fourier (-n) (x 0) * (C x : ℂ) ∂haar 1).re

end Ex
end SharpLSI.FL
