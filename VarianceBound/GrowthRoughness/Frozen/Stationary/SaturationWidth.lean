module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The saturation width W̃_sat(L) in `thm:stat(b)`, the root mean square under μ_L. -/
noncomputable def saturationWidth {D : ℕ+} {L : TorusSize} {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    (μ : ProbabilityMeasure (CenteredProfile D L)) (_hμ : IsStationary f hf μ)
    (_hfin : Integrable (profileWidthSq (D := D) (L := L)) μ) : ℝ :=
  Real.sqrt (∫ h, profileWidthSq (D := D) (L := L) h ∂(μ : Measure _))

end VarianceBound.GrowthRoughness
