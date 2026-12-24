module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
import VarianceBound.GrowthRoughness.Proof.WidthMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- There is a positive c_D depending only on D for the width lower bounds of
`cor:moments`, with a separate finiteness premise for each. -/
theorem width_moments (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD :=
by exact VarianceBound.GrowthRoughness.width_moments_provider c hc _hDensity D

end VarianceBound.GrowthRoughness
