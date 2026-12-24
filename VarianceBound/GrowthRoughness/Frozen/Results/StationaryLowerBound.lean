module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthLowerBound
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsStationary
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
import VarianceBound.GrowthRoughness.Proof.StationaryLowerBound

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- The `thm:stat(c)` lower bound on W̃_sat(L), with the c_D of `cor:moments`. -/
theorem stationary_lower_bound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
        saturationWidth μ hμ hfin :=
by exact VarianceBound.GrowthRoughness.stationary_lower_bound_provider c hc _hDensity D cD hcD _hMoment L hL f hf μ hμ

end VarianceBound.GrowthRoughness
