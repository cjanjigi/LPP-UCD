module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthLowerBound
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Frozen.Stationary.IsGrowthWidth
public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
import VarianceBound.GrowthRoughness.Proof.Growth

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

universe u

/-- In `thm:growth`, the flat-profile limit is the one-site height variance on ℤ^D,
and w(t) satisfies the lower bound with the c_D of `cor:moments`. -/
theorem growth (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) (t : ℕ) (ht : 1 ≤ t)
    (w : ℝ) (_hw : IsGrowthWidth D f hf t ht w) :
    let P := (noiseLaw D .infinite f hf).val
    let X := fun z => deterministicHeight (D := D) (S := .infinite) 0 t z 0
    ∃ _hX : MemLp X 2 P,
      w ^ 2 = variance X P ∧ widthLowerBound c hc D cD hcD f hf t ht ≤ w :=
by exact VarianceBound.GrowthRoughness.growth_provider c hc _hDensity D cD hcD _hMoment f hf t ht w _hw

end VarianceBound.GrowthRoughness
