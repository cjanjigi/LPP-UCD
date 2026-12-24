module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.AD
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The density cap κ_m from `K` on positive lengths, with the constants of `thm:density`. -/
noncomputable def kappa (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+)
    (C : ℝ≥0) (_hC : 1 ≤ C) (f : ℝ → ℝ) (_hf : LogConcaveDensity f) (m : ℕ+) : ℝ≥0∞ :=
  (C : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
    ENNReal.ofReal ((m : ℝ) ^ (-aD c hc D))

end VarianceBound.GrowthRoughness
