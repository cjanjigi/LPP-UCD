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

/-- The width lower bound in `cor:moments`, `thm:growth` and `thm:stat(c)`, at scale s. -/
noncomputable def widthLowerBound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) (cD : ℝ) (_hcD : 0 < cD) (f : ℝ → ℝ)
    (_hf : LogConcaveDensity f) (s : ℕ) (_hs : 1 ≤ s) : ℝ :=
  cD * (densityNorm (ENNReal.ofReal ∘ f)).toReal⁻¹ * (s : ℝ) ^ aD c hc D

end VarianceBound.GrowthRoughness
