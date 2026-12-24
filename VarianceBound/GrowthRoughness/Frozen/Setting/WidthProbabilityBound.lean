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

/-- The right-hand side of the small-width estimate `width-bd`, where s = t ∧ L. -/
noncomputable def widthProbabilityBound (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1) (D : ℕ+) (k : ℕ) (_hk : 2 ≤ k)
    (Cdk : ℝ≥0) (_hCdk : 0 < Cdk) (f : ℝ → ℝ) (_hf : LogConcaveDensity f)
    (s : ℕ) (_hs : 1 ≤ s) (u : ℝ) (_hu : 0 < u) : ℝ≥0∞ :=
  ((Cdk : ℝ≥0∞) * densityNorm (ENNReal.ofReal ∘ f) *
    ENNReal.ofReal (u * (s : ℝ) ^ (-aD c hc D))) ^ (k - 1)

end VarianceBound.GrowthRoughness
