module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The root mean square of W̃ in `cor:moments` with a square-integrability premise. -/
noncomputable def rmsWidth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (_hW : MemLp W 2 P) : ℝ :=
  Real.sqrt (∫ ω, (W ω)^2 ∂P)

end VarianceBound.GrowthRoughness
