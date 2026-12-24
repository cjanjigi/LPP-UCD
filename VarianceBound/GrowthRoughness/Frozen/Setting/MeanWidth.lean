module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The mean of the random width W̃ in `cor:moments` with an integrability premise. -/
noncomputable def meanWidth {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : Ω → ℝ) (_hW : Integrable W P) : ℝ :=
  ∫ ω, W ω ∂P

end VarianceBound.GrowthRoughness
