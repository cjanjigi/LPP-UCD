module

public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
public import Mathlib.Probability.Density

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The assertion in `thm:lc` and `lm:dens-var` that X admits a Lebesgue density f_X
with essential supremum at most the given cap. -/
def HasDensityBound {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (cap : ℝ≥0∞) : Prop :=
  Measurable X ∧ HasPDF X P volume ∧ densityNorm (pdf X P volume) ≤ cap

end VarianceBound.Fluctuation
