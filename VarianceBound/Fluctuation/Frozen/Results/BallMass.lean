module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The probability P(|X − a| ≤ s) in `lm:dens-var` and `cor:lcvar`. -/
def ballMass {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (a s : ℝ) : ℝ≥0∞ :=
  P.toOuterMeasure.measureOf {x | |X x - a| ≤ s}

end VarianceBound.Fluctuation
