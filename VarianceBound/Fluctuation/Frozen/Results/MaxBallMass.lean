module

public import VarianceBound.Fluctuation.Frozen.Results.BallMass

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The supremum over centers of P(|X − a| ≤ s) in `cor:lcvar`. It lies in [0,1]
for a probability measure, and is defined for every real radius. -/
noncomputable def maxBallMass {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (hX : Measurable X) (s : ℝ) : ℝ≥0∞ :=
  ⨆ a : ℝ, ballMass P X hX a s

end VarianceBound.Fluctuation
