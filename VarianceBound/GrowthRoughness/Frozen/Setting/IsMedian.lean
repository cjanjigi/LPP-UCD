module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- A median of a real random variable as used in `cor:moments`. -/
def IsMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (_hW : Measurable W) (v : ℝ) : Prop :=
  1 / 2 ≤ P {ω | W ω ≤ v} ∧ 1 / 2 ≤ P {ω | v ≤ W ω}

end VarianceBound.GrowthRoughness
