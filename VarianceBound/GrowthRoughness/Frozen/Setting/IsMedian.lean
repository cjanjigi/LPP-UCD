module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- A median of a real random variable as used in `cor:moments`. -/
def IsMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (_hW : Measurable W) (v : ℝ) : Prop :=
  1 / 2 ≤ P {ω | W ω ≤ v} ∧ 1 / 2 ≤ P {ω | v ≤ W ω}

end VarianceBound.GrowthRoughness
