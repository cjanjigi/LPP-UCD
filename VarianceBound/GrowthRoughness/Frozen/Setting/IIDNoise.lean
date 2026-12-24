module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The field η in `sec:results` is i.i.d. with common Lebesgue density f. -/
def IIDNoise {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℝ → ℝ) (_hf : LogConcaveDensity f)
    (η : (ℕ × Sites D S) → Ω → ℝ) : Prop :=
  iIndepFun η P ∧ ∀ i, MeasurePreserving (η i) P (volume.withDensity (ENNReal.ofReal ∘ f))

end VarianceBound.GrowthRoughness
