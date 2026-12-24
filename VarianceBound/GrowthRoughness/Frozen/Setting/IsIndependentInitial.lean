module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import Mathlib.Probability.Independence.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

/-- The random initial profile h₀ of `sec:results` is independent of the entire noise field. -/
def IsIndependentInitial {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] (η : (ℕ × Sites D S) → Ω → ℝ)
    (h₀ : Ω → Sites D S → ℝ) : Prop :=
  Measurable h₀ ∧ IndepFun h₀ (fun ω i => η i ω) P

end VarianceBound.GrowthRoughness
