module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The random initial profile h₀ of `sec:results` is independent of the entire noise field. -/
def IsIndependentInitial {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    (P : Measure Ω) [IsProbabilityMeasure P] (η : (ℕ × Sites D S) → Ω → ℝ)
    (h₀ : Ω → Sites D S → ℝ) : Prop :=
  Measurable h₀ ∧ IndepFun h₀ (fun ω i => η i ω) P

end VarianceBound.GrowthRoughness
