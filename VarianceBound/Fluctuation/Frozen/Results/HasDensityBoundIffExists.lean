module

public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNorm
import VarianceBound.Proofs.Results.HasDensityBoundIffExists

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The PDF bound in `thm:lc` and `lm:dens-var` is equivalent to the existence
of a nonnegative real density of the law with that same essential bound. -/
theorem hasDensityBound_iff_exists {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (cap : ℝ≥0∞) :
    HasDensityBound P X cap ↔ Measurable X ∧
      ∃ f : (_x : ℝ) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
        Measure.map X P = volume.withDensity (ENNReal.ofReal ∘ f) ∧
        densityNorm (ENNReal.ofReal ∘ f) ≤ cap :=
by exact VarianceBound.Fluctuation.hasDensityBound_iff_exists_provider P X cap

end VarianceBound.Fluctuation
