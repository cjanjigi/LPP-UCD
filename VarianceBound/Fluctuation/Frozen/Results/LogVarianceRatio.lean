module

public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The logarithmic ratio log(Var G_{zₙ}) / log n in `cor:lcvar` on the domain where
ordinary variance and both logarithms are defined, with nonzero denominator. -/
noncomputable def logVarianceRatio {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (_hX : Measurable X) (n : ℕ) (_hn : 2 ≤ n)
    (_hL2 : MemLp X ((2 : ℕ) : ℝ≥0∞) P)
    (_hpos : 0 < variance X P) : ℝ :=
  Real.log (variance X P) / Real.log (n : ℝ)

end VarianceBound.Fluctuation
