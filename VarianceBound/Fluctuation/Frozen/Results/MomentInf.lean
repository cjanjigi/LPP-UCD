module

public import VarianceBound.Fluctuation.Frozen.Results.CenteredMoment
public import VarianceBound.Fluctuation.Frozen.Results.IntegrableCenteredPower

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The infimum over a of the real moments E|X − a|^q in `dens-var` with the
moment premise. Its range is nonempty and bounded below by zero. -/
noncomputable def momentInf {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [_hP : IsProbabilityMeasure P] (X : (_a : Ω) → ℝ) (hX : Measurable X) (q : ℝ) (hq : 0 < q)
    (hXq : MemLp X (ENNReal.ofReal q) P) : ℝ :=
  ⨅ a : ℝ, centeredMoment P X hX q a hq (integrable_centered_power hq hXq a)

end VarianceBound.Fluctuation
