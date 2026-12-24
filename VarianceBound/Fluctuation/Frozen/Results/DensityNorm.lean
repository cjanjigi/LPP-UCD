module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The Lebesgue essential supremum ‖f‖∞ in `target`. The extended nonnegative
codomain represents an unbounded density by ⊤. -/
noncomputable def densityNorm (f : (_x : ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  essSup f volume

end VarianceBound.Fluctuation
