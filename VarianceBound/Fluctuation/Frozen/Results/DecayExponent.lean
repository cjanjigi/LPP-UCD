module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The exponent c/d² in `target` and `cor:lcvar`. -/
noncomputable def decayExponent (c : ℝ) (d : ℕ) (_hd : 2 ≤ d) : ℝ :=
  c / (d : ℝ)^2

end VarianceBound.Fluctuation
