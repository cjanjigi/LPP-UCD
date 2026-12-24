module

public import Mathlib.Basic.Real.Basic

@[expose] public section

open Set

namespace VarianceBound.Fluctuation

/-- The exponent c/d² in `target` and `cor:lcvar`. -/
noncomputable def decayExponent (c : ℝ) (d : ℕ) (_hd : 2 ≤ d) : ℝ :=
  c / (d : ℝ)^2

end VarianceBound.Fluctuation
