module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

/-- The numerator and denominator of the log ratio in `exps` are taken only at
positive width and index n ≥ 2. -/
noncomputable def logWidthRatio (n : ℕ) (_hn : 2 ≤ n) (w : ℝ) (_hw : 0 < w) : EReal :=
  ((Real.log w / Real.log (n : ℝ) : ℝ) : EReal)

end VarianceBound.GrowthRoughness
