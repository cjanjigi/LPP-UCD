module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The numerator and denominator of the log ratio in `exps` are taken only at
positive width and index n ≥ 2. -/
noncomputable def logWidthRatio (n : ℕ) (_hn : 2 ≤ n) (w : ℝ) (_hw : 0 < w) : EReal :=
  ((Real.log w / Real.log (n : ℝ) : ℝ) : EReal)

end VarianceBound.GrowthRoughness
