module

public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.Reward

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

noncomputable section

/-- The single-endpoint reward of `F-reward`, with value zero at z and −∞ elsewhere. -/
noncomputable def pointReward {d n : ℕ} (z : LevelVertex d n) : Reward d n := by
  classical
  exact fun y => if y = z then (0 : ℝ) else ⊥

end

end VarianceBound.Fluctuation
