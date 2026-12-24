module

public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace VarianceBound.Fluctuation

/-- The endpoint reward b in `F-reward`, allowed to take the value −∞. -/
abbrev Reward (d n : ℕ) := (_z : LevelVertex d n) → WithBot ℝ

end VarianceBound.Fluctuation
