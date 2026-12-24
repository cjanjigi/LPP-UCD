module

public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.PointReward

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The single-endpoint reward in `F-reward` is finite at its distinguished endpoint. -/
theorem pointReward_finite_provider {d n : ℕ} (z : LevelVertex d n) :
    ∃ y, pointReward z y ≠ ⊥ := by
  classical
  exact ⟨z, by simp [pointReward]⟩

end VarianceBound.Fluctuation
