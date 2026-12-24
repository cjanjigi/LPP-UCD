module

public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.PointReward
import VarianceBound.Proofs.Setting.PointRewardFinite

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The single-endpoint reward in `F-reward` is finite at its distinguished endpoint. -/
theorem pointReward_finite {d n : ℕ} (z : LevelVertex d n) :
    ∃ y, pointReward z y ≠ ⊥ :=
by exact VarianceBound.Fluctuation.pointReward_finite_provider z

end VarianceBound.Fluctuation
