module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.LevelVertex
public import VarianceBound.Fluctuation.Frozen.Setting.F
public import VarianceBound.Fluctuation.Frozen.Setting.PointReward
public import VarianceBound.Fluctuation.Frozen.Setting.PointRewardFinite
public import VarianceBound.Fluctuation.Frozen.Setting.Gz
import VarianceBound.Proofs.Setting.FPointRewardEqGz

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The identification in `F-reward` of F for the single-endpoint reward with G_z of `G`. -/
theorem F_pointReward_eq_Gz {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (z : LevelVertex d n) :
    F ω (pointReward z) (pointReward_finite z) = Gz ω z.val :=
by exact VarianceBound.Fluctuation.F_pointReward_eq_Gz_provider ω z

end VarianceBound.Fluctuation
