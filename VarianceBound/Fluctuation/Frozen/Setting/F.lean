module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

noncomputable section

/-- The time F in `F-reward`. The real maximum runs over paths whose terminal
reward is finite. -/
noncomputable def F {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (b : Reward d n) (_hb : ∃ z, b z ≠ ⊥) : (_a : Ω) → ℝ :=
  let OriginPaths := Path (0 : Vertex d) n
  let finiteReward (π : OriginPaths) := b π.endpoint ≠ ⊥
  fun a => ⨆ π : Subtype finiteReward,
    pathWeight ω π.val a + (b π.val.endpoint).unbot (@Subtype.property OriginPaths finiteReward π)

end

end VarianceBound.Fluctuation
