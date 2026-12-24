module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.PathEndpoint
public import VarianceBound.Fluctuation.Frozen.Setting.Reward
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import VarianceBound.Fluctuation.Frozen.Setting.F
import VarianceBound.Proofs.Setting.FIsGreatest

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The time F in `F-reward`, coerced to ℝ ∪ {−∞}, attains and dominates the scores
of all n-step paths from the origin. -/
theorem F_isGreatest {Ω : Type*} {d n : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (b : Reward d n) (hb : ∃ z, b z ≠ ⊥) (a : Ω) :
    IsGreatest (Set.range fun π : Path (0 : Vertex d) n =>
      (pathWeight ω π a : WithBot ℝ) + b π.endpoint) (F ω b hb a : WithBot ℝ) :=
by exact VarianceBound.Fluctuation.F_isGreatest_provider ω b hb a

end VarianceBound.Fluctuation
