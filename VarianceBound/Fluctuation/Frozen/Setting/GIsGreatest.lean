module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.PathsTo
public import VarianceBound.Fluctuation.Frozen.Setting.PathWeight
public import VarianceBound.Fluctuation.Frozen.Setting.G
import VarianceBound.Proofs.Setting.GIsGreatest

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The maximum defining G(x,y) in `G` is attained and dominates every path score. -/
theorem G_isGreatest {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ)
    (x y : Vertex d) (hxy : x ≤ y) (a : Ω) :
    IsGreatest (Set.range fun π : PathsTo x y hxy => pathWeight ω π.val a) (G ω x y hxy a) :=
by exact VarianceBound.Fluctuation.G_isGreatest_provider ω x y hxy a

end VarianceBound.Fluctuation
