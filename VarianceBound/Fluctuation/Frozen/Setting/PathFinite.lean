module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
import VarianceBound.Proofs.Setting.PathFinite

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The fixed-length path family of `G` and `F-reward` is finite, since each path
is determined by its sequence of coordinate steps. -/
theorem Path.finite {d n : ℕ} {x : Vertex d} : Finite (Path x n) :=
by exact VarianceBound.Fluctuation.Path.finite_provider (x := x) (n := n)

end VarianceBound.Fluctuation
