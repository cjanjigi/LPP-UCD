module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.Level
import VarianceBound.Proofs.Setting.PathLevelEq

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The level of vertex πⱼ of a path from the origin in `sec:setting` is j. -/
theorem Path.level_eq {d n : ℕ} (π : Path (0 : Vertex d) n) (j : Fin (n + 1)) :
    level (π.vertex j) = j :=
by exact VarianceBound.Fluctuation.Path.level_eq_provider π j

end VarianceBound.Fluctuation
