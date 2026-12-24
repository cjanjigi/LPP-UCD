module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.Path
public import VarianceBound.Fluctuation.Frozen.Setting.Level
import all VarianceBound.Proofs.Setting.PathGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The level of vertex πⱼ of a path from the origin in `sec:setting` is j. -/
theorem Path.level_eq_provider {d n : ℕ} (π : Path (0 : Vertex d) n) (j : Fin (n + 1)) :
    level (π.vertex j) = j := by
  simpa [level] using level_vertex π j

end VarianceBound.Fluctuation
