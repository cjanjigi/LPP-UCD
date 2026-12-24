module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
import VarianceBound.Proofs.Setting.VertexZeroLe

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- Every lattice vertex in `sec:setting` is coordinatewise above the origin. -/
theorem Vertex.zero_le {d : ℕ} (z : Vertex d) : 0 ≤ z :=
by exact VarianceBound.Fluctuation.Vertex.zero_le_provider z

end VarianceBound.Fluctuation
