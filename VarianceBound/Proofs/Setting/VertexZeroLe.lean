module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- Every lattice vertex in `sec:setting` is coordinatewise above the origin. -/
theorem Vertex.zero_le_provider {d : ℕ} (z : Vertex d) : 0 ≤ z :=
  fun i => Nat.zero_le (z i)

end VarianceBound.Fluctuation
