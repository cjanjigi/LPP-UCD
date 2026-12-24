module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The level of a vertex, as in `sec:setting`. -/
def level {d : ℕ} (x : Vertex d) : ℕ := ∑ i, x i

end VarianceBound.Fluctuation
