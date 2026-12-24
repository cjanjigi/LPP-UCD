module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace VarianceBound.Fluctuation

/-- The level of a vertex, as in `sec:setting`. -/
def level {d : ℕ} (x : Vertex d) : ℕ := ∑ i, x i

end VarianceBound.Fluctuation
