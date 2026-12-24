module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Order.Defs.Prop

@[expose] public section

namespace VarianceBound.Fluctuation

/-- Every lattice vertex in `sec:setting` is coordinatewise above the origin. -/
theorem Vertex.zero_le_provider {d : ℕ} (z : Vertex d) : 0 ≤ z :=
  fun i => Nat.zero_le (z i)

end VarianceBound.Fluctuation
