module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
import VarianceBound.Proofs.Setting.VertexZeroLe
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Order.Defs.Prop

@[expose] public section

namespace VarianceBound.Fluctuation

/-- Every lattice vertex in `sec:setting` is coordinatewise above the origin. -/
theorem Vertex.zero_le {d : ℕ} (z : Vertex d) : 0 ≤ z :=
by exact VarianceBound.Fluctuation.Vertex.zero_le_provider z

end VarianceBound.Fluctuation
