module

public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace VarianceBound.Fluctuation

/-- The lattice ℤᵈ₊ in `sec:setting`, with its coordinatewise order. -/
abbrev Vertex (d : ℕ) := (_i : Fin d) → ℕ

end VarianceBound.Fluctuation
