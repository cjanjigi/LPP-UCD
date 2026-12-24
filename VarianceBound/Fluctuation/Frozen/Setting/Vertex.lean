module

public import Mathlib

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

/-- The lattice ℤᵈ₊ in `sec:setting`, with its coordinatewise order. -/
abbrev Vertex (d : ℕ) := (_i : Fin d) → ℕ

end VarianceBound.Fluctuation
