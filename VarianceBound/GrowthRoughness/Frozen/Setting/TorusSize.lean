module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.ToDual

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The side length L of Λ_L in `sec:results`, with L ≥ 2. -/
abbrev TorusSize := {L : ℕ // 2 ≤ L}

end VarianceBound.GrowthRoughness
