module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import Mathlib.Data.PNat.Notation
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The sites of Λ in dimension D ≥ 1 in `sec:results`. -/
abbrev Sites (D : ℕ+) : Substrate → Type
  | .infinite => Fin (D : ℕ) → ℤ
  | .torus L => Fin (D : ℕ) → ZMod (L : ℕ)

end VarianceBound.GrowthRoughness
