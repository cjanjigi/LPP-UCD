module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- Profiles modulo constants in `thm:stat`, realized by their representatives vanishing at 0. -/
abbrev CenteredProfile (D : ℕ+) (L : TorusSize) :=
  {h : Sites D (.torus L) → ℝ // h 0 = 0}

end VarianceBound.GrowthRoughness
