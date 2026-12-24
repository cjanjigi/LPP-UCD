module

public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The allowed paths x₀:ₘ starting at x, used in `var` and `Hm`. -/
abbrev Paths {D : ℕ+} {S : Substrate} (m : ℕ+) (x : Sites D S) :=
  {p : Fin ((m : ℕ) + 1) → Sites D S //
    p 0 = x ∧ ∀ j : Fin (m : ℕ), ∃ a ∈ Aplus D S, p j.succ = p j.castSucc + a}

end VarianceBound.GrowthRoughness
