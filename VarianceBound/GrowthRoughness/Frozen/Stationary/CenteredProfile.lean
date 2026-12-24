module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Profiles modulo constants in `thm:stat`, realized by their representatives vanishing at 0. -/
abbrev CenteredProfile (D : ℕ+) (L : TorusSize) :=
  {h : Sites D (.torus L) → ℝ // h 0 = 0}

end VarianceBound.GrowthRoughness
