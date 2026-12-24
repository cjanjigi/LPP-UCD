module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The representative h − h(0) of a profile modulo constants in `thm:stat`. -/
def centerProfile {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    CenteredProfile D L :=
  ⟨fun x => h x - h 0, sub_self _⟩

end VarianceBound.GrowthRoughness
