module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileEqIff

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Subtracting h(0) identifies exactly the equivalence classes modulo constants of
`thm:stat`. -/
theorem centerProfile_eq_iff {D : ℕ+} {L : TorusSize} (h g : Sites D (.torus L) → ℝ) :
    centerProfile (D := D) (L := L) h = centerProfile (D := D) (L := L) g ↔
      (profileSetoid D L).r h g :=
by exact VarianceBound.GrowthRoughness.centerProfile_eq_iff_provider h g

end VarianceBound.GrowthRoughness
