module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenteredUpdateEq

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The update in `rec` descends to the profile space of `thm:stat` because
adding a constant before updating only adds the same constant to the update. -/
theorem centeredUpdate_eq {D : ℕ+} {L : TorusSize} {h g : Sites D (.torus L) → ℝ}
    (hrel : (profileSetoid D L).r h g) (z : Sites D (.torus L) → ℝ) :
    centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) h z) =
      centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) g z) :=
by exact VarianceBound.GrowthRoughness.centeredUpdate_eq_provider hrel z

end VarianceBound.GrowthRoughness
