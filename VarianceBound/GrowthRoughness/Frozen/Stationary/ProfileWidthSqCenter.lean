module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.ProfileWidthSqCenter

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The squared width in `thm:stat(b)` equals the squared width of the original profile
in `width`, since centering leaves every deviation from the spatial mean unchanged. -/
theorem profileWidthSq_center {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    profileWidthSq (centerProfile (D := D) (L := L) h) = (width (D := D) (L := L) h) ^ 2 :=
by exact VarianceBound.GrowthRoughness.profileWidthSq_center_provider h

end VarianceBound.GrowthRoughness
