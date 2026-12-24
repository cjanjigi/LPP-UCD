module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Squared width W̃_L² on profiles modulo constants, as used in `thm:stat(b)`. -/
noncomputable def profileWidthSq {D : ℕ+} {L : TorusSize} (h : CenteredProfile D L) : ℝ :=
  (width (D := D) (L := L) h.val) ^ 2

end VarianceBound.GrowthRoughness
