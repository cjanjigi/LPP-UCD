module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

/-- The representative map in `thm:stat` is continuous. -/
theorem continuous_centerProfile {D : ℕ+} {L : TorusSize} :
    Continuous (centerProfile (D := D) (L := L)) := by
  apply Continuous.subtype_mk
  exact continuous_pi (fun x => (continuous_apply x).sub (continuous_apply 0))

/-- The representative map in `thm:stat` is measurable. -/
theorem measurable_centerProfile {D : ℕ+} {L : TorusSize} :
    Measurable (centerProfile (D := D) (L := L)) :=
  (Measurable.of_eval fun x => (measurable_pi_apply x).sub (measurable_pi_apply 0)).subtype_mk

end VarianceBound.GrowthRoughness
