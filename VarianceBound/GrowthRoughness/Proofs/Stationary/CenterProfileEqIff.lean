module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- Subtracting h(0) identifies exactly the equivalence classes modulo constants of
`thm:stat`. -/
theorem centerProfile_eq_iff_provider {D : ℕ+} {L : TorusSize} (h g : Sites D (.torus L) → ℝ) :
    centerProfile (D := D) (L := L) h = centerProfile (D := D) (L := L) g ↔
      (profileSetoid D L).r h g := by
  constructor
  · intro heq
    refine ⟨h 0 - g 0, fun x => ?_⟩
    have hx : h x - h 0 = g x - g 0 := congrFun (congrArg Subtype.val heq) x
    linarith
  · rintro ⟨b, hb⟩
    apply Subtype.ext
    funext x
    change h x - h 0 = g x - g 0
    linarith [hb x, hb 0]

end VarianceBound.GrowthRoughness
