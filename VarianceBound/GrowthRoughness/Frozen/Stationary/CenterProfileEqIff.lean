module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileEqIff

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- Subtracting h(0) identifies exactly the equivalence classes modulo constants of
`thm:stat`. -/
theorem centerProfile_eq_iff {D : ℕ+} {L : TorusSize} (h g : Sites D (.torus L) → ℝ) :
    centerProfile (D := D) (L := L) h = centerProfile (D := D) (L := L) g ↔
      (profileSetoid D L).r h g :=
by exact VarianceBound.GrowthRoughness.centerProfile_eq_iff_provider h g

end VarianceBound.GrowthRoughness
