module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenteredProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfileEqIff
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The quotient topology on the profile space of `thm:stat` agrees with the subspace
topology on its representatives vanishing at 0. -/
@[no_expose] def profileHomeomorph (D : ℕ+) (L : TorusSize) :
    Quotient (profileSetoid D L) ≃ₜ CenteredProfile D L where
  toFun := Quotient.lift (centerProfile (D := D) (L := L))
    (fun h g hrel => (centerProfile_eq_iff h g).2 hrel)
  invFun := fun h => Quotient.mk'' h.val
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact ⟨-(h 0), fun x => sub_eq_add_neg (h x) (h 0)⟩
  right_inv := by
    intro h
    apply Subtype.ext
    funext x
    change h.val x - h.val 0 = h.val x
    rw [h.property, sub_zero]
  continuous_toFun := continuous_centerProfile.quotient_lift
    (fun h g hrel => (centerProfile_eq_iff h g).2 hrel)
  continuous_invFun := (continuous_quotient_mk' (s := profileSetoid D L)).comp continuous_subtypeVal

end VarianceBound.GrowthRoughness
