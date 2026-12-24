module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileSetoid
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Proofs.Setting.AplusNonempty
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileEqIff

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The update in `rec` descends to the profile space of `thm:stat` because
adding a constant before updating only adds the same constant to the update. -/
theorem centeredUpdate_eq_provider {D : ℕ+} {L : TorusSize} {h g : Sites D (.torus L) → ℝ}
    (hrel : (profileSetoid D L).r h g) (z : Sites D (.torus L) → ℝ) :
    centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) h z) =
      centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) g z) := by
  apply (centerProfile_eq_iff_provider _ _).2
  obtain ⟨b, hb⟩ := hrel
  refine ⟨b, fun x => ?_⟩
  have hmono : Monotone (fun v : ℝ => v + b) := fun _ _ hle => add_le_add_left hle b
  have hmax := Finset.apply_sup'_eq_sup'_comp (s := Aplus D (.torus L))
    (f := fun a => g (x + a)) (Aplus_nonempty_provider D (.torus L)) (fun v : ℝ => v + b)
    hmono.map_sup
  unfold update
  simp only [hb]
  simp only [Function.comp_def] at hmax
  rw [← hmax, add_assoc]

end VarianceBound.GrowthRoughness
