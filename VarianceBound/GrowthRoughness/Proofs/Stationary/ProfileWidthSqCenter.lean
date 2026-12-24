module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Setting.MeanHeight
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The squared width in `thm:stat(b)` equals the squared width of the original profile
in `width`, since centering leaves every deviation from the spatial mean unchanged. -/
theorem profileWidthSq_center_provider {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    profileWidthSq (centerProfile (D := D) (L := L) h) = (width (D := D) (L := L) h) ^ 2 := by
  let _ : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  have hsize : (Fintype.card (Sites D (.torus L)) : ℝ) = (L.val : ℝ) ^ (D : ℕ) := by
    change (Fintype.card (Fin (D : ℕ) → ZMod (L : ℕ)) : ℝ) = _
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  have hdiv : (L.val : ℝ) ^ (D : ℕ) ≠ 0 := by
    have hL : 0 < L.val := by have := L.property; omega
    positivity
  have hmean :
      meanHeight (D := D) (L := L) (fun x => h x - h 0) =
        meanHeight (D := D) (L := L) h - h 0 := by
    unfold meanHeight
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsize]
    field_simp
  unfold profileWidthSq width widthSq
  change (Real.sqrt ((∑ x, (h x - h 0 -
    meanHeight (D := D) (L := L) (fun x => h x - h 0)) ^ 2) / _)) ^ 2 = _
  simp only [hmean, sub_sub_sub_cancel_right]

end VarianceBound.GrowthRoughness
