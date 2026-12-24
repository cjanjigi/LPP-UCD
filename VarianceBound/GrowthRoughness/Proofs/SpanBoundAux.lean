module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Basic.Real.Star

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- The spatial width from `width` is at most any common bound on centered deviations. -/
theorem width_le_of_centered_bound {D : ℕ+} {L : TorusSize}
    (h : Sites D (.torus L) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hbound : ∀ x, |h x - meanHeight h| ≤ R) : width h ≤ R := by
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  have hcard : (Fintype.card (Sites D (.torus L)) : ℝ) = (L.val : ℝ) ^ D.val := by
    change (Fintype.card (Fin D.val → ZMod L.val) : ℝ) = (L.val : ℝ) ^ D.val
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  have hN : 0 < (L.val : ℝ) ^ D.val := by
    have : 0 < L.val := by have := L.property; omega
    positivity
  have hsum : (∑ x : Sites D (.torus L), (h x - meanHeight h) ^ 2) ≤
      (L.val : ℝ) ^ D.val * R ^ 2 := by
    calc
      _ ≤ ∑ _x : Sites D (.torus L), R ^ 2 := by
        apply Finset.sum_le_sum
        intro x _
        have hx := hbound x
        nlinarith [abs_nonneg (h x - meanHeight h), sq_abs (h x - meanHeight h)]
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hsq : widthSq h ≤ R ^ 2 := by
    change (∑ x, (h x - meanHeight h) ^ 2) / (L.val : ℝ) ^ D.val ≤ R ^ 2
    exact (div_le_iff₀ hN).2 (by simpa only [mul_comm] using hsum)
  change Real.sqrt (widthSq h) ≤ R
  exact Real.sqrt_le_iff.mpr ⟨hR, hsq⟩

/-- Placing the spatial mean between the extremal heights gives the bound of width
by profile oscillation used in `thm:stat(b)`. -/
theorem width_le_oscillation {D : ℕ+} {L : TorusSize}
    (h : Sites D (.torus L) → ℝ) :
    width h ≤ (⨆ x, h x) - (⨅ x, h x) := by
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  have hcard : (Fintype.card (Sites D (.torus L)) : ℝ) = (L.val : ℝ) ^ D.val := by
    change (Fintype.card (Fin D.val → ZMod L.val) : ℝ) = (L.val : ℝ) ^ D.val
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  have hN : 0 < (L.val : ℝ) ^ D.val := by
    have : 0 < L.val := by have := L.property; omega
    positivity
  have hlo (x : Sites D (.torus L)) : (⨅ y, h y) ≤ h x :=
    ciInf_le (Set.finite_range h).bddBelow x
  have hhi (x : Sites D (.torus L)) : h x ≤ (⨆ y, h y) :=
    le_ciSup (Set.finite_range h).bddAbove x
  -- Averaging preserves the lower and upper bounds on every height.
  have hmeanlo : (⨅ y, h y) ≤ meanHeight h := by
    change (⨅ y, h y) ≤ (∑ x, h x) / (L.val : ℝ) ^ D.val
    apply (le_div_iff₀ hN).2
    calc
      _ = ∑ _x : Sites D (.torus L), (⨅ y, h y) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hlo x)
  have hmeanhi : meanHeight h ≤ (⨆ y, h y) := by
    change (∑ x, h x) / (L.val : ℝ) ^ D.val ≤ (⨆ y, h y)
    apply (div_le_iff₀ hN).2
    calc
      _ ≤ ∑ _x : Sites D (.torus L), (⨆ y, h y) :=
        Finset.sum_le_sum (fun x _ => hhi x)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_comm]
  -- Every centered height lies within the total profile oscillation.
  apply width_le_of_centered_bound h _ (by linarith [hlo 0, hhi 0])
  intro x
  rw [abs_le]
  constructor <;> linarith [hlo x, hhi x]

end VarianceBound.GrowthRoughness
