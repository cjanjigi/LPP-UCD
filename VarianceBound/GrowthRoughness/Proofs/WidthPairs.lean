module

public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthSq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open scoped BigOperators

namespace VarianceBound.GrowthRoughness

/-- Equation `pairs` expresses the squared width as the normalized sum of squared
height differences over all ordered pairs of torus sites. -/
theorem widthSq_eq_pairs {D : ℕ+} {L : TorusSize} (h : Sites D (.torus L) → ℝ) :
    letI : NeZero L.val := ⟨by have := L.property; omega⟩
    widthSq h =
      (∑ x, ∑ y, (h x - h y) ^ 2) / (2 * ((L.val : ℝ) ^ D.val) ^ 2) := by
  let _ : NeZero L.val := ⟨by have := L.property; omega⟩
  let N : ℝ := (L.val : ℝ) ^ D.val
  let H : ℝ := ∑ x, h x
  let Q : ℝ := ∑ x, h x ^ 2
  let m : ℝ := meanHeight h
  -- The torus has N sites, and the spatial mean is the height sum divided by N.
  have hcard : (Fintype.card (Sites D (.torus L)) : ℝ) = N := by
    change (Fintype.card (Fin D.val → ZMod L.val) : ℝ) = (L.val : ℝ) ^ D.val
    rw [Fintype.card_pi_const, ZMod.card, Nat.cast_pow]
  have hN : 0 < N := by
    have hL : 0 < L.val := by have := L.property; omega
    dsimp [N]
    positivity
  have hmean : m = H / N := rfl
  -- Expand the centered squares and sum the quadratic, linear and constant terms.
  have hcentered : (∑ x, (h x - m) ^ 2) = Q - (2 * m) * H + N * m ^ 2 := by
    calc
      (∑ x, (h x - m) ^ 2) = ∑ x, (h x ^ 2 - (2 * m) * h x + m ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = Q - (2 * m) * H + N * m ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hwidth : widthSq h = Q / N - (H / N) ^ 2 := by
    change (∑ x, (h x - m) ^ 2) / N = _
    rw [hcentered, hmean]
    field_simp [hN.ne']
    ring
  -- Each pure-square term counts every height square N times.
  have hfirst : (∑ x : Sites D (.torus L), ∑ _y : Sites D (.torus L), h x ^ 2) = N * Q := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← Finset.mul_sum, Q]
  have hsecond : (∑ _x : Sites D (.torus L), ∑ y : Sites D (.torus L), h y ^ 2) = N * Q := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  -- Factoring the mixed term leaves twice the square of the total height.
  have hmixed : (∑ x, ∑ y, 2 * (h x * h y)) = 2 * H ^ 2 := by
    change _ = 2 * (∑ x, h x) ^ 2
    rw [pow_two, Fintype.sum_mul_sum]
    simp only [Finset.mul_sum]
  have hpairs : (∑ x, ∑ y, (h x - h y) ^ 2) = N * Q + N * Q - 2 * H ^ 2 := by
    calc
      (∑ x, ∑ y, (h x - h y) ^ 2) = ∑ x, ∑ y, (h x ^ 2 + h y ^ 2 - 2 * (h x * h y)) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = N * Q + N * Q - 2 * H ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hfirst, hsecond, hmixed]
  -- Dividing by twice N squared gives the same expression as the centered width.
  change widthSq h = (∑ x, ∑ y, (h x - h y) ^ 2) / (2 * N ^ 2)
  rw [hwidth, hpairs]
  field_simp [hN.ne']
  ring

end VarianceBound.GrowthRoughness
