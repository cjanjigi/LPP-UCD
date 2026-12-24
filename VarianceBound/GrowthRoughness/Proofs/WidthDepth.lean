module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

/-- In `thm:width#scale`, the chosen depth meets the sampling window's guards and is
at least the smaller of the time and side length divided by `32 * k`. -/
theorem width_depth (k L t : ℕ) (hk : 2 ≤ k) (hL : 16 * k ≤ L) (ht : 1 ≤ t) :
    let m := min t (L / (16 * k));
    1 ≤ m ∧ m ≤ t ∧ 16 * k * m ≤ L ∧ (min t L : ℝ) ≤ (32 * k : ℝ) * m := by
  intro m
  let q := L / (16 * k)
  -- The floor is positive, so its minimum with the time is a positive depth.
  have hkpos : 0 < 16 * k := by omega
  have hqpos : 1 ≤ q :=
    (Nat.le_div_iff_mul_le hkpos).2 (by simpa only [one_mul] using hL)
  have hmpos : 1 ≤ m := le_min ht hqpos
  have hmt : m ≤ t := min_le_left t q
  have hmq : m ≤ q := min_le_right t q
  -- The depth uses at most the number of full blocks that fit in the side length.
  have hmL : 16 * k * m ≤ L := calc
    16 * k * m ≤ 16 * k * q := Nat.mul_le_mul_left _ hmq
    _ ≤ L := by
      rw [Nat.mul_comm (16 * k) q]
      exact Nat.div_mul_le_self L (16 * k)
  -- The remainder is smaller than one block, which the positive quotient absorbs.
  have hblock : 16 * k ≤ 16 * k * q := by
    simpa only [mul_one] using Nat.mul_le_mul_left (16 * k) hqpos
  have hrem : L % (16 * k) ≤ 16 * k * q := (Nat.mod_lt L hkpos).le.trans hblock
  have hfloor : L ≤ 32 * k * q := calc
    L = L % (16 * k) + 16 * k * q := (Nat.mod_add_div L (16 * k)).symm
    _ ≤ 16 * k * q + 16 * k * q := Nat.add_le_add_right hrem _
    _ = 32 * k * q := by ring
  -- Compare both entries of the minimum after scaling the chosen depth.
  have htime : t ≤ 32 * k * t := by
    simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ 32 * k by omega)
  have hscale : min t L ≤ 32 * k * m := by
    change min t L ≤ 32 * k * min t q
    rw [mul_min]
    exact min_le_min htime hfloor
  refine ⟨hmpos, hmt, hmL, ?_⟩
  exact_mod_cast hscale

end VarianceBound.GrowthRoughness
