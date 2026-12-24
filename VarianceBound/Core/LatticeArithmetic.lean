module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace VarianceBound

/-- The two-case sum bound used when integrating out a height in `eq:mtp`
(`variance-lpp.tex`). -/
theorem mtp_pair_sum (A B C D : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hCA : A ≤ C) (hCB : B ≤ C) (hprod : A * B ≤ C * D) : A + B ≤ C + D := by
  by_cases hsum : A + B ≤ C
  · -- In the first case, adding D can only increase the bound.
    exact hsum.trans (le_add_of_nonneg_right hD)
  · -- In the second case, the sum lies strictly above C and at most at twice C.
    have hsumC : C < A + B := lt_of_not_ge hsum
    have hCupper : A + B ≤ 2 * C := by
      simpa only [two_mul] using add_le_add hCA hCB
    have hCnonneg : 0 ≤ C := by
      linarith only [add_nonneg hA hB, hCupper]
    have hCpos : 0 < C := by
      refine lt_of_le_of_ne hCnonneg ?_
      intro hCzero
      linarith only [hsumC, hCupper, hCzero]
    -- Expand the nonnegative product (C - A) * (C - B).
    have hgapProduct : 0 ≤ (C - A) * (C - B) :=
      mul_nonneg (sub_nonneg.mpr hCA) (sub_nonneg.mpr hCB)
    have hprodexp : C * (A + B) ≤ C * C + A * B := by
      nlinarith only [hgapProduct]
    -- Divide by positive C, then apply the product hypothesis.
    have hsumprod : A + B ≤ C + A * B / C := by
      rw [add_div_eq_mul_add_div C (A * B) hCpos.ne']
      exact (le_div_iff₀' hCpos).2 hprodexp
    have hprodD : A * B / C ≤ D := (div_le_iff₀' hCpos).2 hprod
    exact hsumprod.trans (add_le_add_right hprodD C)

end VarianceBound
