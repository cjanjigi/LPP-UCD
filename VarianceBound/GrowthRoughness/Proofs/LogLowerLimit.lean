module

public import VarianceBound.GrowthRoughness.Frozen.Stationary.LogWidthRatio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field

@[expose] public section

open Filter
open scoped Topology

namespace VarianceBound.GrowthRoughness

/-- The logarithm step in `cor:exps`: a positive power lower bound along indices
tending to infinity gives the corresponding lower bound on the extended-real exponent.
The limit of the additive logarithmic term is supplied here. -/
theorem le_liminf_logWidthRatio {ι : Type*} [Preorder ι] [NeBot (atTop : Filter ι)]
    (n : ι → ℕ) (hn : ∀ i, 2 ≤ n i) («h∞» : Tendsto n atTop atTop)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (a A : ℝ) (hA : 0 < A)
    (hlower : ∀ᶠ i in atTop, A * (n i : ℝ) ^ a ≤ w i) :
    (a : EReal) ≤ liminf (fun i => logWidthRatio (n i) (hn i) (w i) (hw i)) atTop := by
  -- The index guard makes the logarithmic denominator positive.
  have hn_one (i : ι) : 1 < (n i : ℝ) := by
    exact_mod_cast (Nat.lt_of_succ_le (hn i))
  -- Take logarithms of the power lower bound and divide by the log index.
  have hRatio : ∀ᶠ i in atTop,
      ((a + Real.log A / Real.log (n i : ℝ) : ℝ) : EReal) ≤
        logWidthRatio (n i) (hn i) (w i) (hw i) := by
    filter_upwards [hlower] with i hi
    have hn_pos := zero_lt_one.trans (hn_one i)
    have hLogPos := Real.log_pos (hn_one i)
    have hPowerPos := Real.rpow_pos_of_pos hn_pos a
    have hLog := Real.log_le_log (mul_pos hA hPowerPos) hi
    rw [Real.log_mul hA.ne' hPowerPos.ne', Real.log_rpow hn_pos, add_comm] at hLog
    change ((a + Real.log A / Real.log (n i : ℝ) : ℝ) : EReal) ≤
      ((Real.log (w i) / Real.log (n i : ℝ) : ℝ) : EReal)
    apply EReal.coe_le_coe_iff.mpr
    simpa only [add_div, mul_div_cancel_right₀ _ hLogPos.ne'] using
      div_le_div_of_nonneg_right hLog hLogPos.le
  -- The constant divided by the log index tends to zero.
  have hLogTop : Tendsto (fun i => Real.log (n i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp «h∞»)
  have hLimit : Tendsto (fun i => a + Real.log A / Real.log (n i : ℝ)) atTop (𝓝 a) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add (hLogTop.const_div_atTop (Real.log A))
  -- Compare the two extended-real liminfs by the eventual inequality.
  rw [← (EReal.tendsto_coe.mpr hLimit).liminf_eq]
  exact liminf_le_liminf hRatio

end VarianceBound.GrowthRoughness
