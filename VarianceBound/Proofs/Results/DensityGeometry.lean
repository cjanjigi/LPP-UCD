module

public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The interval estimate from unit mass used to bound the density and its tail in the `thm:lc` density regularity argument. -/
theorem interval_density_lower {f : ℝ → ℝ} (hf : LogConcaveDensity f)
    {a b m : ℝ} (hab : a ≤ b) (hm : ∀ x ∈ Icc a b, m ≤ f x) :
    (b - a) * m ≤ 1 := by
  -- The constant lower bound integrates to the interval length times its height.
  have hconst : IntegrableOn (fun _ : ℝ => m) (Icc a b) := integrableOn_const
  have hinterval := setIntegral_mono_on hconst hf.2.2.1.integrableOn measurableSet_Icc hm
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at hinterval
  exact hinterval.trans ((setIntegral_le_integral hf.2.2.1 (ae_of_all _ hf.2.1)).trans_eq
    hf.2.2.2.1)

/-- The two positive-density points used in the `thm:lc` density bounds. -/
theorem logConcave_positive_pair {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    ∃ a b, a < b ∧ 0 < f a ∧ 0 < f b := by
  -- A density of mass one cannot be supported on a singleton.
  have exists_pos : ∃ a, 0 < f a := by
    by_contra! h
    have hz : f = fun _ => 0 := funext fun x => le_antisymm (h x) (hf.2.1 x)
    have hmass := hf.2.2.2.1
    simp [hz] at hmass
  obtain ⟨a, ha⟩ := exists_pos
  have exists_other : ∃ b, b ≠ a ∧ 0 < f b := by
    by_contra! h
    have hzero : f =ᵐ[volume] 0 := by
      filter_upwards [(volume : Measure ℝ).ae_ne a] with x hx
      exact le_antisymm (h x hx) (hf.2.1 x)
    have hmass := hf.2.2.2.1
    rw [integral_congr_ae hzero] at hmass
    simp at hmass
  obtain ⟨b, hne, hb⟩ := exists_other
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b, a, h, hb, ha⟩
  · exact ⟨a, b, h, ha, hb⟩

/-- The pointwise density bound used for the essential supremum in `thm:lc` and the second moment in `cor:lcvar`. -/
theorem logConcave_bounded {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, f x ≤ B := by
  obtain ⟨a, b, hab, ha, hb⟩ := logConcave_positive_pair hf
  let m := min (f a) (f b)
  have hm : 0 < m := lt_min ha hb
  -- The geometric mean inequality bounds the density below on the anchor interval.
  have hsegment : ∀ y ∈ Icc a b, m ≤ f y := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · exact min_le_left ..
    rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · exact min_le_right ..
    let t := (y - a) / (b - a)
    have ht : 0 < t := div_pos (sub_pos.mpr hay) (sub_pos.mpr hab)
    have ht' : t < 1 := (div_lt_one (sub_pos.mpr hab)).mpr (by linarith)
    have hcombine : t * b + (1 - t) * a = y := by
      dsimp [t]
      field_simp
      ring
    calc
      m = m ^ t * m ^ (1 - t) := by rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one]
      _ ≤ f b ^ t * f a ^ (1 - t) :=
        mul_le_mul (Real.rpow_le_rpow hm.le (min_le_right ..) ht.le)
          (Real.rpow_le_rpow hm.le (min_le_left ..) (by linarith))
          (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg (hf.2.1 b) _)
      _ ≤ f y := hcombine ▸ hf.2.2.2.2 b a t ht ht'
  refine ⟨(1 / ((b - a) / 2 * m ^ (1 / 2 : ℝ))) ^ (2 : ℝ), by positivity, fun x => ?_⟩
  -- The interval of midpoints with x has fixed length and square-root density lower bound.
  have hmid : ∀ y ∈ Icc ((x + a) / 2) ((x + b) / 2),
      f x ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) ≤ f y := by
    intro y hy
    have hz : 2 * y - x ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlog := hf.2.2.2.2 x (2 * y - x) (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) * x + (1 - 1 / 2) * (2 * y - x) = y by ring,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hlog
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hm.le (hsegment _ hz) (by norm_num))
      (Real.rpow_nonneg (hf.2.1 x) _)).trans hlog
  have hmass := interval_density_lower hf (show (x + a) / 2 ≤ (x + b) / 2 by linarith) hmid
  have hlen : (x + b) / 2 - (x + a) / 2 = (b - a) / 2 := by ring
  rw [hlen, show (b - a) / 2 * (f x ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ)) =
    f x ^ (1 / 2 : ℝ) * ((b - a) / 2 * m ^ (1 / 2 : ℝ)) by ring] at hmass
  have hsqrt := (le_div_iff₀ (show 0 < (b - a) / 2 * m ^ (1 / 2 : ℝ) by positivity)).mpr hmass
  simpa [← Real.rpow_mul (hf.2.1 x)] using
    Real.rpow_le_rpow (Real.rpow_nonneg (hf.2.1 x) (1 / 2)) hsqrt (show (0 : ℝ) ≤ 2 by norm_num)

end VarianceBound.Fluctuation
