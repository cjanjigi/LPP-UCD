module

public import VarianceBound.Common.Basic
import Mathlib.MeasureTheory.Integral.Layercake

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace VarianceBound

/-- Normalizing at a finite positive height gives a
measurable function in the unit interval. For thresholds between zero and one,
its strict levels are the original levels at the scaled thresholds. These
levels are nonempty when the height is at most the pointwise supremum. At or
above one the normalized strict levels are empty. -/
theorem norm_levels (f : ℝ → ℝ≥0∞) (hf : Measurable f) (M : Height) :
    Measurable (normLevel f M) ∧
    (∀ x, normLevel f M x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x, ENNReal.ofReal (normLevel f M x) = min (f x) M.val / M.val) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      above (normLevel f M) t = {x | ENNReal.ofReal t * M.val < f x}) ∧
    (∀ t : ℝ, 1 ≤ t → above (normLevel f M) t = ∅) ∧
    (M.val ≤ ⨆ x, f x → ∀ t : ℝ, 0 < t → t < 1 →
      (above (normLevel f M) t).Nonempty) := by
  have hM₀ : M.val ≠ 0 := ne_of_gt M.property.1
  have hMtop : M.val ≠ ⊤ := ne_of_lt M.property.2
  -- Truncation gives a measurable finite numerator, and division multiplies by a constant.
  have hmin : Measurable (fun x => min (f x) M.val) := hf.min measurable_const
  have hminTop (x : ℝ) : min (f x) M.val ≠ ⊤ :=
    ne_of_lt ((min_le_right (f x) M.val).trans_lt M.property.2)
  have hquotTop (x : ℝ) : min (f x) M.val / M.val ≠ ⊤ :=
    ENNReal.div_ne_top (hminTop x) hM₀
  have hF : Measurable (normLevel f M) := by
    change Measurable (fun x => (min (f x) M.val / M.val).toReal)
    simpa only [div_eq_mul_inv] using (hmin.mul_const M.val⁻¹).ennreal_toReal
  -- The quotient is at most one, and toReal preserves its value by finiteness.
  have hquotLe (x : ℝ) : min (f x) M.val / M.val ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa only [one_mul] using min_le_right (f x) M.val)
  have hFbounds (x : ℝ) : normLevel f M x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (hquotLe x)⟩
  have hOfReal (x : ℝ) :
      ENNReal.ofReal (normLevel f M x) = min (f x) M.val / M.val :=
    ENNReal.ofReal_toReal (hquotTop x)
  -- A threshold below one remains strictly below the clipping height after scaling.
  have htM (t : ℝ) (ht : t < 1) : ENNReal.ofReal t * M.val < M.val := by
    have ht₁ : ENNReal.ofReal t < 1 := by
      simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ht
    simpa only [one_mul] using ENNReal.mul_lt_mul_left hM₀ hMtop ht₁
  -- Move the comparison through toReal and division, then remove the inactive clipping.
  have hAbove (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
      above (normLevel f M) t = {x | ENNReal.ofReal t * M.val < f x} := by
    ext x
    change t < (min (f x) M.val / M.val).toReal ↔ ENNReal.ofReal t * M.val < f x
    calc
      _ ↔ ENNReal.ofReal t < min (f x) M.val / M.val :=
        (ENNReal.ofReal_lt_iff_lt_toReal ht₀.le (hquotTop x)).symm
      _ ↔ ENNReal.ofReal t * M.val < min (f x) M.val :=
        ENNReal.lt_div_iff_mul_lt (Or.inl hM₀) (Or.inl hMtop)
      _ ↔ ENNReal.ofReal t * M.val < f x := lt_min_iff.trans (and_iff_left (htM t ht₁))
  -- The upper bound excludes strict levels at or above one.
  have hEmpty (t : ℝ) (ht : 1 ≤ t) : above (normLevel f M) t = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      (not_lt_of_ge ((hFbounds x).2.trans ht)) hx
  -- A scaled threshold strictly below the supremum has a point above it.
  have hNonempty (hM : M.val ≤ ⨆ x, f x) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) :
      (above (normLevel f M) t).Nonempty := by
    have hBelowSup : ENNReal.ofReal t * M.val < ⨆ x, f x := (htM t ht₁).trans_le hM
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp hBelowSup
    rw [hAbove t ht₀ ht₁]
    exact ⟨x, hx⟩
  exact ⟨hF, hFbounds, hOfReal, hAbove, hEmpty, hNonempty⟩

/-- The strict normalized level lengths are measurable,
and their nonnegative integral over positive thresholds recovers the truncated
integral after multiplication by the height. -/
theorem norm_cake (f : ℝ → ℝ≥0∞) (hf : Measurable f) (M : Height) :
    Measurable (levelLength (normLevel f M)) ∧
    (∫⁻ x, min (f x) M.val) =
      M.val * ∫⁻ t in Set.Ioi (0 : ℝ), levelLength (normLevel f M) t := by
  obtain ⟨hF, hFbounds, hOfReal, _, _, _⟩ := norm_levels f hf M
  -- The strict comparison defines a measurable set in threshold-point space.
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 < normLevel f M p.2} :=
    measurableSet_lt measurable_fst (hF.comp measurable_snd)
  -- The section at each threshold is its strict superlevel set.
  have hLength : Measurable (levelLength (normLevel f M)) :=
    measurable_measure_prodMk_left (ν := volume) hD
  -- Apply the strict layer-cake identity to the real normalized function.
  have hFnonneg : 0 ≤ᵐ[(volume : Measure ℝ)] normLevel f M :=
    ae_of_all _ fun x => (hFbounds x).1
  have hCake : (∫⁻ x, ENNReal.ofReal (normLevel f M x)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), levelLength (normLevel f M) t :=
    lintegral_eq_lintegral_meas_lt volume hFnonneg hF.aemeasurable
  -- Recover the truncated integrand by cancellation and pull the height outside.
  have hScale (x : ℝ) : M.val * ENNReal.ofReal (normLevel f M x) = min (f x) M.val := by
    rw [hOfReal x, ENNReal.mul_div_cancel (ne_of_gt M.property.1) (ne_of_lt M.property.2)]
  refine ⟨hLength, ?_⟩
  calc
    (∫⁻ x, min (f x) M.val) = ∫⁻ x, M.val * ENNReal.ofReal (normLevel f M x) :=
      lintegral_congr fun x => (hScale x).symm
    _ = M.val * ∫⁻ x, ENNReal.ofReal (normLevel f M x) :=
      lintegral_const_mul M.val hF.ennreal_ofReal
    _ = M.val * ∫⁻ t in Set.Ioi (0 : ℝ), levelLength (normLevel f M) t := by rw [hCake]

end VarianceBound
