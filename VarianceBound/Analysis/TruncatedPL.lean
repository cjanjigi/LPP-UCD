module

public import VarianceBound.Common.Basic
import VarianceBound.Analysis.LineVolume
import VarianceBound.Analysis.LogConcavity
import VarianceBound.Analysis.NormalizedLevels

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VarianceBound

variable {f g h : ℝ → ℝ≥0∞} {a b : ℝ}

/-- The product of the powered source heights is
strictly positive and finite. -/
private noncomputable def geomHeight (M N : Height) (ha : 0 < a) (hb : 0 < b) : Height :=
  ⟨M.val ^ a * N.val ^ b,
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.rpow_pos_of_nonneg M.property.1 ha.le,
      ENNReal.rpow_pos_of_nonneg N.property.1 hb.le⟩,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha.le M.property.2.ne)
      (ENNReal.rpow_lt_top_of_nonneg hb.le N.property.2.ne)⟩

/-- At every positive threshold,
the target level length bounds the weighted normalized source level lengths. -/
private theorem norm_level_comparison (hPL : PLHyp f g h a b) (M N : Height)
    (hM : M.val ≤ ⨆ x, f x) (hN : N.val ≤ ⨆ y, g y) (t : ℝ) (ht₀ : 0 < t) :
    let K := geomHeight M N hPL.2.2.2.1 hPL.2.2.2.2.1
    ENNReal.ofReal a * levelLength (normLevel f M) t +
      ENNReal.ofReal b * levelLength (normLevel g N) t ≤
      levelLength (normLevel h K) t := by
  intro K
  have ⟨hf, hg, hh, ha, hb, hab, hConvex, hInterp⟩ := hPL
  obtain ⟨_, _, _, hF, hFempty, hFnonempty⟩ := norm_levels f hf M
  obtain ⟨_, _, _, hG, hGempty, hGnonempty⟩ := norm_levels g hg N
  -- At or above one both normalized source levels are empty.
  by_cases ht₁ : 1 ≤ t
  · simp only [levelLength, hFempty t ht₁, hGempty t ht₁, measure_empty,
      mul_zero, add_zero, zero_le]
  have ht : t < 1 := lt_of_not_ge ht₁
  let T := ENNReal.ofReal t
  let A := above (normLevel f M) t
  let B := above (normLevel g N) t
  let C := above (normLevel h K) t
  -- The source levels are nonempty, and the scaled target level is convex.
  have hA : A.Nonempty := hFnonempty hM t ht₀ ht
  have hB : B.Nonempty := hGnonempty hN t ht₀ ht
  have hClevel : C = {z | T * K.val < h z} := (norm_levels h hh K).2.2.2.1 t ht₀ ht
  have hC : Convex ℝ C := by
    rw [hClevel]
    exact hConvex (T * K.val)
  -- Factor the common threshold from the two powered source thresholds.
  have hTK : (T * M.val) ^ a * (T * N.val) ^ b = T * K.val := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le]
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le,
      hab, ENNReal.rpow_one]
    rfl
  -- Strict product comparison places each interpolated pair in the target level.
  have hMem : ∀ x ∈ A, ∀ y ∈ B, a * x + b * y ∈ C := by
    intro x hx y hy
    change x ∈ above (normLevel f M) t at hx
    change y ∈ above (normLevel g N) t at hy
    rw [hF t ht₀ ht] at hx
    rw [hG t ht₀ ht] at hy
    have hT : 0 < T := ENNReal.ofReal_pos.mpr ht₀
    have hStrict : (T * M.val) ^ a * (T * N.val) ^ b < f x ^ a * g y ^ b :=
      geom_lt (ENNReal.mul_pos_iff.mpr ⟨hT, M.property.1⟩)
        (ENNReal.mul_pos_iff.mpr ⟨hT, N.property.1⟩)
        hx hy ha hb
    rw [hClevel]
    change T * K.val < h (a * x + b * y)
    rw [← hTK]
    exact hStrict.trans_le (hInterp x y)
  -- Apply the real-line volume comparison to these three levels.
  exact convex_target_volume A B C a b ha hb hab hA hB hC hMem

/-- At positive finite heights
bounded by the source suprema, the powered truncated integrals have product
at most the nonnegative integral of the target. -/
theorem pl_trunc (hPL : PLHyp f g h a b) (M N : Height)
    (hM : M.val ≤ ⨆ x, f x) (hN : N.val ≤ ⨆ y, g y) :
    (∫⁻ x, min (f x) M.val) ^ a * (∫⁻ y, min (g y) N.val) ^ b ≤ ∫⁻ z, h z := by
  have ⟨hf, hg, hh, ha, hb, hab, _, _⟩ := hPL
  let K := geomHeight M N ha hb
  let U := ∫⁻ t in Ioi (0 : ℝ), levelLength (normLevel f M) t
  let V := ∫⁻ t in Ioi (0 : ℝ), levelLength (normLevel g N) t
  let W := ∫⁻ t in Ioi (0 : ℝ), levelLength (normLevel h K) t
  obtain ⟨hFmeas, hFcake⟩ := norm_cake f hf M
  obtain ⟨hGmeas, hGcake⟩ := norm_cake g hg N
  obtain ⟨hHmeas, hHcake⟩ := norm_cake h hh K
  -- Integrate the pointwise comparison over positive thresholds.
  have hLengthIntegral : ENNReal.ofReal a * U + ENNReal.ofReal b * V ≤ W := by
    calc
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal a * levelLength (normLevel f M) t +
          ENNReal.ofReal b * levelLength (normLevel g N) t := by
        rw [lintegral_add_left (hFmeas.const_mul _), lintegral_const_mul _ hFmeas,
          lintegral_const_mul _ hGmeas]
      _ ≤ W := setLIntegral_mono hHmeas fun t ht =>
        norm_level_comparison hPL M N hM hN t ht
  -- Apply extended weighted AM–GM to the integrated source lengths.
  let aNN : ℝ≥0 := ⟨a, ha.le⟩
  let bNN : ℝ≥0 := ⟨b, hb.le⟩
  have habNN : aNN + bNN = 1 := NNReal.eq hab
  have hAMGM : U ^ a * V ^ b ≤ ENNReal.ofReal a * U + ENNReal.ofReal b * V := by
    rw [ENNReal.ofReal_eq_coe_nnreal ha.le, ENNReal.ofReal_eq_coe_nnreal hb.le]
    exact ENNReal.geom_mean_le_arith_mean2_weighted aNN bNN U V habNN
  have hGeomIntegral : U ^ a * V ^ b ≤ W := hAMGM.trans hLengthIntegral
  -- Restore the source heights and apply the scaled layer-cake identity at K.
  calc
    _ = (M.val * U) ^ a * (N.val * V) ^ b := by rw [hFcake, hGcake]
    _ = K.val * (U ^ a * V ^ b) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
        mul_mul_mul_comm]
      rfl
    _ ≤ K.val * W := mul_le_mul_of_nonneg_left hGeomIntegral K.property.1.le
    _ = ∫⁻ z, min (h z) K.val := hHcake.symm
    _ ≤ ∫⁻ z, h z := lintegral_mono fun z => min_le_left (h z) K.val

end VarianceBound
