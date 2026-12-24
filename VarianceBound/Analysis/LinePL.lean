module

public import VarianceBound.Common.Basic
import VarianceBound.Analysis.TruncatedPL

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace VarianceBound

variable {f g h : ℝ → ℝ≥0∞} {a b : ℝ}

/-- The truncated bound holds at
arbitrary finite caps, including zero. -/
private theorem pl_trunc_finite (hPL : PLHyp f g h a b) (P Q : ℝ≥0∞)
    (hP : P < ⊤) (hQ : Q < ⊤) :
    (∫⁻ x, min (f x) P) ^ a * (∫⁻ y, min (g y) Q) ^ b ≤ ∫⁻ z, h z := by
  have ⟨_, _, _, ha, hb, _, _, _⟩ := hPL
  let M := min P (⨆ x, f x)
  let N := min Q (⨆ y, g y)
  -- Clipping each cap at its pointwise supremum preserves the integrand.
  have hF : (∫⁻ x, min (f x) M) = ∫⁻ x, min (f x) P := by
    refine lintegral_congr fun x => ?_
    dsimp only [M]
    rw [min_left_comm, min_eq_left (le_iSup f x), min_comm P]
  have hG : (∫⁻ y, min (g y) N) = ∫⁻ y, min (g y) Q := by
    refine lintegral_congr fun y => ?_
    dsimp only [N]
    rw [min_left_comm, min_eq_left (le_iSup g y), min_comm Q]
  rw [← hF, ← hG]
  -- A zero clipped cap gives a zero factor because its exponent is positive.
  by_cases hM : M = 0
  · simp [hM, ENNReal.zero_rpow_of_pos ha]
  by_cases hN : N = 0
  · simp [hN, ENNReal.zero_rpow_of_pos hb]
  -- The remaining caps are positive finite heights for the bound.
  have hMfin : M < ⊤ := (min_le_left _ _).trans_lt hP
  have hNfin : N < ⊤ := (min_le_left _ _).trans_lt hQ
  exact pl_trunc hPL ⟨M, pos_iff_ne_zero.mpr hM, hMfin⟩
    ⟨N, pos_iff_ne_zero.mpr hN, hNfin⟩ (min_le_right _ _) (min_le_right _ _)

/-- The nonnegative integral is
the supremum of its truncations at natural heights. -/
private theorem lintegral_eq_iSup_min_natCast {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂μ) = ⨆ n : ℕ, ∫⁻ x, min (F x) (n : ℝ≥0∞) ∂μ := by
  let Fₙ := fun (n : ℕ) (x : X) => min (F x) (n : ℝ≥0∞)
  -- The measurable truncations increase with their natural caps.
  have hMeasurable (n : ℕ) : Measurable (Fₙ n) := hF.min measurable_const
  have hMonotone : Monotone Fₙ := fun _ _ hnm x =>
    min_le_min_left (F x) (Nat.cast_le.mpr hnm)
  -- The supremum of the natural caps is infinite, so the functions recover F.
  have hSup (x : X) : F x = ⨆ n, Fₙ n x := by
    change F x = ⨆ n : ℕ, F x ⊓ (n : ℝ≥0∞)
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    (∫⁻ x, F x ∂μ) = ∫⁻ x, ⨆ n, Fₙ n x ∂μ := lintegral_congr hSup
    _ = ⨆ n, ∫⁻ x, Fₙ n x ∂μ := lintegral_iSup hMeasurable hMonotone

/-- The powered source integrals
have product bounded by the target integral on the line. -/
theorem pl_line (hPL : PLHyp f g h a b) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  have ⟨hf, hg, _, ha, hb, _, _, _⟩ := hPL
  let U (n : ℕ) := ∫⁻ x, min (f x) (n : ℝ≥0∞)
  let V (m : ℕ) := ∫⁻ y, min (g y) (m : ℝ≥0∞)
  -- Apply the finite-cap bound to every pair of truncations.
  have hTrunc (n m : ℕ) : U n ^ a * V m ^ b ≤ ∫⁻ z, h z :=
    pl_trunc_finite hPL n m (ENNReal.natCast_ne_top n).lt_top (ENNReal.natCast_ne_top m).lt_top
  -- Recover the integrals and distribute the positive powers and the product.
  have hU : (∫⁻ x, f x) = ⨆ n, U n := lintegral_eq_iSup_min_natCast volume hf
  have hV : (∫⁻ y, g y) = ⨆ m, V m := lintegral_eq_iSup_min_natCast volume hg
  calc
    _ = (⨆ n, U n) ^ a * (⨆ m, V m) ^ b := by rw [hU, hV]
    _ = (⨆ n, U n ^ a) * (⨆ m, V m ^ b) := by
      rw [ENNReal.iSup_rpow_of_pos ha, ENNReal.iSup_rpow_of_pos hb]
    _ = ⨆ n, ⨆ m, U n ^ a * V m ^ b := by
      rw [ENNReal.iSup_mul]
      simp only [ENNReal.mul_iSup]
    _ ≤ ∫⁻ z, h z := iSup_le fun n => iSup_le fun m => hTrunc n m

end VarianceBound
