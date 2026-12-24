module

public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthProbabilityBound
import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
import VarianceBound.GrowthRoughness.Frozen.Results.WidthBound
import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable

@[expose] public section

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation MeasureTheory
open scoped ENNReal NNReal

universe u

/-- Convert `density_norm_pos_finite` to positivity of the real density norm in
the threshold of `cor:moments`. -/
theorem width_moments_density_norm_pos {f : ℝ → ℝ} (hf : LogConcaveDensity f) :
    0 < (densityNorm (ENNReal.ofReal ∘ f)).toReal := by
  obtain ⟨hpos, hfin⟩ := density_norm_pos_finite hf
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

set_option linter.unusedVariables false in
/-- The width lower bounds of `cor:moments`, with the December 22 finiteness premises
for the mean and root mean square. The core takes `width_bound_provider` (`thm:width`). -/
theorem width_moments_provider_of_deps
    (h_width_bound_provider : ∀ (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) (k : ℕ) (hk : 2 ≤ k),
      ∃ (Cdk : ℝ≥0) (hCdk : 0 < Cdk),
        ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
          (L : TorusSize) (hL : 16 * k ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
          (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
          (η : ℕ × Sites D (.torus L) → Ω → ℝ) (_hη : IIDNoise (D := D) (S := .torus L) P f hf η)
          (h₀ : Ω → Sites D (.torus L) → ℝ)
          (_hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
          let W := widthAt (D := D) (L := L) η h₀ t
          ∀ (u : ℝ) (hu : 0 < u),
            P {ω | W ω ≤ u} ≤
              widthProbabilityBound c hc D k hk Cdk hCdk f hf (min t L.val)
                (le_min ht (by omega)) u hu)
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD := by
  -- Specialize thm:width to k = 2 and fix the shared moment constant.
  obtain ⟨CD2, hCD2, hWidth⟩ := h_width_bound_provider c hc _hDensity D 2 le_rfl
  have hCD2Real : 0 < (CD2 : ℝ) := hCD2
  let cD : ℝ := 3 / (16 * (CD2 : ℝ))
  have hcD : 0 < cD := by dsimp [cD]; positivity
  refine ⟨cD, hcD, ?_⟩
  intro f hf L hL t ht Ω _mΩ P _hP η hη h₀ hh₀
  let W := widthAt (D := D) (L := L) η h₀ t
  have hmeas : Measurable W :=
    widthAt_measurable (D := D) (L := L) (fun i => (hη.2 i).measurable) hh₀.1 t
  have hWNonneg (ω : Ω) : 0 ≤ W ω := Real.sqrt_nonneg _
  let s := min t L.val
  have hs : 1 ≤ s := le_min ht (by omega)
  have hsReal : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  let N := (densityNorm (ENNReal.ofReal ∘ f)).toReal
  have hN : 0 < N := width_moments_density_norm_pos hf
  have hNormFinite := (density_norm_pos_finite hf).2.ne
  let u : ℝ := (s : ℝ) ^ aD c hc D / (4 * (CD2 : ℝ) * N)
  have hu : 0 < u := by dsimp [u]; positivity

  -- At the chosen threshold, the right-hand side of width-bd is one quarter.
  have hThreshold : (CD2 : ℝ) * N * (u * (s : ℝ) ^ (-aD c hc D)) = 1 / 4 := by
    rw [Real.rpow_neg hsReal.le]
    have hsPow := Real.rpow_pos_of_pos hsReal (aD c hc D)
    dsimp only [u]
    field_simp
  have hSmall : P {ω | W ω ≤ u} ≤ ENNReal.ofReal (1 / 4) := by
    have hWidthAtU := hWidth f hf L hL t ht Ω P η hη h₀ hh₀ u hu
    have hQuarter : widthProbabilityBound c hc D 2 le_rfl CD2 hCD2 f hf s hs u hu =
        ENNReal.ofReal (1 / 4) := by
      unfold widthProbabilityBound
      rw [show 2 - 1 = 1 by decide, pow_one, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_toReal hNormFinite, ← ENNReal.ofReal_mul hCD2Real.le,
        ← ENNReal.ofReal_mul (mul_nonneg hCD2Real.le hN.le), hThreshold]
    exact hWidthAtU.trans_eq hQuarter

  -- The measurable complement of the small-width event has probability at least 3/4.
  let A : Set Ω := {ω | W ω ≤ u}
  have hA : MeasurableSet A := measurableSet_le hmeas measurable_const
  have hSmallReal : P.real A ≤ 1 / 4 := by
    have h := (ENNReal.toReal_le_toReal (measure_ne_top P A) ENNReal.ofReal_ne_top).2 hSmall
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  have hTail : 3 / 4 ≤ P.real Aᶜ := by
    rw [measureReal_compl hA, probReal_univ]
    linarith only [hSmallReal]
  let b := widthLowerBound c hc D cD hcD f hf s hs
  have hb : b = (3 / 4) * u := by
    dsimp only [b, widthLowerBound, cD, u]
    change 3 / (16 * (CD2 : ℝ)) * N⁻¹ * (s : ℝ) ^ aD c hc D = _
    field_simp
    ring

  -- A median at or below u would put at least half the mass in A.
  have hMedian (v : ℝ) (hv : IsMedian P W hmeas v) : b ≤ v := by
    have hvu : u < v := by
      by_contra! hle
      have hInclusion : {ω | W ω ≤ v} ⊆ A := fun _ hω => le_trans hω hle
      have hHalf : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
          ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        exact hv.1.trans ((measure_mono hInclusion).trans hSmall)
      have hImpossible := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hHalf
      norm_num at hImpossible
    rw [hb]
    exact (mul_le_of_le_one_left hu.le (by norm_num)).trans hvu.le

  -- Integrate the lower step function under the mean's integrability premise.
  have hMean (hW : Integrable W P) : b ≤ meanWidth P W hW := by
    have hStepInt : Integrable (Aᶜ.indicator (fun _ => u)) P :=
      (integrable_const u).indicator hA.compl
    have hStepLe : Aᶜ.indicator (fun _ => u) ≤ W := by
      intro ω
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_notMem (show ω ∉ Aᶜ from fun h => h hω)]
        exact hWNonneg ω
      · rw [Set.indicator_of_mem hω]
        exact le_of_lt (lt_of_not_ge hω)
    calc
      b = (3 / 4) * u := hb
      _ ≤ P.real Aᶜ * u := mul_le_mul_of_nonneg_right hTail hu.le
      _ = ∫ ω, Aᶜ.indicator (fun _ => u) ω ∂P :=
        (integral_indicator_const u hA.compl).symm
      _ ≤ meanWidth P W hW := integral_mono hStepInt hW hStepLe

  -- Cauchy–Schwarz with the constant function 1 bounds the mean by the RMS.
  refine ⟨hMean, hMedian, ?_⟩
  intro hW
  have hWInt := hW.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  refine (hMean hWInt).trans ?_
  have hW₂ : MemLp W (ENNReal.ofReal 2) P := by simpa only [ENNReal.ofReal_ofNat] using hW
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hWNonneg)
    (Filter.Eventually.of_forall (fun _ : Ω => (zero_le_one : (0 : ℝ) ≤ 1)))
    hW₂ (memLp_const (1 : ℝ))
  simpa only [meanWidth, rmsWidth, mul_one, Real.rpow_ofNat, one_pow, integral_const,
    probReal_univ, one_smul, Real.one_rpow, Real.sqrt_eq_rpow] using hCS

/-- The positive dimension-dependent constant gives the width lower bounds of `cor:moments`. -/
theorem width_moments_provider (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ (cD : ℝ) (hcD : 0 < cD), IsMomentConstant.{u} c hc D cD hcD := by
  exact width_moments_provider_of_deps width_bound c hc _hDensity D

end VarianceBound.GrowthRoughness
