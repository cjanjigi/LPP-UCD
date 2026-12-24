module

public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAt
public import VarianceBound.GrowthRoughness.Frozen.Setting.WidthProbabilityBound
import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
import VarianceBound.GrowthRoughness.Proofs.WidthDepth
import VarianceBound.GrowthRoughness.Proofs.WidthWindowBound
import Mathlib.Basic.NNReal.Star

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

universe u

/-- The density premise in `thm:width` supplies a constant at the fixed dimension. -/
theorem width_density_constant (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ IsDensityConstant.{u} c hc D C := by
  obtain ⟨C, hcap⟩ := hDensity D
  exact ⟨C, hcap.choose, hcap⟩

-- Substituting the depth lower bound in `K` costs at most the scale factor.
private theorem width_depth_rpow (a b s m : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hb : 1 ≤ b) (hs : 0 < s) (hscale : s ≤ b * m) : m ^ (-a) ≤ b * s ^ (-a) := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hdepth : s / b ≤ m := (div_le_iff₀ hbpos).2 (by simpa only [mul_comm m b] using hscale)
  have hbpow : b ^ a ≤ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb ha₁
  calc
    m ^ (-a) ≤ (s / b) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hs hbpos) hdepth (neg_nonpos.mpr ha.le)
    _ = b ^ a * s ^ (-a) := by
      rw [Real.div_rpow hs.le hbpos.le, Real.rpow_neg hbpos.le, div_inv_eq_mul, mul_comm]
    _ ≤ b * s ^ (-a) := mul_le_mul_of_nonneg_right hbpow (Real.rpow_nonneg hs.le _)

-- Preserve the named premises of the stated theorem.
set_option linter.unusedVariables false in
/-- The small-width bound `thm:width` for A₊, using `width_small_ball_window` for `low` and `thm:width#upper`. -/
theorem width_bound_provider_of_deps
    (h_width_small_ball_window : ∀ {Ω : Type u} [MeasurableSpace Ω]
      {D : ℕ+} {L : TorusSize} (P : Measure Ω) [IsProbabilityMeasure P]
      (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
      (C : ℝ≥0) (hC : 1 ≤ C) (hcap : IsDensityConstant.{u} c hc D C)
      (f : ℝ → ℝ) (hf : LogConcaveDensity f)
      (η : ℕ × Sites D (.torus L) → Ω → ℝ) (hη : IIDNoise P f hf η)
      (h₀ : Ω → Sites D (.torus L) → ℝ) (hh₀ : IsIndependentInitial P η h₀)
      (k : ℕ) (hk : 2 ≤ k) (t : ℕ) (m : ℕ+) (hmt : m.val ≤ t)
      (hL : 16 * k * m.val ≤ L.val) (u : ℝ) (hu : 0 < u),
      let κ := kappa c hc D C hC f hf m
      κ < ⊤ ∧ P {ω | widthAt η h₀ t ω ≤ u} ≤
        ENNReal.ofReal ((32 * κ.toReal * u) ^ (k - 1)))
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) (k : ℕ) (hk : 2 ≤ k) :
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
              (le_min ht (by omega)) u hu := by
  -- Fix the density constant and the width-bound constant before the noise space.
  obtain ⟨C, hC, hcap⟩ := width_density_constant c hc _hDensity D
  let Cdk : ℝ≥0 := (2 : ℝ≥0) ^ (10 : ℕ) * k * C
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hkpos : 0 < k := by omega
  have hCdk : 0 < Cdk := by
    dsimp only [Cdk]
    positivity
  refine ⟨Cdk, hCdk, ?_⟩
  intro f hf L hL t ht Ω _mΩ P _hP η _hη h₀ _hh₀ W u hu
  -- Use the same depth for the time guard, the sampling window, and the cap.
  obtain ⟨hm, hmt, hmL, hscale⟩ := width_depth k L.val t hk hL ht
  let m : ℕ+ := ⟨min t (L.val / (16 * k)), hm⟩
  let s := min t L.val
  have hs : 1 ≤ s := le_min ht (by omega)
  let κ := kappa c hc D C hC f hf m
  -- The tuple average combines `low` with `thm:width#upper`.
  have hwindow : P {ω | W ω ≤ u} ≤ ENNReal.ofReal ((32 * κ.toReal * u) ^ (k - 1)) :=
    (h_width_small_ball_window P c hc C hC hcap f hf η _hη h₀ _hh₀ k hk t m hmt hmL u hu).2
  -- Compare the negative powers using the scale bound and the exponent in `aD`.
  have hD : 1 ≤ ((D : ℕ) + 1 : ℕ) := by omega
  have hDR : 1 ≤ (((D : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast hD
  have ha : 0 < aD c hc D := div_pos hc.1 (sq_pos_of_pos (zero_lt_one.trans_le hDR))
  have ha₁ : aD c hc D ≤ 1 := div_le_one_of_le₀ (hc.2.trans (one_le_pow₀ hDR)) (by positivity)
  have hb : 1 ≤ (32 * (k : ℝ)) := by exact_mod_cast (show 1 ≤ 32 * k by omega)
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast m.pos
  have hscale_real : (s : ℝ) ≤ (32 * (k : ℝ)) * m := by
    change ((min t L.val : ℕ) : ℝ) ≤ (32 * (k : ℝ)) * ((min t (L.val / (16 * k)) : ℕ) : ℝ)
    rw [Nat.cast_min t L.val]
    exact hscale
  have hdepth_pow : (m : ℝ) ^ (-aD c hc D) ≤ (32 * (k : ℝ)) * (s : ℝ) ^ (-aD c hc D) :=
    width_depth_rpow (aD c hc D) (32 * (k : ℝ)) s m ha ha₁ hb hspos hscale_real
  -- The positive finite norm permits comparison in ℝ and conversion back to ℝ≥0∞.
  let M := densityNorm (ENNReal.ofReal ∘ f)
  obtain ⟨hMpos, hMfinite⟩ : 0 < M ∧ M < ⊤ := density_norm_pos_finite hf
  have hMreal : 0 < M.toReal := ENNReal.toReal_pos hMpos.ne' hMfinite.ne
  have hκle : κ.toReal ≤ (32 * (k : ℝ)) * (C : ℝ) * M.toReal * (s : ℝ) ^ (-aD c hc D) := calc
    κ.toReal = (C : ℝ) * M.toReal * (m : ℝ) ^ (-aD c hc D) := by
      simp only [κ, kappa, ENNReal.toReal_mul, ENNReal.coe_toReal,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hmpos.le _), M]
    _ ≤ (C : ℝ) * M.toReal * ((32 * (k : ℝ)) * (s : ℝ) ^ (-aD c hc D)) :=
      mul_le_mul_of_nonneg_left hdepth_pow (mul_nonneg C.coe_nonneg hMreal.le)
    _ = _ := by ring
  -- The factor 32 in the tuple estimate gives the constant in `width-bd`.
  have hCdkReal : (Cdk : ℝ) = 32 * (32 * (k : ℝ)) * (C : ℝ) := by
    simp only [Cdk, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast]
    ring
  have hbase : 32 * κ.toReal * u ≤ (Cdk : ℝ) * M.toReal * (u * (s : ℝ) ^ (-aD c hc D)) := calc
    32 * κ.toReal * u ≤ 32 * ((32 * (k : ℝ)) * (C : ℝ) * M.toReal *
        (s : ℝ) ^ (-aD c hc D)) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκle (by norm_num)) hu.le
    _ = _ := by
      rw [hCdkReal]
      ring
  have htarget : widthProbabilityBound c hc D k hk Cdk hCdk f hf s hs u hu =
      ENNReal.ofReal (((Cdk : ℝ) * M.toReal * (u * (s : ℝ) ^ (-aD c hc D))) ^ (k - 1)) := by
    change (↑Cdk * M * ENNReal.ofReal (u * (s : ℝ) ^ (-aD c hc D))) ^ (k - 1) = _
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ (Cdk : ℝ) * M.toReal),
      ENNReal.ofReal_mul Cdk.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hMfinite.ne]
  change P {ω | W ω ≤ u} ≤ widthProbabilityBound c hc D k hk Cdk hCdk f hf s hs u hu
  rw [htarget]
  exact hwindow.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hbase _))

/-- The small-width bound `thm:width` holds uniformly over independent initial profiles. -/
theorem width_bound_provider (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+) (k : ℕ) (hk : 2 ≤ k) :
    ∃ (Cdk : ℝ≥0) (hCdk : 0 < Cdk),
      ∀ (f : ℝ → ℝ) (hf : LogConcaveDensity f)
        (L : TorusSize) (_hL : 16 * k ≤ L.val) (t : ℕ) (ht : 1 ≤ t)
        (Ω : Type u) [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
        (η : ℕ × Sites D (.torus L) → Ω → ℝ) (_hη : IIDNoise (D := D) (S := .torus L) P f hf η)
        (h₀ : Ω → Sites D (.torus L) → ℝ)
        (_hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀),
        let W := widthAt (D := D) (L := L) η h₀ t
        ∀ (u : ℝ) (hu : 0 < u),
          P {ω | W ω ≤ u} ≤
            widthProbabilityBound c hc D k hk Cdk hCdk f hf (min t L.val)
              (le_min ht (by omega)) u hu := by
  exact width_bound_provider_of_deps width_small_ball_window c hc _hDensity D k hk

end VarianceBound.GrowthRoughness
