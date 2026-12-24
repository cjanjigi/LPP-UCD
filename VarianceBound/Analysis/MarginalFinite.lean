module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import VarianceBound.Analysis.Prekopa

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace VarianceBound

local notation "LC" => LogConcave₀

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Integrating over midpoints with
one endpoint fixed multiplies the Lebesgue integral by two to the dimension. -/
theorem half_dilation (q : V I → ℝ≥0∞) (hq : Measurable q) (x : V I) :
    (∫⁻ z, q ((1 / 2 : ℝ) • (x + z))) = (2 : ℝ≥0∞) ^ Fintype.card I * ∫⁻ z, q z := by
  -- Translation of the free endpoint preserves the integral.
  have htranslate : (∫⁻ z, q ((1 / 2 : ℝ) • (x + z))) = ∫⁻ z, q ((1 / 2 : ℝ) • z) := by
    simpa only [add_comm x] using
      (lintegral_add_right_eq_self (μ := volume) (fun z => q ((1 / 2 : ℝ) • z)) x)
  -- Push Lebesgue measure through the scalar dilation and evaluate its factor.
  have hmap : Measure.map ((1 / 2 : ℝ) • ·) (volume : Measure (V I)) =
      ((2 : ℝ≥0∞) ^ Fintype.card I) • volume := by
    rw [Measure.map_addHaar_smul _ (by norm_num : (1 / 2 : ℝ) ≠ 0), Module.finrank_pi,
      ← inv_pow, one_div, inv_inv, abs_of_nonneg (pow_nonneg (by norm_num) _),
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  -- Integrate against the scaled pushforward measure.
  rw [htranslate, ← lintegral_map hq (measurable_const_smul (1 / 2 : ℝ)), hmap,
    lintegral_smul_measure]
  rfl

/-- For a log-concave function of
positive finite mass, its square-root integral is positive and finite and
gives a pointwise midpoint bound. -/
theorem lc_half_integral (p : V I → ℝ≥0∞) (hm : Measurable p) (hl : LC p)
    (h0 : 0 < LInt p) (hfin : LInt p < ⊤) :
    let B := ∫⁻ z, p z ^ (1 / 2 : ℝ)
    0 < B ∧ B < ⊤ ∧ ∀ x, p x ^ (1 / 2 : ℝ) * B ≤ (2 : ℝ≥0∞) ^ Fintype.card I * LInt p := by
  intro B
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  -- The square root has the same support as p, so its integral is positive.
  have hroot : Measurable (fun z => p z ^ (1 / 2 : ℝ)) := hm.pow_const _
  have hsupport : Function.support (fun z => p z ^ (1 / 2 : ℝ)) = Function.support p := by
    ext z
    exact not_congr (ENNReal.rpow_eq_zero_iff_of_pos hhalf)
  have hB0 : 0 < B := by
    change 0 < ∫⁻ z, p z ^ (1 / 2 : ℝ)
    rw [lintegral_pos_iff_support hroot, hsupport]
    exact (lintegral_pos_iff_support hm).mp h0
  -- Integrate the midpoint inequality and use Lemma 22 to get (15).
  have hmidpoint (x z : V I) :
      p x ^ (1 / 2 : ℝ) * p z ^ (1 / 2 : ℝ) ≤ p ((1 / 2 : ℝ) • (x + z)) := by
    rw [smul_add]
    exact hl x z _ _ hhalf hhalf (by norm_num)
  have hproduct (x : V I) :
      p x ^ (1 / 2 : ℝ) * B ≤ (2 : ℝ≥0∞) ^ Fintype.card I * LInt p := calc
    _ = ∫⁻ z, p x ^ (1 / 2 : ℝ) * p z ^ (1 / 2 : ℝ) :=
      (lintegral_const_mul _ hroot).symm
    _ ≤ ∫⁻ z, p ((1 / 2 : ℝ) • (x + z)) := lintegral_mono (hmidpoint x)
    _ = _ := half_dilation p hm x
  -- A positive value of p in (15) rules out an infinite B.
  have hD : (2 : ℝ≥0∞) ^ Fintype.card I * LInt p < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) hfin
  have hpositive : ∃ x, p x ≠ 0 := by
    by_contra! hzero
    have hp : p = 0 := funext hzero
    exact h0.ne' (hp.symm ▸ lintegral_zero)
  obtain ⟨x₀, hx₀⟩ := hpositive
  have hBfin : B < ⊤ := ENNReal.lt_top_of_mul_ne_top_right ((hproduct x₀).trans_lt hD).ne
    (fun heq => hx₀ ((ENNReal.rpow_eq_zero_iff_of_pos hhalf).mp heq))
  exact ⟨hB0, hBfin, hproduct⟩

/-- A measurable log-concave function of positive
finite Lebesgue mass has a finite uniform pointwise bound. -/
theorem lc_bounded (p : V I → ℝ≥0∞) (hm : Measurable p) (hl : LC p)
    (h0 : 0 < LInt p) (hfin : LInt p < ⊤) :
    ∃ C : ℝ≥0, ∀ x, p x ≤ C := by
  let B := ∫⁻ z, p z ^ (1 / 2 : ℝ)
  let D := (2 : ℝ≥0∞) ^ Fintype.card I * LInt p
  obtain ⟨hB0, hBfin, hproduct⟩ := lc_half_integral p hm hl h0 hfin
  have hD : D < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) hfin
  -- Divide by B, square, and represent the finite bound in NNReal.
  have hcap : (D / B) ^ (2 : ℕ) < ⊤ :=
    ENNReal.pow_lt_top (ENNReal.div_lt_top hD.ne hB0.ne')
  refine ⟨((D / B) ^ (2 : ℕ)).toNNReal, fun x => ?_⟩
  rw [ENNReal.coe_toNNReal hcap.ne]
  have hquotient : p x ^ (1 / 2 : ℝ) ≤ D / B :=
    (ENNReal.le_div_iff_mul_le (.inl hB0.ne') (.inl hBfin.ne)).2 (hproduct x)
  calc
    p x = (p x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num [ENNReal.rpow_one]
    _ ≤ (D / B) ^ (2 : ℕ) := pow_le_pow_left hquotient 2

/-- Tonelli identifies the mass
of the actual marginal with the joint mass. -/
private theorem lintegral_marginal {h : V J × V I → ℝ≥0∞} (hm : Measurable h) :
    (∫⁻ x, ∫⁻ y, h (x, y)) = LInt h :=
  (lintegral_prod h hm.aemeasurable).symm

/-- A measurable
log-concave joint density of positive finite mass has a uniformly bounded marginal. -/
theorem marginal_bounded {h : V J × V I → ℝ≥0∞} (hm : Measurable h) (hl : LC h)
    (h0 : 0 < LInt h) (hfin : LInt h < ⊤) :
    ∃ C : ℝ≥0, ∀ x, (∫⁻ y, h (x, y)) ≤ C := by
  -- Theorem A gives measurability and log-concavity of the actual marginal.
  obtain ⟨hmarg, hlmarg⟩ := prekopa hm hl
  -- Tonelli transfers strict positivity and finiteness to that same marginal.
  have hmass := lintegral_marginal hm
  have hpos : 0 < ∫⁻ x, ∫⁻ y, h (x, y) := hmass.symm ▸ h0
  have hfinite : (∫⁻ x, ∫⁻ y, h (x, y)) < ⊤ := hmass.symm ▸ hfin
  exact lc_bounded _ hmarg hlmarg hpos hfinite

/-- A zero-mass joint density has an almost
everywhere zero marginal. If its positivity set is open, both functions
vanish everywhere. -/
theorem marginal_zero_mass {h : V J × V I → ℝ≥0∞} (hm : Measurable h) (hl : LC h)
    (h0 : LInt h = 0) :
    (fun x => ∫⁻ y, h (x, y)) =ᵐ[volume] 0 ∧
      (IsOpen {w | 0 < h w} → (∀ w, h w = 0) ∧ ∀ x, (∫⁻ y, h (x, y)) = 0) := by
  -- Tonelli gives zero marginal mass, so the measurable marginal is zero almost everywhere.
  have hmass : (∫⁻ x, ∫⁻ y, h (x, y)) = 0 := (lintegral_marginal hm).trans h0
  refine ⟨(lintegral_eq_zero_iff (prekopa hm hl).1).mp hmass, fun ho => ?_⟩
  -- An open nonempty positivity set would have positive Lebesgue measure and mass.
  have hzero (w : V J × V I) : h w = 0 := by
    by_contra hw
    have hne : {w | 0 < h w}.Nonempty := ⟨w, pos_iff_ne_zero.mpr hw⟩
    have hvol : 0 < volume {w | 0 < h w} := ho.measure_pos _ hne
    have hpos : 0 < LInt h := (lintegral_pos_iff_support hm).mpr
      (by simpa only [Function.support, pos_iff_ne_zero] using hvol)
    exact hpos.ne' h0
  -- Every section is then identically zero.
  exact ⟨hzero, fun x => by simp only [hzero, lintegral_zero]⟩

end VarianceBound
