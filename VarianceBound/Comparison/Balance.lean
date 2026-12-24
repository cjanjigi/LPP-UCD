module

public import VarianceBound.Common.PlanDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import VarianceBound.Comparison.AffinityLoss
import VarianceBound.Comparison.BalanceAux
import VarianceBound.Comparison.Distances
import VarianceBound.Comparison.Overlap

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

attribute [local instance 1] Fintype.ofFinite

local notation "LC" => LogConcave₀

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {p : PDF (W d n)} {D E P : Block n}

private theorem balanced_rate_le_add (hl : LC p) (h : BalanceAt p π D E P) :
    pairA p hl π D E h.disjoint ≤ blockA p hl π D + blockA p hl π E := by
  let Ds := twoBlocks D E h.disjoint
  let G := recordPDF p π Ds
  let v := balDir π D E h.disjoint
  let UD := U (coarsePDF p π D) (blockDir π D)
  let UE := U (coarsePDF p π E) (blockDir π E)
  have hTV (t : ℝ) : U G v t ≤ UD t + UE t := by
    let wD := t • sumVec π Ds 0
    let wE := t • sumVec π Ds 1
    let GD := translate G wD
    let GE := translate G wE
    -- Undo the first single shift to identify their relative displacement.
    have hshift : TV GD GE = U G v t := by
      have hv : t • v.vec = wE - wD := by
        simp only [v, balDir, directionFor_vec, balVec, smul_sub, Ds, wD, wE]
      change ((∫⁻ x, edist (GD x) (GE x)) / 2).toReal =
        ((∫⁻ x, edist (G x) (translate G (t • v.vec) x)) / 2).toReal
      rw [← lintegral_add_right_eq_self (fun x => edist (GD x) (GE x)) wD]
      congr 2
      apply lintegral_congr
      intro x
      change edist (G (x + wD - wD)) (G (x + wD - wE)) = _
      rw [add_sub_cancel_right, hv]
      exact congrArg (fun z => edist (G x) (G z)) (by
        change x + wD - wE = x - (wE - wD)
        abel)
    have htriangle := tvDist_triangle GD.law G.law GE.law
    rw [tvDist_law_eq, tvDist_law_eq, tvDist_law_eq, hshift,
      show TV GD G = TV G GD by simp only [TV, edist_comm]] at htriangle
    -- Project each single-block translation to the same joint record.
    let left := oneBlock_twoBlocks_left π D E h.disjoint
    let right := oneBlock_twoBlocks_right π D E h.disjoint
    have hD := (record_contract p hl left).2.2.1 (sumVec π (oneBlock D) 0) t
    have hE := (record_contract p hl right).2.2.1 (sumVec π (oneBlock E) 0) t
    rw [left.push_sumVec (j := 0) (a := 0) Finset.Subset.rfl] at hD
    rw [right.push_sumVec (j := 0) (a := 1) Finset.Subset.rfl] at hE
    have hD' : TV G GD ≤ UD t := by
      simpa only [UD, U, blockDir, directionFor_vec] using hD.1
    have hE' : TV G GE ≤ UE t := by
      simpa only [UE, U, blockDir, directionFor_vec] using hE.1
    linarith only [htriangle, hD', hE']
  have hM := (A_spec G (record_pdf p hl π Ds).2.1 v).2.1
  have hD := (A_spec (coarsePDF p π D) (record_pdf p hl π (oneBlock D)).2.1 (blockDir π D)).2.1
  have hE := (A_spec (coarsePDF p π E) (record_pdf p hl π (oneBlock E)).2.1 (blockDir π E)).2.1
  apply le_of_tendsto_of_tendsto' hM (hD.add hE)
  intro t
  change U G v t.val / t.val ≤ UD t.val / t.val + UE t.val / t.val
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hTV t.val) t.property.le

private theorem blockA_le_of_B (hl : LC p) {D P : Block n} {γ : ℝ} (hγ : γ ≤ 1)
    (hD : blockB p π D ≤ ENNReal.ofReal (1 + γ) * blockB p π P) :
    blockA p hl π D ≤ (8 / hellingerLowerConst) ^ 2 * blockA p hl π P := by
  let A_D := blockA p hl π D
  let A_P := blockA p hl π P
  have hD₀ : 0 < A_D :=
    (A_spec (coarsePDF p π D) (record_pdf p hl π (oneBlock D)).2.1 (blockDir π D)).1
  have hP₀ : 0 < A_P :=
    (A_spec (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1 (blockDir π P)).1
  have hD' : ENNReal.ofReal (hellingerLowerConst * Real.sqrt A_D) ≤ blockB p π D :=
    (hellinger_rate_explicit (coarsePDF p π D) (record_pdf p hl π (oneBlock D)).2.1
      (blockDir π D)).1
  have hP' : blockB p π P ≤ ENNReal.ofReal (4 * Real.sqrt A_P) :=
    (hellinger_rate_explicit (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1
      (blockDir π P)).2
  have hB := hD'.trans (hD.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (show 1 + γ ≤ 2 by linarith only [hγ])) hP'))
  rw [← ENNReal.ofReal_mul (by norm_num), show 2 * (4 * Real.sqrt A_P) = 8 * Real.sqrt A_P by ring]
    at hB
  have hs : Real.sqrt A_D ≤ (8 / hellingerLowerConst) * Real.sqrt A_P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hellingerLowerConst_pos, mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB
  have hs₂ := pow_le_pow_left₀ (Real.sqrt_nonneg A_D) hs 2
  rwa [mul_pow, Real.sq_sqrt hD₀.le, Real.sq_sqrt hP₀.le] at hs₂

private theorem time_window_mass {a A_P : ℝ} (ha : 0 < a) (hP : 0 < A_P) :
    let w := fun t : ℝ => t ^ (-3 / 2 : ℝ)
    let s := Icc (a / A_P) (2 * a / A_P)
    IntegrableOn w s ∧ (∫⁻ t in s, ENNReal.ofReal (w t)) =
      ENNReal.ofReal ((2 - Real.sqrt 2) / Real.sqrt a * Real.sqrt A_P) := by
  dsimp only
  have hlo : 0 < a / A_P := div_pos ha hP
  have hab : a / A_P ≤ 2 * a / A_P :=
    div_le_div_of_nonneg_right (by linarith only [ha]) hP.le
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-3 / 2 : ℝ)) volume (a / A_P) (2 * a / A_P) :=
    (continuousOn_id.rpow_const (fun t ht => Or.inl
      (ne_of_gt (hlo.trans_le ((uIcc_of_le hab ▸ ht).1))))).intervalIntegrable
  have hset : IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Icc (a / A_P) (2 * a / A_P)) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint
  refine ⟨hset, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hset
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      exact Real.rpow_nonneg (hlo.trans_le ht.1).le _)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hab]; exact fun hz => hlo.not_ge hz.1⟩)]
  norm_num only [show (-3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num]
  rw [Real.rpow_neg (hlo.trans_le hab).le, Real.rpow_neg hlo.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity : 0 ≤ 2 * a), Real.sqrt_div ha.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h₂ : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [h₂, (Real.sqrt_pos.2 ha).ne', (Real.sqrt_pos.2 hP).ne']
  nlinarith only [hs₂]

/-- Shifted Hellinger distance is measurable in time. This repeats the argument of the
private `measurable_hellinger_shift` in `AffinityLoss.lean:35` for `V I`. -/
private theorem measurable_shift_loss {I : Type*} [Fintype I] (r : PDF (V I)) (v : V I) :
    Measurable (fun t : ℝ => H2 r (translate r (t • v))) := by
  have hm : Measurable (fun tx : ℝ × V I =>
      (r tx.2 * r (tx.2 - tx.1 • v)) ^ (1 / 2 : ℝ)) :=
    ((r.measurable_density.comp measurable_snd).mul
      (r.measurable_density.comp (measurable_snd.sub (measurable_fst.smul_const v)))).pow_const _
  exact measurable_const.sub hm.lintegral_prod_right'.ennreal_toReal

private theorem measurable_loss (h : BalanceAt p π D E P) : Measurable (Δ h) := by
  let Ds := twoBlocks D E h.disjoint
  have hP := measurable_shift_loss (coarsePDF p π P) (sumVec π (oneBlock P) 0)
  have hD := measurable_shift_loss (recordPDF p π Ds) (sumVec π Ds 0)
  have hE := measurable_shift_loss (recordPDF p π Ds) (sumVec π Ds 1)
  exact (hD.sub hP).add (hE.sub hP)

private theorem exists_time_loss_le (hl : LC p) (h : BalanceAt p π D E P)
    {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ)
    (hD : blockB p π D ≤ ENNReal.ofReal (1 + γ) * blockB p π P)
    (hE : blockB p π E ≤ ENNReal.ofReal (1 + γ) * blockB p π P) :
    let A_P := blockA p hl π P
    let c_a := (2 - Real.sqrt 2) / Real.sqrt a
    ∃ t ∈ Icc (a / A_P) (2 * a / A_P), Δ h t ≤ 8 * γ / c_a := by
  dsimp only
  let A_P := blockA p hl π P
  let c_a := (2 - Real.sqrt 2) / Real.sqrt a
  have hP : 0 < A_P :=
    (A_spec (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1 (blockDir π P)).1
  have hca : 0 < c_a := div_pos (sub_pos.mpr (Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)))
    (Real.sqrt_pos.2 ha)
  let μ := (volume : Measure ℝ).comap (Subtype.val : PosTime → ℝ)
  let w (t : PosTime) := ENNReal.ofReal (t.val ^ (-3 / 2 : ℝ))
  let ν := μ.withDensity w
  let s := Icc (a / A_P) (2 * a / A_P)
  let S := (Subtype.val : PosTime → ℝ) ⁻¹' s
  let f (t : PosTime) := ENNReal.ofReal (Δ h t.val)
  have hw : Measurable w := (measurable_subtypeVal.pow_const _).ennreal_ofReal
  have hf : Measurable f := ((measurable_loss h).comp measurable_subtypeVal).ennreal_ofReal
  have hS : MeasurableSet S := measurable_subtypeVal measurableSet_Icc
  have hspos : s ⊆ Ioi (0 : ℝ) := fun _ ht => (div_pos ha hP).trans_le ht.1
  -- The window has mass c_a times the square root of the parent rate.
  have hmass : ν S = ENNReal.ofReal (c_a * Real.sqrt A_P) := by
    rw [withDensity_apply _ hS]
    change (∫⁻ t in S, ENNReal.ofReal (t.val ^ (-3 / 2 : ℝ)) ∂μ) = _
    rw [setLIntegral_subtype measurableSet_Ioi S (fun t : ℝ =>
      ENNReal.ofReal (t ^ (-3 / 2 : ℝ)))]
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hspos]
    exact (time_window_mass ha hP).2
  have hpos : ν S ≠ 0 := by rw [hmass]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfin : ν S ≠ ∞ := hmass ▸ ENNReal.ofReal_ne_top
  obtain ⟨t, ht, havg⟩ := exists_le_setLAverage hpos hfin hf.aemeasurable
  have hupper : blockB p π P ≤ ENNReal.ofReal (4 * Real.sqrt A_P) :=
    (hellinger_rate_explicit (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1
      (blockDir π P)).2
  have hLoss := balanceLoss_integral_le hl h γ hγ hD hE
  have hnum : (∫⁻ t in S, f t ∂ν) ≤ ENNReal.ofReal ((8 * γ) * Real.sqrt A_P) := by
    calc
      _ ≤ ∫⁻ t, f t ∂ν := lintegral_mono' restrict_le_self le_rfl
      _ = ∫⁻ t, f t * w t ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw hf]
        exact lintegral_congr (fun t => mul_comm (w t) (f t))
      _ ≤ _ := by
        have hb := hLoss.trans (mul_le_mul' le_rfl hupper)
        rw [← ENNReal.ofReal_mul (by positivity), show (2 * γ) * (4 * Real.sqrt A_P) =
          (8 * γ) * Real.sqrt A_P by ring] at hb
        exact hb
  refine ⟨t.val, ht, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rw [setLAverage_eq] at havg
  apply havg.trans
  rw [hmass]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2
  rw [← ENNReal.ofReal_mul (by positivity),
    show 8 * γ / c_a * (c_a * Real.sqrt A_P) = (8 * γ) * Real.sqrt A_P by
      rw [← mul_assoc, div_mul_cancel₀ _ hca.ne']]
  exact hnum

/-- The absolute constant in `lem:balance` makes the two Hellinger-rate
comparisons in `eq:hgap` imply the balanced translation-rate bound. -/
theorem balance : ∃ cH : Set.Ioo (0 : ℝ) 1, Balance cH := by
  -- Fix the window and the constant before the density, blocks and tolerance.
  let K := 2 * (8 / hellingerLowerConst) ^ 2
  have hK : 0 < K := mul_pos (by norm_num)
    (sq_pos_of_pos (div_pos (by norm_num) hellingerLowerConst_pos))
  let a := min (1 / 64 : ℝ) (1 / (2 * K))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 / 64 := min_le_left ..
  have ha₂ : 2 * a * K ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_right (1 / 64) (1 / (2 * K)))
    linarith only [h]
  let c_a := (2 - Real.sqrt 2) / Real.sqrt a
  have hca : 0 < c_a := div_pos (sub_pos.mpr (Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)))
    (Real.sqrt_pos.2 ha)
  let cH := min (1 / 2 : ℝ) (a ^ 2 * c_a / 512)
  have hcH : 0 < cH := lt_min (by norm_num) (by positivity)
  refine ⟨⟨cH, hcH, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro d n b hn p hl π D E P h ξ hξ hξ₁ hD hE
  let γ := cH * ξ ^ 2
  have hγ : 0 ≤ γ := mul_nonneg hcH.le (sq_nonneg _)
  have hγ₁ : γ ≤ 1 := by
    have hsq := pow_le_pow_left₀ hξ.le hξ₁ 2
    exact (mul_le_of_le_one_right hcH.le (by simpa only [one_pow] using hsq)).trans
      ((min_le_left _ _).trans (by norm_num))
  let M := pairA p hl π D E h.disjoint
  let A_P := blockA p hl π P
  have hM : 0 < M := (A_spec (recordPDF p π (twoBlocks D E h.disjoint))
    (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint)).1
  have hP : 0 < A_P :=
    (A_spec (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1 (blockDir π P)).1
  -- Compare the balanced rate to the parent rate using both refinement bounds.
  have hMP : M ≤ K * A_P := by
    have hsum := balanced_rate_le_add hl h
    have hD' := blockA_le_of_B hl hγ₁ hD
    have hE' := blockA_le_of_B hl hγ₁ hE
    dsimp only [K, M, A_P]
    linarith only [hsum, hD', hE']
  have hmin := (affinity_loss hl h γ hγ hD hE).2
  have hwindow (t : ℝ) (ht : t ∈ Icc (a / A_P) (2 * a / A_P)) :
      M ≤ (8 * A_P / a) * Real.sqrt (Δ h t) := by
    have ht₀ : 0 < t := (div_pos ha hP).trans_le ht.1
    have htP := (le_div_iff₀ hP).mp ht.2
    have htM : t * M ≤ 1 := calc
      _ ≤ t * (K * A_P) := mul_le_mul_of_nonneg_left hMP ht₀.le
      _ = (t * A_P) * K := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right htP hK.le).trans ha₂
    have hclip : 1 / 8 + 4 * t * A_P ≤ 1 / 4 := by linarith only [htP, ha₁]
    have hupper := (balanced_tv_le_min_add hl h ht₀.le).2.trans (add_le_add (hmin t).2
      (mul_le_mul_of_nonneg_left hclip (mul_nonneg ht₀.le hM.le)))
    have hlower : 1 - Real.exp (-(t * M)) ≤ U_bal_pdf p π D E h.disjoint t := by
      rw [← neg_mul]
      exact (overlap_bound (recordPDF p π (twoBlocks D E h.disjoint))
        (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint) t ht₀.le).1
    have htM₀ := mul_nonneg ht₀.le hM.le
    have hquad := balance_exp_lower htM₀
    have hsq := mul_le_of_le_one_right htM₀ htM
    have hpoint : t * M ≤ 8 * Real.sqrt (Δ h t) := by
      nlinarith only [hquad, hsq, hlower, hupper]
    have hsmall : a ≤ t * A_P := (div_le_iff₀ hP).mp ht.1
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    calc
      M * a ≤ M * (t * A_P) := mul_le_mul_of_nonneg_left hsmall hM.le
      _ = (t * M) * A_P := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hpoint hP.le using 1
        ring
  -- Select a time by the weighted average and apply the chosen c_H.
  obtain ⟨t, ht, hΔ⟩ := exists_time_loss_le hl h ha hγ hD hE
  have hclose : Δ h t ≤ (a * ξ / 8) ^ 2 := by
    have hc := (le_div_iff₀ (by norm_num : (0 : ℝ) < 512)).mp
      (min_le_right (1 / 2 : ℝ) (a ^ 2 * c_a / 512))
    have hb := (div_le_iff₀ hca).mpr (show 8 * γ ≤ (a * ξ / 8) ^ 2 * c_a by
      have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg ξ)
      dsimp only [γ, cH]
      nlinarith only [hh])
    exact hΔ.trans hb
  have hs := Real.sqrt_le_sqrt hclose
  rw [Real.sqrt_sq (by positivity : 0 ≤ a * ξ / 8)] at hs
  have hscale : 0 ≤ 8 * A_P / a := by positivity
  calc
    M ≤ (8 * A_P / a) * Real.sqrt (Δ h t) := hwindow t ht
    _ ≤ (8 * A_P / a) * (a * ξ / 8) := mul_le_mul_of_nonneg_left hs hscale
    _ = ξ * A_P := by field_simp

end

end VarianceBound.Fluctuation
