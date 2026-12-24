module

public import VarianceBound.Comparison.AffinityLossAux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Comparison.Distances
import VarianceBound.Comparison.Overlap

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

attribute [local instance 1] Fintype.ofFinite

local notation "LC" => LogConcave₀

/-- The height integrand decreases after division by positive time. The proof repeats
the private `U_eq_lintegral_level` in `TranslationRate.lean:163` and the private
`lintegral_edist_pdf_le` in `Distances.lean:35` for the density and its translate. -/
private theorem quotient_antitone {I : Type*} [Fintype I]
    (r : PDF (ℝ × V I)) (hr : LC r) {s t : PosTime} (hst : s.val ≤ t.val) :
    rightQuot (U r sumDirection) t ≤ rightQuot (U r sumDirection) s := by
  let length (z : V I) (h : ℝ) := volume {x : ℝ | ENNReal.ofReal h < r (x, z)}
  let f (u : PosTime) (xz : ℝ × V I) := edist (r xz) (r (xz.1 - u.val, xz.2))
  have hq (u : PosTime) : rightQuot (U r sumDirection) u =
      (((∫⁻ xz, f u xz) / 2) / ENNReal.ofReal u.val).toReal := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal u.property.le]
    simp only [rightQuot, U, TV, translate, sumDirection, Prod.sub_def, Prod.smul_mk,
      smul_eq_mul, mul_one, smul_zero, sub_zero, f]
  -- Divide the layer-cake identity by time before comparing the height integrands.
  have hquot (u : PosTime) :
      ((∫⁻ xz, f u xz) / 2) / ENNReal.ofReal u.val =
        ∫⁻ z, ∫⁻ h in Ioi (0 : ℝ), min 1 (length z h / ENNReal.ofReal u.val) := by
    have hm₁ := r.measurable_density
    have hm₂ := hm₁.comp ((measurable_fst.sub_const u.val).prodMk measurable_snd)
    have hf : Measurable (f u) := by
      simp only [f, ENNReal.edist_eq_max]
      exact (hm₁.sub hm₂).max (hm₂.sub hm₁)
    have hl (z : V I) : Measurable (length z) :=
      measurable_measure_prodMk_right
        (s := {w : ℝ × ℝ | ENNReal.ofReal w.2 < r (w.1, z)})
        (measurableSet_lt measurable_snd.ennreal_ofReal
          ((r.measurable_density.comp measurable_prodMk_right).comp measurable_fst))
    have hu : ENNReal.ofReal u.val ≠ 0 := (ENNReal.ofReal_pos.mpr u.property).ne'
    rw [volume_eq_prod, lintegral_prod_symm _ hf.aemeasurable]
    have hheight :
        (∫⁻ z, ∫⁻ x, f u (x,z)) / 2 =
          ∫⁻ z, ∫⁻ h in Ioi (0 : ℝ), min (ENNReal.ofReal u.val) (length z h) := by
      simp only [div_eq_mul_inv]
      rw [← lintegral_mul_const' _ _ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)]
      apply lintegral_congr
      intro z
      exact fiber_tv r hr u.val u.property.le z
    rw [hheight]
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hu)]
    apply lintegral_congr
    intro z
    rw [← lintegral_mul_const _ (measurable_const.min (hl z))]
    apply lintegral_congr
    intro h
    rw [min_mul, ENNReal.mul_inv_cancel hu ENNReal.ofReal_ne_top, div_eq_mul_inv]
  have hfin : (∫⁻ xz, f s xz) ≠ ∞ := by
    let r' := translate r ((s.val, 0) : ℝ × V I)
    have hle : (∫⁻ xz, f s xz) ≤ 2 := by
      calc
        _ ≤ ∫⁻ xz, r xz + r' xz := by
          apply lintegral_mono
          intro xz
          simp only [f, r', translate, Prod.sub_def, sub_zero]
          rw [ENNReal.edist_eq_max]
          exact max_le (tsub_le_self.trans le_self_add) (tsub_le_self.trans le_add_self)
        _ = 2 := by
          rw [lintegral_add_left r.measurable_density]
          change LInt r.density + LInt r'.density = _
          rw [r.unit_mass, r'.unit_mass]
          norm_num
    exact ne_top_of_le_ne_top (by norm_num) hle
  rw [hq, hq]
  apply ENNReal.toReal_mono (ENNReal.div_ne_top
    (ENNReal.div_ne_top hfin (by norm_num)) (ENNReal.ofReal_pos.mpr s.property).ne')
  rw [hquot, hquot]
  exact lintegral_mono fun z => lintegral_mono fun h =>
    min_le_min_left _ (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hst) (length z h))

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {p : PDF (W d n)} {D E P : Block n}

local notation "Residual" => BalanceResidual π D E P

private def fiberDirection (h : BalanceAt p π D E P) : Direction (Residual h.disjoint) :=
  directionFor ((1 : ℝ), (0 : V _)) (by
    intro he
    exact one_ne_zero (congrArg Prod.fst he))

private theorem fiber_U (hl : LC p) (h : BalanceAt p π D E P)
    (y : PositiveMarginal p π P) (t : ℝ) :
    U (q hl h y) (fiberDirection h) t = dy hl h t y ∧
      U (q hl h y) sumDirection t = dy hl h t y := by
  constructor
  · simp only [fiberDirection, U, directionFor_vec, dy, TV, edist_comm]
  · simp only [U, sumDirection, dy, TV, edist_comm]

private def rateTime (k : ℕ) : PosTime :=
  ⟨1 / ((k : ℝ) + 1), by
    change 0 < _
    positivity⟩

private theorem rateTime_tendsto : Tendsto rateTime atTop rightTime := by
  apply tendsto_comap_iff.mpr
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (rateTime k).property⟩

/-- The height comparison orders the fiber quotients along times `1/(k+1)`, and
`eq:peak` identifies their pointwise supremum with the fiber rate. -/
private theorem fiber_rate_iSup (hl : LC p) (h : BalanceAt p π D E P) :
    let F := fun (k : ℕ) (y : PositiveMarginal p π P) =>
      ENNReal.ofReal (dy hl h (rateTime k).val y / (rateTime k).val)
    Monotone F ∧ ∀ y, (⨆ k, F k y) =
      ENNReal.ofReal (A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)) := by
  dsimp only
  -- The height formula makes the difference quotients increase along the sequence.
  have hmono : Monotone (fun (k : ℕ) (y : PositiveMarginal p π P) =>
      ENNReal.ofReal (dy hl h (rateTime k).val y / (rateTime k).val)) := by
    intro i j hij y
    apply ENNReal.ofReal_le_ofReal
    rw [← (fiber_U hl h y (rateTime i).val).2, ← (fiber_U hl h y (rateTime j).val).2]
    apply quotient_antitone (q hl h y) (balance_fiber_lc hl h y)
    change 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  refine ⟨hmono, fun y => ?_⟩
  let r := q hl h y
  have hpeak := (tendsto_rightQuot_iff (U r sumDirection) _).mpr
    (rate_peak r (balance_fiber_lc hl h y)).2.2.1
  -- The normalized peak formula gives the rate in the prescribed direction.
  have hlim : Tendsto (rightQuot (U r (fiberDirection h))) rightTime
      (𝓝 (LInt (Peak r)).toReal) := by
    refine hpeak.congr fun t => ?_
    rw [rightQuot, rightQuot, (fiber_U hl h y t.val).1, (fiber_U hl h y t.val).2]
  have hid : (LInt (Peak r)).toReal = A r (balance_fiber_lc hl h y) (fiberDirection h) :=
    tendsto_nhds_unique hlim (A_spec r (balance_fiber_lc hl h y) (fiberDirection h)).2.1
  change _ = ENNReal.ofReal (A r (balance_fiber_lc hl h y) (fiberDirection h))
  rw [← hid]
  apply tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => hmono hij y)
  exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.comp rateTime_tendsto)).congr
    fun k => by simp only [Function.comp_apply, rightQuot, r, (fiber_U hl h y _).1]

/-- The `balance-clip` step of `lem:balance` cites `eq:peak` for the fiberwise limits.
Monotone convergence under the coarse law adds measurability and integrability of the
fiber rates and identifies their mean with the joint balanced rate. -/
private theorem fiber_rate_mean (hl : LC p) (h : BalanceAt p π D E P) :
    let M_y := fun y : PositiveMarginal p π P =>
      A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)
    Measurable M_y ∧ Integrable M_y (coarseLaw h) ∧
      (∫ y, M_y y ∂coarseLaw h) = pairA p hl π D E h.disjoint := by
  dsimp only
  let M_y := fun y : PositiveMarginal p π P =>
    A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)
  let M := pairA p hl π D E h.disjoint
  let F (k : ℕ) (y : PositiveMarginal p π P) :=
    ENNReal.ofReal (dy hl h (rateTime k).val y / (rateTime k).val)
  have hF (k : ℕ) : Measurable (F k) :=
    ((measurable_dy hl h (rateTime k).val).div_const _).ennreal_ofReal
  obtain ⟨hmono, hsup⟩ := fiber_rate_iSup hl h
  change Monotone F at hmono
  change ∀ y, (⨆ k, F k y) = ENNReal.ofReal (M_y y) at hsup
  have hme : Measurable (fun y => ENNReal.ofReal (M_y y)) := by
    simp_rw [← hsup]
    exact Measurable.iSup hF
  have hnonneg (y : PositiveMarginal p π P) : 0 ≤ M_y y :=
    (A_spec (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)).1.le
  -- Monotone convergence and balanced TV disintegration identify the mean rate.
  have hmean : (∫⁻ y, ENNReal.ofReal (M_y y) ∂coarseLaw h) = ENNReal.ofReal M := by
    simp_rw [← hsup]
    rw [lintegral_iSup hF hmono]
    apply tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hij => lintegral_mono (hmono hij))
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((A_spec (recordPDF p π (twoBlocks D E h.disjoint))
        (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1
          (balDir π D E h.disjoint)).2.1).comp rateTime_tendsto)
    apply hlim.congr
    intro k
    change ENNReal.ofReal (U_bal_pdf p π D E h.disjoint (rateTime k).val / (rateTime k).val) =
      ∫⁻ y, F k y ∂coarseLaw h
    obtain ⟨hint, hval⟩ := balanced_fibers hl h (rateTime k).val
    rw [hval, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun y => div_nonneg (dy_mem_Icc hl h _ y).1 (rateTime k).property.le)]
  have hreal (y : PositiveMarginal p π P) :
      (ENNReal.ofReal (M_y y)).toReal = M_y y := ENNReal.toReal_ofReal (hnonneg y)
  have hm : Measurable M_y := by
    have hm := hme.ennreal_toReal
    simp_rw [hreal] at hm
    exact hm
  refine ⟨hm, ?_, ?_⟩
  · exact (integrable_toReal_of_lintegral_ne_top hme.aemeasurable
      (hmean ▸ ENNReal.ofReal_ne_top)).congr (ae_of_all _ hreal)
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg)
      hm.aestronglyMeasurable, hmean]
    exact ENNReal.toReal_ofReal
      (A_spec (recordPDF p π (twoBlocks D E h.disjoint))
        (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint)).1.le

/-- The quadratic exponential comparison used in the clipping step of `lem:balance`. -/
theorem balance_exp_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  have h₁ : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 x :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 x :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hx h₁ h₂
    (fun t _ => Real.one_sub_le_exp_neg t)
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t)
    (continuous_const.intervalIntegrable _ _)
    (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero] at h
  simpa only [sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), smul_eq_mul, mul_one] using h

/-- The parent law on positive fibers has the coarse record density. This repeats
the local `hlaw` identity in `AffinityLossAux.lean:491–498`. -/
private theorem coarseLaw_density (h : BalanceAt p π D E P) :
    let G := coarsePDF p π P
    let m := (volume : Measure (CoarseRec π P)).comap
      (Subtype.val : PositiveMarginal p π P → CoarseRec π P)
    coarseLaw h = m.withDensity (fun y : PositiveMarginal p π P => G y.val) := by
  dsimp only
  let G := coarsePDF p π P
  have hs : MeasurableSet {y | 0 < G y} :=
    measurableSet_lt measurable_const G.measurable_density
  refine Measure.ext fun S hS => ?_
  let s : Set (CoarseRec π P) := {y | 0 < G y}
  change ((volume.withDensity G.density).comap (Subtype.val : s → CoarseRec π P)) S = _
  rw [comap_subtypeVal_apply hs, withDensity_apply _ (hs.subtype_image hS),
    withDensity_apply _ hS]
  exact (setLIntegral_subtype hs S G.density).symm

private theorem coarseLaw_prob (h : BalanceAt p π D E P) :
    IsProbabilityMeasure (coarseLaw h) where
  measure_univ := by
    let G := coarsePDF p π P
    have hs : MeasurableSet {y | 0 < G y} :=
      measurableSet_lt measurable_const G.measurable_density
    rw [coarseLaw_density h, withDensity_apply _ MeasurableSet.univ, restrict_univ]
    change (∫⁻ y : {y | 0 < G y}, G y.val ∂volume.comap Subtype.val) = 1
    rw [lintegral_subtype_comap hs, setLIntegral_eq_of_support_subset]
    · exact G.unit_mass
    · exact fun _ hy => pos_iff_ne_zero.mpr hy

private theorem fiber_rate_clip (hl : LC p) (h : BalanceAt p π D E P) :
    let M := pairA p hl π D E h.disjoint
    let excess := fun y : PositiveMarginal p π P =>
      max 0 (A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h) - 4 * M)
    Integrable excess (coarseLaw h) ∧ (∫ y, excess y ∂coarseLaw h) ≤ M / 8 := by
  dsimp only
  let M := pairA p hl π D E h.disjoint
  let M_y := fun y : PositiveMarginal p π P =>
    A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)
  let excess := fun y => max 0 (M_y y - 4 * M)
  have hM : 0 < M := (A_spec (recordPDF p π (twoBlocks D E h.disjoint))
    (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint)).1
  have hMy (y : PositiveMarginal p π P) : 0 ≤ M_y y :=
    (A_spec (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)).1.le
  obtain ⟨hmeas, hint, hmean⟩ := fiber_rate_mean hl h
  have he (y : PositiveMarginal p π P) : 0 ≤ excess y := le_max_left ..
  have heint : Integrable excess (coarseLaw h) :=
    hint.mono' (measurable_const.max (hmeas.sub_const _)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (he y)]
        exact max_le (hMy y) (sub_le_self _ (by positivity)))
  refine ⟨heint, ?_⟩
  -- Use a positive test time whose reciprocal is the clipping threshold.
  let u := 1 / (4 * M)
  have hu : 0 < u := by dsimp [u]; positivity
  have hthreshold : u * (4 * M) = 1 := div_mul_cancel₀ _ (by positivity)
  have hpoint (y : PositiveMarginal p π P) : dy hl h u y ≤ u * M_y y - u * excess y := by
    have hdy := (A_spec (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)).2.2 u hu.le
    rw [(fiber_U hl h y u).1] at hdy
    have hcap := (dy_mem_Icc hl h u y).2
    by_cases hy : M_y y ≤ 4 * M
    · dsimp [excess]
      rw [max_eq_left (sub_nonpos.mpr hy), mul_zero, sub_zero]
      exact hdy
    · dsimp [excess]
      rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hy)), mul_sub, sub_sub_cancel,
        hthreshold]
      exact hcap
  obtain ⟨hdi, hdy⟩ := balanced_fibers hl h u
  have hupper : U_bal_pdf p π D E h.disjoint u ≤ u * M - u * ∫ y, excess y ∂coarseLaw h := by
    rw [hdy]
    calc
      _ ≤ ∫ y, (u * M_y y - u * excess y) ∂coarseLaw h :=
        integral_mono hdi ((hint.const_mul u).sub (heint.const_mul u)) hpoint
      _ = _ := by
        rw [integral_sub (hint.const_mul u) (heint.const_mul u), integral_const_mul,
          integral_const_mul, hmean]
  have hlower : 1 - Real.exp (-(u * M)) ≤ U_bal_pdf p π D E h.disjoint u := by
    rw [← neg_mul]
    exact (overlap_bound (recordPDF p π (twoBlocks D E h.disjoint))
      (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint) u hu.le).1
  have hquad := balance_exp_lower (mul_nonneg hu.le hM.le)
  have hsmall : u * M / 2 = 1 / 8 := by linarith only [hthreshold]
  have hsq : (u * M) ^ 2 / 2 = u * (M / 8) := by
    calc
      _ = (u * M) * (u * M / 2) := by ring
      _ = _ := by rw [hsmall]; ring
  apply le_of_mul_le_mul_left _ hu
  linarith only [hupper, hlower, hquad, hsq]

private def minRatio (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (y : PositiveMarginal p π P) : ℝ :=
  min (g hl h y.val) (g hl h (shiftY h t y.val)) / g hl h y.val

private theorem minRatio_properties (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    (∀ y, minRatio hl h t y ∈ Icc 0 1) ∧ Measurable (minRatio hl h t) ∧
      Integrable (minRatio hl h t) (coarseLaw h) := by
  let := coarseLaw_prob h
  have hr (y : PositiveMarginal p π P) : minRatio hl h t y ∈ Icc 0 1 := by
    have hg : 0 < g hl h y.val := ENNReal.toReal_pos y.property.ne'
      ((record_pdf p hl π (oneBlock P)).2.2.1 y.val).ne
    exact ⟨div_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hg.le,
      (div_le_one hg).mpr (min_le_left ..)⟩
  have hg : Measurable (g hl h) := (coarsePDF p π P).measurable_density.ennreal_toReal
  have hrm : Measurable (minRatio hl h t) := ((hg.comp measurable_subtypeVal).min
    (hg.comp ((measurable_id.add_const _).comp measurable_subtypeVal))).div
      (hg.comp measurable_subtypeVal)
  exact ⟨hr, hrm, (integrable_const 1).mono' hrm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hr y).1]; exact (hr y).2)⟩

private theorem integral_min_weight (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ)
    (F : PositiveMarginal p π P → ℝ)
    (hF : Integrable (fun y => minRatio hl h t y * F y) (coarseLaw h)) :
    let m := (volume : Measure (CoarseRec π P)).comap
      (Subtype.val : positivePair h t → CoarseRec π P)
    let a := fun y : positivePair h t =>
      min (g hl h y.val) (g hl h (shiftY h t y.val)) * F ⟨y.val, y.property.1⟩
    Integrable a m ∧
      (∫ y, minRatio hl h t y * F y ∂coarseLaw h) = ∫ y, a y ∂m := by
  dsimp only
  let G := coarsePDF p π P
  let s : Set (CoarseRec π P) := {y | 0 < G y}
  let S := positivePair h t
  let m (y : CoarseRec π P) := min (g hl h y) (g hl h (shiftY h t y))
  let J (y : CoarseRec π P) := if hy : y ∈ s then m y * F ⟨y, hy⟩ else 0
  have hs : MeasurableSet s := measurableSet_lt measurable_const G.measurable_density
  have hS : MeasurableSet S := hs.inter (measurableSet_lt measurable_const
    (G.measurable_density.comp (measurable_id.add_const _)))
  have hfin (y : CoarseRec π P) : G y ≠ ∞ :=
    ((record_pdf p hl π (oneBlock P)).2.2.1 y).ne
  have hJ : S.indicator J = J := by
    funext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy]
      by_cases hys : y ∈ s
      · have hz : G (shiftY h t y) = 0 :=
          nonpos_iff_eq_zero.mp (le_of_not_gt fun hpos => hy ⟨hys, hpos⟩)
        simp [J, hys, m, g, hz, G]
      · simp [J, hys]
  have hG : Measurable (fun y : s => G y.val) :=
    G.measurable_density.comp measurable_subtypeVal
  have hGfin : ∀ᵐ y : s ∂(volume.comap Subtype.val), G y.val < ∞ :=
    ae_of_all _ fun y => (hfin y.val).lt_top
  have hpoint (y : s) : (G y.val).toReal * (m y.val / g hl h y.val * F y) = J y.val := by
    have hy : g hl h y.val ≠ 0 := (ENNReal.toReal_pos y.property.ne' (hfin y.val)).ne'
    change g hl h y.val * (m y.val / g hl h y.val * F y) = J y.val
    rw [← mul_assoc, mul_div_cancel₀ _ hy]
    simp [J, y.property]
  have hsJ : s.indicator J = J := by
    funext y
    by_cases hy : y ∈ s <;> simp [J, hy]
  have hJS (y : S) : J y.val = m y.val * F ⟨y.val, y.property.1⟩ :=
    dite_eq_left y.property.1
  have hWithDensity : Integrable (fun y : s => minRatio hl h t y * F y)
      ((volume.comap Subtype.val).withDensity (fun y => G y.val)) := by
    have hμ : coarseLaw h = (volume.comap (Subtype.val : s → CoarseRec π P)).withDensity
        (fun y => G y.val) := coarseLaw_density h
    exact hμ ▸ hF
  have hJs : IntegrableOn J s := (integrableOn_iff_comap_subtypeVal hs).mpr
    (((integrable_withDensity_iff_integrable_smul' hG hGfin).mp hWithDensity).congr
      (ae_of_all _ hpoint))
  have hJint : Integrable J := by
    rw [← hsJ]
    exact (integrable_indicator_iff hs).2 hJs
  refine ⟨((integrableOn_iff_comap_subtypeVal hS).mp hJint.integrableOn).congr
    (ae_of_all _ hJS), ?_⟩
  calc
    _ = ∫ y : s, (G y.val).toReal * (m y.val / g hl h y.val * F y)
        ∂(volume.comap Subtype.val) := by
      rw [coarseLaw_density h]
      exact integral_withDensity_eq_integral_toReal_smul hG hGfin _
    _ = ∫ y : s, J y.val ∂(volume.comap Subtype.val) := by
      exact integral_congr_ae (ae_of_all _ hpoint)
    _ = ∫ y in s, J y := integral_subtype_comap hs J
    _ = ∫ y in S, J y := by
      rw [← integral_indicator hs, ← integral_indicator hS, hJ, hsJ]
    _ = _ := by
      rw [← integral_subtype_comap hS]
      exact integral_congr_ae (ae_of_all _ hJS)

private theorem parent_overlap (hl : LC p) (h : BalanceAt p π D E P) (t : ℝ) :
    Integrable (minRatio hl h t) (coarseLaw h) ∧
      (∫ y, minRatio hl h t y ∂coarseLaw h) =
      1 - U (coarsePDF p π P) (blockDir π P) t := by
  have hri := (minRatio_properties hl h t).2.2
  refine ⟨hri, ?_⟩
  let G := coarsePDF p π P
  let S := positivePair h t
  let m (y : CoarseRec π P) := min (G y) (G (shiftY h t y))
  have hG := G.measurable_density
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const hG).inter
      (measurableSet_lt measurable_const (hG.comp (measurable_id.add_const _)))
  have hm : Measurable m := hG.min (hG.comp (measurable_id.add_const _))
  have hsupp : Function.support m ⊆ S := by
    intro y hy
    change 0 < G y ∧ 0 < G (shiftY h t y)
    exact ⟨pos_iff_ne_zero.mpr (fun hz => hy (by simp [m, hz])),
      pos_iff_ne_zero.mpr (fun hz => hy (by simp [m, hz]))⟩
  have hfin (y : CoarseRec π P) : G y ≠ ∞ :=
    ((record_pdf p hl π (oneBlock P)).2.2.1 y).ne
  have hweight := (integral_min_weight hl h t (fun _ => 1)
    (by simpa only [mul_one] using hri)).2
  simp only [mul_one] at hweight
  rw [hweight]
  have hreal (y : S) : min (g hl h y.val) (g hl h (shiftY h t y.val)) = (m y.val).toReal :=
    (ENNReal.toReal_min (hfin y.val) (hfin _)).symm
  simp_rw [hreal]
  have hmS : Measurable (fun y : S => m y.val) := hm.comp measurable_subtypeVal
  rw [integral_toReal hmS.aemeasurable
      (ae_of_all _ fun y => (min_le_left (G y.val) _).trans_lt (hfin y.val).lt_top),
    lintegral_subtype_comap hS m, setLIntegral_eq_of_support_subset hsupp]
  -- Translate the overlap integral to the shift convention of U.
  let v := t • (blockDir π P).vec
  have hv (y : CoarseRec π P) : shiftY h t y = y + v := by
    simp only [shiftY, v, blockDir, directionFor_vec]
  have hshift : (∫⁻ y, m y) = ∫⁻ y, min (G y) (translate G v y) := by
    rw [← lintegral_add_right_eq_self (fun y => min (G y) (translate G v y)) v]
    apply lintegral_congr
    intro y
    simp only [m, translate, hv, add_sub_cancel_right, min_comm]
  rw [hshift]
  change _ = 1 - TV G (translate G v)
  rw [tv_eq_one_sub_overlap, sub_sub_cancel]

/-- The clipping step of `lem:balance` restores the weight omitted by
`eq:min-weight`, with an error controlled by the balanced and parent rates. -/
theorem balanced_tv_le_min_add (hl : LC p) (h : BalanceAt p π D E P) {t : ℝ} (ht : 0 ≤ t) :
    let m := (volume : Measure (CoarseRec π P)).comap
      (Subtype.val : positivePair h t → CoarseRec π P)
    let a := fun y : positivePair h t =>
      min (g hl h y.val) (g hl h (shiftY h t y.val)) * dyOnPair hl h t y
    Integrable a m ∧ U_bal_pdf p π D E h.disjoint t ≤
      (∫ y, a y ∂m) + t * pairA p hl π D E h.disjoint *
        (1 / 8 + 4 * t * blockA p hl π P) := by
  dsimp only
  let := coarseLaw_prob h
  let M := pairA p hl π D E h.disjoint
  let A_P := blockA p hl π P
  let r := minRatio hl h t
  let excess := fun y : PositiveMarginal p π P =>
    max 0 (A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h) - 4 * M)
  have hM : 0 < M := (A_spec (recordPDF p π (twoBlocks D E h.disjoint))
    (record_pdf p hl π (twoBlocks D E h.disjoint)).2.1 (balDir π D E h.disjoint)).1
  obtain ⟨hr, hrm, hri⟩ := minRatio_properties hl h t
  have hmiss : ∫ y, (1 - r y) ∂coarseLaw h = U (coarsePDF p π P) (blockDir π P) t := by
    rw [integral_sub (integrable_const 1) hri, (parent_overlap hl h t).2, integral_const]
    simp
  -- Restore the missing overlap weight, using the clipped excess only once.
  obtain ⟨he, heval⟩ := fiber_rate_clip hl h
  change Integrable excess (coarseLaw h) at he
  change (∫ y, excess y ∂coarseLaw h) ≤ M / 8 at heval
  obtain ⟨hdi, hdy⟩ := balanced_fibers hl h t
  have hpart : Integrable (fun y => r y * dy hl h t y) (coarseLaw h) :=
    hdi.mono' (hrm.mul (measurable_dy hl h t)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        have hd := (dy_mem_Icc hl h t y).1
        rw [Real.norm_of_nonneg (mul_nonneg (hr y).1 hd)]
        exact mul_le_of_le_one_left hd (hr y).2)
  have hmissing (y : PositiveMarginal p π P) :
      dy hl h t y - r y * dy hl h t y ≤
        (4 * t * M) * (1 - r y) + t * excess y := by
    let M_y := A (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)
    have hcap := (A_spec (q hl h y) (balance_fiber_lc hl h y) (fiberDirection h)).2.2 t ht
    rw [(fiber_U hl h y t).1] at hcap
    have hclip : M_y ≤ 4 * M + excess y := by
      have hy : M_y - 4 * M ≤ excess y := le_max_right ..
      linarith only [hy]
    have hm₀ := sub_nonneg.mpr (hr y).2
    have hm₁ := sub_le_self (1 : ℝ) (hr y).1
    have het : 0 ≤ t * excess y := mul_nonneg ht (le_max_left ..)
    calc
      _ = (1 - r y) * dy hl h t y := by ring
      _ ≤ (1 - r y) * (t * (4 * M + excess y)) :=
        mul_le_mul_of_nonneg_left (hcap.trans (mul_le_mul_of_nonneg_left hclip ht)) hm₀
      _ = (4 * t * M) * (1 - r y) + (1 - r y) * (t * excess y) := by ring
      _ ≤ _ := add_le_add_right (mul_le_of_le_one_left het hm₁) _
  have hmval := integral_mono (hdi.sub hpart)
    ((((integrable_const 1).sub hri).const_mul (4 * t * M)).add (he.const_mul t)) hmissing
  change (∫ y, (dy hl h t y - r y * dy hl h t y) ∂coarseLaw h) ≤
    ∫ y, ((4 * t * M) * (1 - r y) + t * excess y) ∂coarseLaw h at hmval
  have hsplit : (∫ y, ((4 * t * M) * (1 - r y) + t * excess y) ∂coarseLaw h) =
      (∫ y, (4 * t * M) * (1 - r y) ∂coarseLaw h) +
      ∫ y, t * excess y ∂coarseLaw h :=
    integral_add (((integrable_const 1).sub hri).const_mul (4 * t * M)) (he.const_mul t)
  rw [integral_sub hdi hpart, hsplit, integral_const_mul, integral_const_mul, hmiss, ← hdy] at hmval
  have hparent := (A_spec (coarsePDF p π P) (record_pdf p hl π (oneBlock P)).2.1
    (blockDir π P)).2.2 t ht
  change U (coarsePDF p π P) (blockDir π P) t ≤ t * A_P at hparent
  have hrem := hmval.trans (add_le_add
    (mul_le_mul_of_nonneg_left hparent (by positivity))
    (mul_le_mul_of_nonneg_left heval ht))
  obtain ⟨ha, hweight⟩ := integral_min_weight hl h t (dy hl h t) hpart
  rw [hweight] at hrem
  refine ⟨ha, ?_⟩
  change U_bal_pdf p π D E h.disjoint t ≤
    (∫ y : positivePair h t, min (g hl h y.val) (g hl h (shiftY h t y.val)) *
      dy hl h t ⟨y.val, y.property.1⟩ ∂volume.comap Subtype.val) +
      t * M * (1 / 8 + 4 * t * A_P)
  linarith only [hrem]

end

end VarianceBound.Fluctuation
