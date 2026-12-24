module

public import VarianceBound.Common.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.CDF
import VarianceBound.Analysis.LogConcavity

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped Topology

namespace VarianceBound.Fluctuation

variable {f : ℝ → ℝ} {x a : ℝ}

private theorem Q_eq_tail_integral [hf : Fact (LogConcaveDensity f)] (x : ℝ) :
    IntegrableOn f (Ioi x) ∧ Q f x = ∫ y in Ioi x, f y := by
  have hint : IntegrableOn f (Ioi x) := hf.out.2.2.1.integrableOn
  refine ⟨hint, ?_⟩
  change ((volume.withDensity (ENNReal.ofReal ∘ f)) (Ioi x)).toReal = _
  rw [withDensity_apply _ measurableSet_Ioi, Function.comp_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf.out.2.1),
    ENNReal.toReal_ofReal (integral_nonneg (hf.out.2.1))]

private theorem continuous_atomless_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (cdf μ : ℝ → ℝ) := by
  -- Atoms are exactly the jumps of the cumulative distribution function.
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hjump := (cdf μ).measure_singleton t
  rw [measure_cdf, measure_singleton] at hjump
  have hleft : Function.leftLim (cdf μ) t = cdf μ t :=
    le_antisymm ((cdf μ).mono.leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hjump.symm))
  exact ((cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim).mpr
    (hleft.trans ((cdf μ).rightLim_eq t).symm)

/-- In `survival-uniform` (`eq:Apriori`), the survival probability of one weight
has the uniform law on the open unit interval. -/
theorem survival_uniform (hf : LogConcaveDensity f) :
    letI : Fact (LogConcaveDensity f) := ⟨hf⟩
    (μf f).map (Q f) = volume.restrict (Ioo (0 : ℝ) 1) := by
  let _ : Fact (LogConcaveDensity f) := ⟨hf⟩
  let _ : NullSingletonClass (μf f) :=
    inferInstanceAs (NullSingletonClass (volume.withDensity (ENNReal.ofReal ∘ f)))
  -- The survival function is the complement of the atomless CDF.
  have hQ (y : ℝ) : Q f y = 1 - cdf (μf f) y := by
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
    rfl
  have hQ_fun : Q f = fun y => 1 - cdf (μf f) y := funext hQ
  have hcontinuous : Continuous (Q f) := by
    rw [hQ_fun]
    exact continuous_const.sub (continuous_atomless_cdf (μf f))
  have hanti : Antitone (Q f) := fun y z hyz => by
    rw [hQ y, hQ z]
    exact sub_le_sub_left (monotone_cdf (μf f) hyz) 1
  have hnonneg (y : ℝ) : 0 ≤ Q f y := measureReal_nonneg
  have hle_one (y : ℝ) : Q f y ≤ 1 := by
    rw [hQ]
    exact sub_le_self _ (cdf_nonneg (μf f) y)
  -- Continuity and the two endpoint limits give every intermediate value.
  have hrange (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) : t ∈ range (Q f) := by
    have htop : Tendsto (Q f) atTop (𝓝 0) := by
      rw [hQ_fun]
      simpa only [sub_self] using (tendsto_cdf_atTop (μf f)).const_sub 1
    have hbot : Tendsto (Q f) atBot (𝓝 1) := by
      rw [hQ_fun]
      simpa only [sub_zero] using (tendsto_cdf_atBot (μf f)).const_sub 1
    obtain ⟨u, hu⟩ := (htop.eventually (Iio_mem_nhds ht₀)).exists
    obtain ⟨v, hv⟩ := (hbot.eventually (Ioi_mem_nhds ht₁)).exists
    exact mem_range_of_exists_le_of_exists_ge hcontinuous
      ⟨u, (mem_Iio.mp hu).le⟩ ⟨v, (mem_Ioi.mp hv).le⟩
  let _ : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by rw [restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  -- Compute each sublevel mass and compare it to the restricted Lebesgue CDF.
  apply Measure.eq_of_cdf
  apply DFunLike.ext
  intro t
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hcontinuous.measurable measurableSet_Iic]
  by_cases ht₁ : 1 ≤ t
  · have hpre : Q f ⁻¹' Iic t = univ := eq_univ_of_forall fun y => (hle_one y).trans ht₁
    have hsub : Ioo (0 : ℝ) 1 ⊆ Iic t := fun _ hy => hy.2.le.trans ht₁
    rw [hpre, probReal_univ, measureReal_restrict_apply measurableSet_Iic,
      inter_eq_self_of_subset_right hsub, measureReal_def, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  · have ht₁' : t < 1 := lt_of_not_ge ht₁
    have hinter : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
      ext y
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt ht₁'⟩⟩
    rw [measureReal_restrict_apply measurableSet_Iic, hinter]
    have hvolume : volume.real (Ioc (0 : ℝ) t) = max t 0 := by
      rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal']
    rw [hvolume]
    by_cases ht₀ : 0 ≤ t
    · rw [max_eq_left ht₀]
      apply le_antisymm
      · -- A level just above t bounds the sublevel mass even on a CDF plateau.
        by_contra! hlt
        obtain ⟨s, hts, hs⟩ := exists_between (lt_min ht₁' hlt)
        obtain ⟨y, hy⟩ := hrange s (ht₀.trans_lt hts) (hs.trans_le (min_le_left _ _))
        have hsub : Q f ⁻¹' Iic t ⊆ Ioi y := by
          intro z hz
          change y < z
          by_contra! hzy
          exact (not_le_of_gt hts) (hy ▸ (hanti hzy).trans (mem_Iic.mp hz))
        have hmass := measureReal_mono (μ := μf f) hsub
        change (μf f).real (Q f ⁻¹' Iic t) ≤ Q f y at hmass
        exact (not_le_of_gt (hs.trans_le (min_le_right _ _))) (hy ▸ hmass)
      · rcases ht₀.eq_or_lt with rfl | ht₀'
        · exact measureReal_nonneg
        · obtain ⟨y, hy⟩ := hrange t ht₀' ht₁'
          have hsub : Ioi y ⊆ Q f ⁻¹' Iic t :=
            fun z hz => hy ▸ hanti (mem_Ioi.mp hz).le
          have hmass := measureReal_mono (μ := μf f) hsub
          change Q f y ≤ (μf f).real (Q f ⁻¹' Iic t) at hmass
          exact hy ▸ hmass
    · have hpre : Q f ⁻¹' Iic t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun y hy => ht₀ ((hnonneg y).trans (mem_Iic.mp hy))
      rw [hpre, measureReal_empty, max_eq_right (le_of_not_ge ht₀)]

/-- In `eq:Q-logf`, the log-density slope on the open support bounds the
product of its negative and the survival probability by the density. -/
theorem survival_log_deriv (hf : OpenDensity f) (hx : 0 < f x)
    (hd : HasDerivAt (Real.log ∘ f) a x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩;
    -(Q f x) * a ≤ f x := by
  let _ : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  by_cases ha : 0 ≤ a
  · -- A nonnegative slope makes the left side nonpositive.
    exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr measureReal_nonneg) ha).trans hx.le
  · have ha' := lt_of_not_ge ha
    have hlc : LogConcave₀ (ENNReal.ofReal ∘ f) := by
      intro y z b c hb hc hbc
      have hc' : c = 1 - b := by linarith
      subst c
      simp only [Function.comp_apply, smul_eq_mul,
        ENNReal.ofReal_rpow_of_nonneg (hf.1.2.1 _) hb.le,
        ENNReal.ofReal_rpow_of_nonneg (hf.1.2.1 _) hc.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.1.2.1 _) _)]
      exact ENNReal.ofReal_le_ofReal (hf.1.2.2.2.2 y z b hb (by linarith))
    have hlog := ((lc_log hf.1.2.1).mp hlc).2
    -- The supporting tangent bounds the density to the right, including its zero region.
    have htangent (y : ℝ) (hy : y ∈ Ioi x) : f y ≤ f x * Real.exp (a * (y - x)) := by
      by_cases hypos : 0 < f y
      · have hslope := hlog.slope_le_of_hasDerivAt hx hypos (mem_Ioi.mp hy) hd
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr (mem_Ioi.mp hy))] at hslope
        have hlog_le : Real.log (f y) ≤ Real.log (f x) + a * (y - x) := by
          change Real.log (f y) - Real.log (f x) ≤ a * (y - x) at hslope
          linarith
        simpa only [Real.exp_log hypos, Real.exp_add, Real.exp_log hx] using
          Real.exp_monotone hlog_le
      · exact (le_of_not_gt hypos).trans (mul_pos hx (Real.exp_pos _)).le
    -- Factor out the constant shift and integrate the exponential majorant.
    have hfactor (y : ℝ) :
        f x * Real.exp (a * (y - x)) =
          (f x * Real.exp (-(a * x))) * Real.exp (a * y) := by
      rw [show a * (y - x) = -(a * x) + a * y by ring, Real.exp_add, mul_assoc]
    obtain ⟨hf_int, hQ⟩ := Q_eq_tail_integral (f := f) x
    have hbound : Q f x ≤ f x / (-a) := by
      rw [hQ]
      calc
        (∫ y in Ioi x, f y) ≤
            ∫ y in Ioi x, (f x * Real.exp (-(a * x))) * Real.exp (a * y) :=
          setIntegral_mono_on hf_int ((integrableOn_exp_mul_Ioi ha' x).const_mul _)
            measurableSet_Ioi fun y hy => hfactor y ▸ htangent y hy
        _ = f x / (-a) := by
          rw [integral_const_mul, integral_exp_mul_Ioi ha', Real.exp_neg]
          field_simp [ne_of_lt ha', (Real.exp_pos (a * x)).ne']
    have hmul := (le_div_iff₀ (neg_pos.mpr ha')).mp hbound
    rw [neg_mul, ← mul_neg]
    exact hmul

/-- The open-support convention gives positive survival mass on
the positivity interval used in `eq:small`. -/
theorem Q_pos_on_support (hf : OpenDensity f) (hx : 0 < f x) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    0 < Q f x := by
  let _ : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  -- A short interval strictly to the right of x still lies in the positivity set.
  obtain ⟨l, r, ⟨hl, hr⟩, hinterval⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hf.2.mem_nhds hx)
  have hsub : Ioo x r ⊆ Function.support f := fun y hy =>
    ne_of_gt (hinterval ⟨hl.trans hy.1, hy.2⟩)
  -- The restricted integral is positive because that interval has positive mass.
  obtain ⟨hint, hQ⟩ := Q_eq_tail_integral (f := f) x
  rw [hQ, integral_pos_iff_support_of_nonneg hf.1.2.1 hint]
  have hmass : (volume.restrict (Ioi x)) (Ioo x r) = ENNReal.ofReal (r - x) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
      Real.volume_Ioo]
  exact (hmass.symm ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)).trans_le (measure_mono hsub)

end VarianceBound.Fluctuation
