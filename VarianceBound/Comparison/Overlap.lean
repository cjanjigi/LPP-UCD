module

public import VarianceBound.Comparison.TranslationRate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Analysis.Prekopa
import VarianceBound.Comparison.Distances

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped ENNReal Topology

namespace VarianceBound

local notation "LC" => LogConcave₀

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]

/-- For eq:peak, Prékopa gives log-concavity of the overlap. The overlap
identity also supplies its nonnegativity and its unit value at time zero. -/
private theorem overlap_lc (p : PDF X) (hl : LC p) (v : Direction X) :
    (∀ t, 0 ≤ 1 - U p v t) ∧ 1 - U p v 0 = 1 ∧
      LC (fun t => ENNReal.ofReal (1 - U p v t)) := by
  let I := Fin (1 + v.dim)
  have hd : Module.finrank ℝ (ℝ × V (Fin v.dim)) = Module.finrank ℝ (V I) := by
    simp [I, Module.finrank_prod]
  let e : X ≃L[ℝ] V I := v.chart.trans (ContinuousLinearEquiv.ofFinrankEq hd)
  let _ : IsAddHaarMeasure (volume : Measure (V I)) := isAddHaarMeasure_volume_pi I
  let μ : Measure (V I) := volume.map e
  let _ : IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  let c := addHaarScalarFactor μ (volume : Measure (V I))
  have hmap : volume.map e = (c : ℝ≥0∞) • (volume : Measure (V I)) :=
    isAddLeftInvariant_eq_smul μ volume
  -- Both arguments are affine in time and the spatial coordinates.
  let L : ℝ × V I →ₗ[ℝ] X := e.symm.toLinearMap.comp (LinearMap.snd ℝ ℝ (V I))
  let T : ℝ × V I →ₗ[ℝ] X := L - (LinearMap.fst ℝ ℝ (V I)).smulRight v.vec
  let f (w : ℝ × V I) := min (p (e.symm w.2)) (p (e.symm w.2 - w.1 • v.vec))
  have hm : Measurable f := (p.measurable_density.comp
    (e.symm.continuous.measurable.comp measurable_snd)).min
    (p.measurable_density.comp ((e.symm.continuous.comp continuous_snd).sub
      (continuous_fst.smul continuous_const)).measurable)
  have hf : LC f := lc_min (lc_pull hl L.toAffineMap) (lc_pull hl T.toAffineMap)
  -- Push Lebesgue measure to the coordinate field and apply Prékopa.
  let M (t : ℝ) := ∫⁻ x, min (p x) (p (x - t • v.vec))
  have hchange (t : ℝ) : M t = (c : ℝ≥0∞) * (∫⁻ y, f (t, y)) := by
    have hsection : Measurable (fun y => f (t, y)) := hm.comp measurable_prodMk_left
    calc
      M t = ∫⁻ y, f (t, y) ∂(volume.map e) := by
        rw [lintegral_map hsection e.continuous.measurable]
        simp only [M, f, e.symm_apply_apply]
      _ = _ := by rw [hmap, lintegral_smul_measure]; rfl
  have hM : LC M := by
    rw [funext hchange]
    exact lc_scale (prekopa hm hf).2 _ ENNReal.coe_lt_top
  -- Each section is bounded by the original unit mass.
  have hfin (t : ℝ) : M t ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact (lintegral_mono fun x => min_le_left (p x) _).trans p.unit_mass.le
  have hU (t : ℝ) : 1 - U p v t = (M t).toReal := by
    rw [U, tv_eq_one_sub_overlap, sub_sub_cancel]
    rfl
  have hzero : M 0 = 1 := by
    simpa only [M, zero_smul, sub_zero, min_self] using p.unit_mass
  refine ⟨fun t => hU t ▸ ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [hU, hzero, ENNReal.toReal_one]
  · simpa only [hU, ENNReal.ofReal_toReal (hfin _)] using hM

/-- The two translation bounds in eq:peak, using the same right rate as eq:A. -/
theorem overlap_bound (p : PDF X) (hl : LC p) (v : Direction X) (t : ℝ) (ht : 0 ≤ t) :
    1 - Real.exp (-t * A p hl v) ≤ U p v t ∧ U p v t ≤ t * A p hl v := by
  obtain ⟨_, hrate, hupper⟩ := A_spec p hl v
  obtain ⟨hn, hzero, hlc⟩ := overlap_lc p hl v
  refine ⟨?_, hupper t ht⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp only [neg_zero, zero_mul, Real.exp_zero, sub_self]
    linarith only [hzero]
  by_cases htpos : 0 < 1 - U p v t
  · -- Differentiate the overlap from the right, then take its logarithm.
    let g (s : ℝ) := 1 - U p v s
    have hg0 : g 0 = 1 := hzero
    have hderiv : HasDerivWithinAt g (-A p hl v) (Ioi 0) 0 := by
      apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).2
      have hlim := ((tendsto_rightQuot_iff (U p v) _).mp hrate).neg
      apply hlim.congr
      intro s
      simp only [slope_def_field, sub_zero, g, hg0]
      rw [sub_right_comm, sub_self, zero_sub, neg_div]
    have hlogDeriv : HasDerivWithinAt (Real.log ∘ g) (-A p hl v) (Ioi 0) 0 := by
      simpa only [Function.comp_def, hg0, div_one] using hderiv.log (hg0.symm ▸ one_ne_zero)
    have hconc : ConcaveOn ℝ {s | 0 < g s} (Real.log ∘ g) := ((lc_log hn).1 hlc).2
    -- The secant slope on the positive support is bounded by the right tangent.
    have hslope := hconc.slope_le_of_hasDerivWithinAt_Ioi
      (show 0 < g 0 by rw [hg0]; exact zero_lt_one) htpos ht hlogDeriv
    simp only [slope_def_field, Function.comp_apply, hg0, Real.log_one, sub_zero] at hslope
    have hlog : Real.log (g t) ≤ -t * A p hl v := by
      rw [neg_mul, mul_comm t, ← neg_mul]
      exact (div_le_iff₀ ht).mp hslope
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log htpos] at hexp
    linarith only [show g t = 1 - U p v t from rfl, hexp]
  · -- Zero overlap gives the exponential bound directly.
    linarith only [le_of_not_gt htpos, Real.exp_pos (-t * A p hl v)]

/-- The upper comparison in eq:equiv at unit rate. Split at one and
integrate the two powers, including the integrability at both endpoints. -/
private theorem upper_weight_integral :
    IntegrableOn (fun s : ℝ => min 1 s * s ^ (-3 / 2 : ℝ)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), min 1 s * s ^ (-3 / 2 : ℝ)) = 4 := by
  let f (s : ℝ) := min 1 s * s ^ (-3 / 2 : ℝ)
  have hnear : EqOn f (fun s => s ^ (-1 / 2 : ℝ)) (Ioc 0 1) := by
    intro s hs
    change min 1 s * s ^ (-3 / 2 : ℝ) = s ^ (-1 / 2 : ℝ)
    rw [min_eq_right hs.2, mul_comm, ← Real.rpow_add_one hs.1.ne']
    norm_num
  have hfar : EqOn f (fun s => s ^ (-3 / 2 : ℝ)) (Ioi 1) := by
    intro s hs
    change min 1 s * s ^ (-3 / 2 : ℝ) = s ^ (-3 / 2 : ℝ)
    rw [min_eq_left (le_of_lt hs), one_mul]
  have hnearInt : IntegrableOn f (Ioc 0 1) :=
    (integrableOn_congr_fun hnear measurableSet_Ioc).2 <|
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hfarInt : IntegrableOn f (Ioi 1) :=
    (integrableOn_congr_fun hfar measurableSet_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  have hpartition : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  refine ⟨hpartition ▸ hnearInt.union hfarInt, ?_⟩
  change (∫ s in Ioi (0 : ℝ), f s) = 4
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ hs ht => (not_lt_of_ge hs.2) ht
  rw [← hpartition, setIntegral_union hdisj measurableSet_Ioi hnearInt hfarInt,
    setIntegral_congr_fun measurableSet_Ioc hnear, setIntegral_congr_fun measurableSet_Ioi hfar,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num)), integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num [Real.zero_rpow]

/-- The lower comparison in eq:equiv at unit rate. The exponential estimate
bounds it by the upper profile, and it is strictly positive on the half-line. -/
private theorem lower_weight_integral :
    IntegrableOn (fun s : ℝ => ((1 - Real.exp (-s)) ^ 2 / 2) * s ^ (-3 / 2 : ℝ)) (Ioi 0) ∧
      0 < ∫ s in Ioi (0 : ℝ), ((1 - Real.exp (-s)) ^ 2 / 2) * s ^ (-3 / 2 : ℝ) := by
  let f (s : ℝ) := ((1 - Real.exp (-s)) ^ 2 / 2) * s ^ (-3 / 2 : ℝ)
  have hpos (s : ℝ) (hs : 0 < s) : 0 < f s := by
    have hexp : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
    exact mul_pos (div_pos (pow_pos (sub_pos.mpr hexp) _) two_pos) (Real.rpow_pos_of_pos hs _)
  have hmeas : ContinuousOn f (Ioi 0) := by
    refine (continuous_const.sub (continuous_id.neg.rexp)).pow 2 |>.continuousOn.div_const 2
      |>.mul ?_
    exact continuousOn_id.rpow_const (fun s hs => Or.inl (ne_of_gt hs))
  -- The normalized exponential loss lies between zero and min(1,s).
  have hint : IntegrableOn f (Ioi 0) := by
    refine upper_weight_integral.1.mono' (hmeas.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    have hloss : 0 ≤ 1 - Real.exp (-s) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le))
    have hone : 1 - Real.exp (-s) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    have hlin : 1 - Real.exp (-s) ≤ s := by linarith only [Real.add_one_le_exp (-s)]
    have hsq : (1 - Real.exp (-s)) ^ 2 / 2 ≤ 1 - Real.exp (-s) := by
      nlinarith only [hloss, mul_nonneg hloss (sub_nonneg.mpr hone)]
    rw [Real.norm_of_nonneg (hpos s hs).le]
    exact mul_le_mul_of_nonneg_right (hsq.trans (le_min hone hlin)) (Real.rpow_nonneg hs.le _)
  refine ⟨hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae ?_ hint]
  · have hsubset : Ioi (0 : ℝ) ⊆ Function.support f := fun s hs => (hpos s hs).ne'
    have hmass : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    exact hmass.trans_le (measure_mono hsubset)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact (hpos s hs).le

/-- The substitution s = At in eq:equiv. Positive dilation preserves
integrability of the weighted profile and produces the factor √A. -/
private theorem weighted_scale {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hf : IntegrableOn (fun s => f s * s ^ (-3 / 2 : ℝ)) (Ioi 0)) :
    IntegrableOn (fun t => f (a * t) * t ^ (-3 / 2 : ℝ)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), f (a * t) * t ^ (-3 / 2 : ℝ)) =
        Real.sqrt a * ∫ s in Ioi (0 : ℝ), f s * s ^ (-3 / 2 : ℝ) := by
  let g (s : ℝ) := f s * s ^ (-3 / 2 : ℝ)
  have hidentity : EqOn (fun t => f (a * t) * t ^ (-3 / 2 : ℝ))
      (fun t => a ^ (3 / 2 : ℝ) * g (a * t)) (Ioi 0) := by
    intro t ht
    change f (a * t) * t ^ (-3 / 2 : ℝ) =
      a ^ (3 / 2 : ℝ) * (f (a * t) * (a * t) ^ (-3 / 2 : ℝ))
    rw [Real.mul_rpow ha.le ht.le]
    have hcancel : a ^ (3 / 2 : ℝ) * a ^ (-3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add ha]
      norm_num
    calc
      _ = 1 * (f (a * t) * t ^ (-3 / 2 : ℝ)) := (one_mul _).symm
      _ = _ := by rw [← hcancel]; ring
  have hint : IntegrableOn (fun t => g (a * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 ha).2 (by simpa only [mul_zero] using hf)
  refine ⟨(integrableOn_congr_fun hidentity measurableSet_Ioi).2 (hint.const_mul _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hidentity, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 ha, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add ha, Real.sqrt_eq_rpow]
  norm_num

/-- The integral of the lower comparison profile at unit rate in eq:equiv.
The profile is integrable on the positive half-line. -/
noncomputable def hellingerLowerConst : ℝ :=
  ∫ s in Ioi (0 : ℝ), ((1 - Real.exp (-s)) ^ 2 / 2) * s ^ (-3 / 2 : ℝ)

/-- The lower constant in eq:equiv is positive by `lower_weight_integral`. -/
theorem hellingerLowerConst_pos : 0 < hellingerLowerConst := lower_weight_integral.2

/-- The two-sided comparison in eq:equiv with constants independent of the ambient space. -/
theorem hellinger_rate_explicit (p : PDF X) (hl : LC p) (v : Direction X) :
    ENNReal.ofReal (hellingerLowerConst * Real.sqrt (A p hl v)) ≤ B p v ∧
      B p v ≤ ENNReal.ofReal (4 * Real.sqrt (A p hl v)) := by
  let a := A p hl v
  have ha : 0 < a := (A_spec p hl v).1
  let lower (t : ℝ) := ((1 - Real.exp (-(a * t))) ^ 2 / 2) * t ^ (-3 / 2 : ℝ)
  let upper (t : ℝ) := min 1 (a * t) * t ^ (-3 / 2 : ℝ)
  let h (t : ℝ) := H2 p (translate p (t • v.vec))
  -- Combine the overlap estimate with the two TV–Hellinger inequalities.
  have hbounds (t : ℝ) (ht : 0 < t) :
      (1 - Real.exp (-(a * t))) ^ 2 / 2 ≤ h t ∧ h t ≤ min 1 (a * t) := by
    obtain ⟨hlower, hupper⟩ := overlap_bound p hl v t ht.le
    obtain ⟨hTV, hH⟩ := tv_hell p (translate p (t • v.vec))
    change h t ≤ U p v t at hTV
    change U p v t ≤ Real.sqrt (2 * h t) at hH
    have hlower' : 1 - Real.exp (-(a * t)) ≤ U p v t := by
      simpa only [neg_mul, mul_comm t a, a] using hlower
    have hpos : 0 < 1 - Real.exp (-(a * t)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ha ht)))
    have hsq : (1 - Real.exp (-(a * t))) ^ 2 ≤ 2 * h t :=
      (Real.le_sqrt' hpos).mp (hlower'.trans hH)
    have hunit : h t ≤ 1 := sub_le_self _ ENNReal.toReal_nonneg
    exact ⟨(div_le_iff₀ two_pos).2 (by simpa only [mul_comm (2 : ℝ)] using hsq),
      le_min hunit (hTV.trans (by
      simpa only [mul_comm t a, a] using hupper))⟩
  -- Rescale both integrable comparison profiles by the same positive rate.
  obtain ⟨hlInt, hlEq⟩ := weighted_scale ha (fun s => (1 - Real.exp (-s)) ^ 2 / 2)
    lower_weight_integral.1
  obtain ⟨huInt, huEq⟩ := weighted_scale ha (fun s => min 1 s) upper_weight_integral.1
  have hlIntegral : (∫ t in Ioi (0 : ℝ), lower t) = hellingerLowerConst * Real.sqrt a :=
    hlEq.trans (mul_comm _ _)
  have huIntegral : (∫ t in Ioi (0 : ℝ), upper t) = 4 * Real.sqrt a := by
    change (∫ t in Ioi (0 : ℝ), min 1 (a * t) * t ^ (-3 / 2 : ℝ)) = _
    rw [huEq, upper_weight_integral.2, mul_comm]
  -- Integrate the inequalities on positive time in the extended order of eq:H.
  have hB : B p v = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (h t * t ^ (-3 / 2 : ℝ)) := by
    rw [B]
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun t : ℝ => ENNReal.ofReal (h t * t ^ (-3 / 2 : ℝ)))
  have hlNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] lower := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (div_nonneg (sq_nonneg _) two_pos.le) (Real.rpow_nonneg ht.le _)
  have huNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] upper := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact mul_nonneg (le_min zero_le_one (mul_nonneg ha.le ht.le)) (Real.rpow_nonneg ht.le _)
  change ENNReal.ofReal (hellingerLowerConst * Real.sqrt a) ≤ B p v ∧
    B p v ≤ ENNReal.ofReal (4 * Real.sqrt a)
  rw [← hlIntegral, ← huIntegral, ofReal_integral_eq_lintegral_ofReal hlInt hlNonneg,
    ofReal_integral_eq_lintegral_ofReal huInt huNonneg, hB]
  constructor
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hbounds t ht).1 (Real.rpow_nonneg ht.le _))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hbounds t ht).2 (Real.rpow_nonneg ht.le _))

/-- The absolute two-sided comparison in eq:equiv. In particular the upper
bound makes the extended integral in eq:H finite. -/
theorem hellinger_rate :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (p : PDF X) (hl : LC p) (v : Direction X),
      ENNReal.ofReal (a * Real.sqrt (A p hl v)) ≤ B p v ∧
        B p v ≤ ENNReal.ofReal (C * Real.sqrt (A p hl v)) := by
  exact ⟨hellingerLowerConst, 4, hellingerLowerConst_pos, by norm_num, hellinger_rate_explicit⟩

end VarianceBound
