module

public import VarianceBound.Common.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal

namespace VarianceBound

variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]

private theorem PDF.lintegral_eq_one (p : PDF X) : (∫⁻ x, p x) = 1 := p.unit_mass

private theorem PDF.lintegral_ne_top (p : PDF X) : (∫⁻ x, p x) ≠ ∞ := by
  rw [p.lintegral_eq_one]
  exact ENNReal.one_ne_top

private theorem edist_ennreal (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    edist a b = ‖a.toReal - b.toReal‖ₑ := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  rw [ENNReal.edist_coe, ← eDist_eq_eNorm_sub]
  rfl

private theorem measurable_edist_density {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => edist (f x) (g x)) := by
  simp only [ENNReal.edist_eq_max]
  exact (hf.sub hg).max (hg.sub hf)

private theorem lintegral_edist_pdf_le (p q : PDF X) : (∫⁻ x, edist (p x) (q x)) ≤ 2 := by
  calc
    (∫⁻ x, edist (p x) (q x)) ≤ ∫⁻ x, p x + q x :=
      lintegral_mono fun x => by
        rw [ENNReal.edist_eq_max]
        exact max_le (tsub_le_self.trans le_self_add) (tsub_le_self.trans le_add_self)
    _ = 2 := by
      rw [lintegral_add_left p.measurable_density, p.lintegral_eq_one, q.lintegral_eq_one,
        one_add_one_eq_two]

private theorem lintegral_sqrt_mul_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z, (f z * g z) ^ (1 / 2 : ℝ) ∂μ) ≤
      ((∫⁻ z, f z ∂μ) * (∫⁻ z, g z ∂μ)) ^ (1 / 2 : ℝ) := by
  have hsq (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]
    norm_num
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simpa only [one_div, Pi.mul_apply, hsq] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two (hf.pow_const (1 / 2 : ℝ)).aemeasurable
      (hg.pow_const (1 / 2 : ℝ)).aemeasurable

private theorem affinity_le_one (p q : PDF X) :
    (∫⁻ x, (p x * q x) ^ (1 / 2 : ℝ)) ≤ 1 := by
  simpa only [p.lintegral_eq_one, q.lintegral_eq_one, mul_one, ENNReal.one_rpow] using
    lintegral_sqrt_mul_le (μ := volume) p.measurable_density q.measurable_density

private theorem edist_add_two_min (a b : ℝ≥0∞) :
    edist a b + 2 * min a b = a + b := by
  have h (u v : ℝ≥0∞) (huv : u ≤ v) :
      edist u v + 2 * min u v = u + v := by
    rw [ENNReal.edist_eq_max, tsub_eq_zero_of_le huv, zero_max, min_eq_left huv, two_mul,
      ← add_assoc, tsub_add_cancel_of_le huv, add_comm]
  rcases le_total a b with hab | hba
  · exact h a b hab
  · rw [edist_comm, min_comm, add_comm a b]
    exact h b a hba

private theorem min_le_sqrt_mul (a b : ℝ≥0∞) : min a b ≤ (a * b) ^ (1 / 2 : ℝ) := by
  calc
    min a b = (min a b * min a b) ^ (1 / 2 : ℝ) := by
      rw [← sq, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (a * b) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (mul_le_mul' (min_le_left ..) (min_le_right ..)) (by norm_num)

/-- The overlap identity used in eq:peak. Applying it to a density and its translate
identifies one minus the translation distance with the integral of their pointwise minimum. -/
theorem tv_eq_one_sub_overlap (p q : PDF X) :
    TV p q = 1 - (∫⁻ x, min (p x) (q x)).toReal := by
  have hmin := p.measurable_density.min q.measurable_density
  have hmin_fin : (∫⁻ x, min (p x) (q x)) ≠ ∞ :=
    ne_top_of_le_ne_top p.lintegral_ne_top (lintegral_mono fun _ => min_le_left ..)
  have hed_fin : (∫⁻ x, edist (p x) (q x)) ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num) (lintegral_edist_pdf_le p q)
  have hsplit : (∫⁻ x, edist (p x) (q x)) + 2 * (∫⁻ x, min (p x) (q x)) = 2 := by
    calc
      _ = ∫⁻ x, edist (p x) (q x) + 2 * min (p x) (q x) := by
        rw [lintegral_add_left (measurable_edist_density p.measurable_density q.measurable_density),
          lintegral_const_mul _ hmin]
      _ = ∫⁻ x, p x + q x := lintegral_congr fun _ => edist_add_two_min _ _
      _ = 2 := by
        rw [lintegral_add_left p.measurable_density, p.lintegral_eq_one, q.lintegral_eq_one,
          one_add_one_eq_two]
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hed_fin (ENNReal.mul_ne_top (by norm_num) hmin_fin),
    ENNReal.toReal_mul] at hreal
  simp only [ENNReal.toReal_ofNat] at hreal
  simp only [TV, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  linarith

private theorem sqrt_sum_sq (a b : ℝ≥0∞) :
    (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) ^ 2 = a + b + 2 * (a * b) ^ (1 / 2 : ℝ) := by
  have hsq (c : ℝ≥0∞) : (c ^ (1 / 2 : ℝ)) ^ 2 = c := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [add_sq, hsq, hsq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

private theorem sqrt_diff_sq (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    edist (a ^ (1 / 2 : ℝ)) (b ^ (1 / 2 : ℝ)) ^ 2 + 2 * (a * b) ^ (1 / 2 : ℝ) = a + b := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [edist_ennreal _ _ (ENNReal.rpow_ne_top_of_nonneg hhalf ha)
    (ENNReal.rpow_ne_top_of_nonneg hhalf hb)]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add ha hb]
  simp only [ENNReal.toReal_pow, toReal_eNorm, Real.norm_eq_abs, sq_abs, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul
      ENNReal.toReal_nonneg]
  nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a := a)),
    Real.sq_sqrt (ENNReal.toReal_nonneg (a := b))]

private theorem edist_sqrt_mul_sum (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) :
    edist (a ^ (1 / 2 : ℝ)) (b ^ (1 / 2 : ℝ)) *
      (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) = edist a b := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [edist_ennreal _ _ (ENNReal.rpow_ne_top_of_nonneg hhalf ha)
    (ENNReal.rpow_ne_top_of_nonneg hhalf hb), edist_ennreal _ _ ha hb]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add
    (ENNReal.rpow_ne_top_of_nonneg hhalf ha) (ENNReal.rpow_ne_top_of_nonneg hhalf hb),
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow, toReal_eNorm, Real.norm_eq_abs]
  rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a.toReal) (Real.sqrt_nonneg b.toReal)),
    ← abs_mul, mul_comm (√a.toReal - √b.toReal), ← sq_sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg,
    Real.sq_sqrt ENNReal.toReal_nonneg]

/-- In sec:comparison, squared Hellinger distance is bounded by probability
TV, which is bounded by the square root of twice the squared Hellinger distance. -/
theorem tv_hell (p q : PDF X) :
    H2 p q ≤ TV p q ∧ TV p q ≤ Real.sqrt (2 * H2 p q) := by
  let g : X → ℝ≥0∞ := fun x => (p x * q x) ^ (1 / 2 : ℝ)
  have hg : Measurable g := (p.measurable_density.mul q.measurable_density).pow_const _
  have hg_le : (∫⁻ x, g x) ≤ 1 := affinity_le_one p q
  have hg_fin := ne_top_of_le_ne_top ENNReal.one_ne_top hg_le
  constructor
  · -- Compare overlap with the square-root affinity.
    rw [tv_eq_one_sub_overlap, H2]
    exact sub_le_sub_left (ENNReal.toReal_mono hg_fin
      (lintegral_mono fun x => min_le_sqrt_mul (p x) (q x))) 1
  · let u : X → ℝ≥0∞ := fun x => edist (p x ^ (1 / 2 : ℝ)) (q x ^ (1 / 2 : ℝ))
    let v : X → ℝ≥0∞ := fun x => p x ^ (1 / 2 : ℝ) + q x ^ (1 / 2 : ℝ)
    have hu : Measurable u :=
      measurable_edist_density (p.measurable_density.pow_const _) (q.measurable_density.pow_const _)
    have hv : Measurable v :=
      (p.measurable_density.pow_const _).add (q.measurable_density.pow_const _)
    have hpq : ∀ᵐ x ∂(volume : Measure X), p x ≠ ∞ ∧ q x ≠ ∞ := by
      filter_upwards [ae_lt_top p.measurable_density p.lintegral_ne_top,
        ae_lt_top q.measurable_density q.lintegral_ne_top] with x hp hq
      exact ⟨hp.ne, hq.ne⟩
    -- Integrate the squared difference and squared sum of the roots.
    have hu_split : (∫⁻ x, u x ^ 2) + 2 * (∫⁻ x, g x) = 2 := by
      calc
        _ = ∫⁻ x, u x ^ 2 + 2 * g x := by
          rw [lintegral_add_left (hu.pow_const 2), lintegral_const_mul _ hg]
        _ = ∫⁻ x, p x + q x :=
          lintegral_congr_ae (hpq.mono fun x hx => sqrt_diff_sq _ _ hx.1 hx.2)
        _ = 2 := by
          rw [lintegral_add_left p.measurable_density, p.lintegral_eq_one, q.lintegral_eq_one,
            one_add_one_eq_two]
    have hu_le : (∫⁻ x, u x ^ 2) ≤ 2 := by
      rw [← hu_split]
      exact le_self_add
    have hu_fin : (∫⁻ x, u x ^ 2) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hu_le
    have hu_mass : (∫⁻ x, u x ^ 2).toReal = 2 * H2 p q := by
      have h := congrArg ENNReal.toReal hu_split
      rw [ENNReal.toReal_add hu_fin (ENNReal.mul_ne_top (by norm_num) hg_fin),
        ENNReal.toReal_mul] at h
      simp only [ENNReal.toReal_ofNat] at h
      change (∫⁻ x, u x ^ 2).toReal = 2 * (1 - (∫⁻ x, g x).toReal)
      linarith
    have hv_le : (∫⁻ x, v x ^ 2) ≤ 4 := by
      calc
        (∫⁻ x, v x ^ 2) = 2 + 2 * (∫⁻ x, g x) := by
          change (∫⁻ x, (p x ^ (1 / 2 : ℝ) + q x ^ (1 / 2 : ℝ)) ^ 2) = _
          simp_rw [sqrt_sum_sq]
          rw [lintegral_add_left (show Measurable (fun x => p x + q x) from
            p.measurable_density.add q.measurable_density),
            lintegral_const_mul _ hg, lintegral_add_left p.measurable_density,
            p.lintegral_eq_one, q.lintegral_eq_one, one_add_one_eq_two]
        _ ≤ 2 + 2 * 1 := add_le_add_right (mul_le_mul' le_rfl hg_le) _
        _ = 4 := by norm_num
    have hv_fin : (∫⁻ x, v x ^ 2) ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hv_le
    -- Factor the density difference and apply Cauchy–Schwarz.
    have hfactor : (∫⁻ x, u x * v x) = ∫⁻ x, edist (p x) (q x) :=
      lintegral_congr_ae (hpq.mono fun x hx => edist_sqrt_mul_sum _ _ hx.1 hx.2)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hu.aemeasurable hv.aemeasurable
    rw [show (∫⁻ x, (u * v) x) = ∫⁻ x, edist (p x) (q x) from hfactor] at hcs
    simp only [ENNReal.rpow_two] at hcs
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu_fin)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hv_fin)) hcs
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      hu_mass] at hreal
    have hv_sqrt : Real.sqrt ((∫⁻ x, v x ^ 2).toReal) ≤ 2 := by
      calc
        _ ≤ Real.sqrt (4 : ℝ) :=
          Real.sqrt_le_sqrt (by simpa using ENNReal.toReal_mono (by norm_num) hv_le)
        _ = 2 := by norm_num
    have hbound := hreal.trans (mul_le_mul_of_nonneg_left hv_sqrt (Real.sqrt_nonneg _))
    simp only [TV, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    linarith

/-- The full variation of the difference of two probability laws is twice the probability
TV of their densities. This gives the factor of two in eq:small-jac for the projected
record law and its balanced translate. -/
theorem tvDist_law_eq (p q : PDF X) : tvDist p.law q.law = 2 * TV p q := by
  have hp := integrable_toReal_of_lintegral_ne_top
    p.measurable_density.aemeasurable p.lintegral_ne_top
  have hq := integrable_toReal_of_lintegral_ne_top
    q.measurable_density.aemeasurable q.lintegral_ne_top
  -- The signed difference has the difference of the real densities as its density.
  have hsigned :
      p.law.toSignedMeasure - q.law.toSignedMeasure =
        (volume : Measure X).withDensityᵥ (fun x => (p x).toReal - (q x).toReal) := by
    rw [withDensityᵥ_sub' hp hq]
    congr 1
    · exact (withDensityᵥ_toReal p.measurable_density.aemeasurable p.lintegral_ne_top).symm
    · exact (withDensityᵥ_toReal q.measurable_density.aemeasurable q.lintegral_ne_top).symm
  have hfull : etvDist p.law q.law = ∫⁻ x, edist (p x) (q x) := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist, hsigned,
      Measure.variation_withDensityᵥ (show Integrable (fun x => (p x).toReal - (q x).toReal)
        volume from hp.sub hq), withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    apply lintegral_congr_ae
    filter_upwards [ae_lt_top p.measurable_density p.lintegral_ne_top,
      ae_lt_top q.measurable_density q.lintegral_ne_top] with x hpx hqx
    exact (edist_ennreal (p x) (q x) hpx.ne hqx.ne).symm
  rw [tvDist, hfull]
  simp only [TV, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  ring

private theorem abs_mass_sub_le_tvDist_restrict {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (H : Set X) :
    |mass μ H - mass ν H| ≤ tvDist (μ.restrict H) (ν.restrict H) := by
  have h₁ := tvDist_triangle (μ.restrict H) (ν.restrict H) 0
  have h₂ := tvDist_triangle (ν.restrict H) (μ.restrict H) 0
  rw [tvDist_comm (ν.restrict H) (μ.restrict H)] at h₂
  simp only [tvDist_zero_right, measureReal_restrict_apply_univ] at h₁ h₂
  change |μ.real H - ν.real H| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- The difference of two event probabilities is bounded by probability TV,
as used in eq:unweighted and eq:balflux. -/
theorem tv_event (p q : PDF X) (H : Set X) (hH : MeasurableSet H) :
    |mass p.law H - mass q.law H| ≤ TV p q := by
  -- The event and its complement have opposite mass differences.
  have hcompl : mass p.law Hᶜ - mass q.law Hᶜ = -(mass p.law H - mass q.law H) := by
    change p.law.real Hᶜ - q.law.real Hᶜ = -(p.law.real H - q.law.real H)
    simp only [measureReal_compl hH, probReal_univ]
    ring
  have h₁ := abs_mass_sub_le_tvDist_restrict (μ := p.law) (ν := q.law) H
  have h₂ := abs_mass_sub_le_tvDist_restrict (μ := p.law) (ν := q.law) Hᶜ
  rw [hcompl, abs_neg] at h₂
  have hsplit := tvDist_restrict_add_compl (μ := p.law) (ν := q.law) hH
  rw [tvDist_law_eq] at hsplit
  linarith

private theorem edist_lintegral_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {f g : Z → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    edist (∫⁻ z, f z ∂μ) (∫⁻ z, g z ∂μ) ≤ ∫⁻ z, edist (f z) (g z) ∂μ := by
  -- Integrate the two inequalities expressing the pointwise triangle bound.
  rw [ENNReal.edist_le_iff_le_add_right]
  constructor
  · rw [← lintegral_add_left hg]
    exact lintegral_mono fun z => ENNReal.le_add_edist (f z) (g z)
  · rw [← lintegral_add_left hf]
    exact lintegral_mono fun z => by
      simpa only [edist_comm (g z) (f z)] using ENNReal.le_add_edist (g z) (f z)

/-- The projection inequalities of sec:comparison used in eq:monotone.
Both distances contract when the second coordinate is integrated out. -/
theorem dist_contract [SFinite (volume : Measure Y)] (p q : PDF (X × Y)) :
    TV (marginalPDF p) (marginalPDF q) ≤ TV p q ∧
    H2 (marginalPDF p) (marginalPDF q) ≤ H2 p q := by
  constructor
  · -- Apply the integral triangle inequality on each fiber and then Tonelli.
    have h := lintegral_mono (μ := volume) fun x : X => edist_lintegral_le (μ := volume)
      (p.measurable_density.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun y : Y => p (x, y)))
      (q.measurable_density.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun y : Y => q (x, y)))
    change (∫⁻ x, edist (marginalPDF p x) (marginalPDF q x)) ≤
      ∫⁻ x, ∫⁻ y, edist (p (x, y)) (q (x, y)) at h
    rw [← lintegral_prod _
      (measurable_edist_density p.measurable_density q.measurable_density).aemeasurable] at h
    have hfin := ne_top_of_le_ne_top (by norm_num) (lintegral_edist_pdf_le p q)
    simp only [TV, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin h) (by norm_num)
  · -- Cauchy–Schwarz on each fiber increases the integrated affinity.
    have h := lintegral_mono (μ := volume) fun x : X => lintegral_sqrt_mul_le (μ := volume)
      (p.measurable_density.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun y : Y => p (x, y)))
      (q.measurable_density.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun y : Y => q (x, y)))
    change (∫⁻ x, ∫⁻ y, (p (x, y) * q (x, y)) ^ (1 / 2 : ℝ)) ≤
      ∫⁻ x, (marginalPDF p x * marginalPDF q x) ^ (1 / 2 : ℝ) at h
    have hmeas : Measurable (fun z => (p z * q z) ^ (1 / 2 : ℝ)) :=
      (p.measurable_density.mul q.measurable_density).pow_const _
    rw [← lintegral_prod _ hmeas.aemeasurable] at h
    have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top
      (affinity_le_one (marginalPDF p) (marginalPDF q))
    exact sub_le_sub_left (ENNReal.toReal_mono hfin h) 1

end VarianceBound
