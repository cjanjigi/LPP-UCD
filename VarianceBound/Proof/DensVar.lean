module

public import VarianceBound.Fluctuation.Frozen.Results.BallMass
public import VarianceBound.Fluctuation.Frozen.Results.MomentInf
public import VarianceBound.Proofs.Results.DensityCapPos
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Order.Group.Lattice
import VarianceBound.Proofs.Results.IntegrableCenteredPower

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

/-- The interval mass, moment infimum, and variance bounds of `lm:dens-var` and
`dens-var`, with finite moments supplied by its premises. -/
theorem dens_var_provider {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (X : (_a : Ω) → ℝ) (κ : ℝ≥0) (hX : HasDensityBound P X κ) :
    let hκ : (0 : ℝ) < κ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (density_cap_pos_provider hX))
    let intervalCap (s : ℝ) := ENNReal.ofReal (2 * (κ : ℝ) * s)
    let momentLowerBound (q : ℝ) (_hq : 0 < q) (_hκ : (0 : ℝ) < κ) :=
      (2 * (κ : ℝ)) ^ (-q) / (q + 1)
    let varianceBound (_hκ : (0 : ℝ) < κ) := 1 / (12 * (κ : ℝ)^2)
    (∀ (a s : ℝ) (_hs : 0 < s), ballMass P X hX.1 a s ≤ intervalCap s) ∧
    (∀ (q : ℝ) (hq : 0 < q) (hXq : MemLp X (ENNReal.ofReal q) P),
      momentLowerBound q hq hκ ≤ momentInf P X hX.1 q hq hXq) ∧
    (∀ _hL2 : MemLp X 2 P, varianceBound hκ ≤ variance X P) := by
  dsimp only
  -- The PDF has mass one, so the density cap and the cutoff are positive.
  have hκ : (0 : ℝ) < κ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (density_cap_pos_provider hX))
  let c : ℝ := 2 * (κ : ℝ)
  let b : ℝ := c⁻¹
  have hc : 0 < c := mul_pos two_pos hκ
  have hb : 0 < b := inv_pos.mpr hc
  have hcb : c * b = 1 := mul_inv_cancel₀ hc.ne'
  let : HasPDF X P volume := hX.2.1
  -- Transfer the interval event to the law of X and integrate its capped PDF.
  have hInterval (a s : ℝ) (hs : 0 < s) :
      ballMass P X hX.1 a s ≤ ENNReal.ofReal (c * s) := by
    have hEvent : {x | |X x - a| ≤ s} = X ⁻¹' Icc (a - s) (a + s) := by
      ext x
      change |X x - a| ≤ s ↔ a - s ≤ X x ∧ X x ≤ a + s
      rw [abs_le]
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hPdfCap : ∀ᵐ y ∂(volume : Measure ℝ), pdf X P volume y ≤ (κ : ℝ≥0∞) :=
      (ENNReal.ae_le_essSup (pdf X P volume)).mono fun _ hy => hy.trans hX.2.2
    change P {x | |X x - a| ≤ s} ≤ _
    rw [hEvent, ← Measure.map_apply hX.1 measurableSet_Icc,
      map_eq_setLIntegral_pdf X P volume measurableSet_Icc]
    calc
      (∫⁻ y in Icc (a - s) (a + s), pdf X P volume y) ≤
          ∫⁻ _ in Icc (a - s) (a + s), (κ : ℝ≥0∞) :=
        lintegral_mono_ae (ae_restrict_le hPdfCap)
      _ = ENNReal.ofReal (c * s) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul κ.coe_nonneg]
        congr 1
        dsimp [c]
        ring
  -- Evaluate the power primitives used for the layer weight and the cutoff.
  have hPowerIntegral (r t : ℝ) (hr : -1 < r) :
      (∫ s in (0 : ℝ)..t, s ^ r) = t ^ (r + 1) / (r + 1) := by
    rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
  have hMoment (q : ℝ) (hq : 0 < q) (hXq : MemLp X (ENNReal.ofReal q) P) (a : ℝ) :
      c ^ (-q) / (q + 1) ≤ ∫ x, |X x - a| ^ q ∂P := by
    let Y : Ω → ℝ := fun x => |X x - a|
    let g : ℝ → ℝ := fun s => q * s ^ (q - 1)
    let l : ℝ → ℝ := fun s => g s * (1 - c * s)
    have hq1 : -1 < q - 1 := by linarith
    have hq1add : q - 1 + 1 = q := sub_add_cancel q 1
    have hqne : q ≠ 0 := hq.ne'
    have hY : Measurable Y := (hX.1.sub_const a).abs
    have hYnonneg (x : Ω) : 0 ≤ Y x := abs_nonneg _
    have hgInt (t : ℝ) : IntervalIntegrable g volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' hq1).const_mul q
    have hgNonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s :=
      mul_nonneg hq.le (Real.rpow_nonneg hs _)
    have hgPrimitive (t : ℝ) : (∫ s in (0 : ℝ)..t, g s) = t ^ q := by
      rw [show g = (fun s => q * s ^ (q - 1)) from rfl, intervalIntegral.integral_const_mul,
        hPowerIntegral (q - 1) t hq1, hq1add]
      field_simp
    -- Apply weighted layer cake to the centered absolute value.
    have hLayer :
        (∫⁻ x, ENNReal.ofReal (Y x ^ q) ∂P) =
          ∫⁻ s in Ioi 0, P {x | s < Y x} * ENNReal.ofReal (g s) := by
      have hgAE : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ g s :=
        (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => hgNonneg hs.le
      simpa only [hgPrimitive] using
        lintegral_comp_eq_lintegral_meas_lt_mul P (Eventually.of_forall hYnonneg)
          hY.aemeasurable (fun t _ => hgInt t) hgAE
    -- On the cutoff interval, the complement of the closed ball has the stated lower bound.
    have hTail (s : ℝ) (hs : s ∈ Ioc 0 b) :
        ENNReal.ofReal (1 - c * s) ≤ P {x | s < Y x} := by
      have hBallMeas : MeasurableSet {x | Y x ≤ s} := measurableSet_le hY measurable_const
      have hTailEvent : {x | s < Y x} = {x | Y x ≤ s}ᶜ := by
        ext x
        change s < Y x ↔ ¬ Y x ≤ s
        exact not_le.symm
      rw [hTailEvent, measure_compl hBallMeas (measure_ne_top P _), measure_univ,
        ENNReal.ofReal_sub 1 (mul_nonneg hc.le hs.1.le), ENNReal.ofReal_one]
      exact tsub_le_tsub_left (hInterval a s hs.1) 1
    have hlNonneg (s : ℝ) (hs : s ∈ Ioc 0 b) : 0 ≤ l s := by
      have hcs : c * s ≤ 1 := (mul_le_mul_of_nonneg_left hs.2 hc.le).trans_eq hcb
      exact mul_nonneg (hgNonneg hs.1.le) (sub_nonneg.mpr hcs)
    have hCut :
        (∫⁻ s in Ioc 0 b, ENNReal.ofReal (l s)) ≤
          ∫⁻ x, ENNReal.ofReal (Y x ^ q) ∂P := by
      rw [hLayer]
      calc
        (∫⁻ s in Ioc 0 b, ENNReal.ofReal (l s)) ≤
            ∫⁻ s in Ioc 0 b, P {x | s < Y x} * ENNReal.ofReal (g s) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [show l s = g s * (1 - c * s) from rfl, ENNReal.ofReal_mul (hgNonneg hs.1.le), mul_comm]
          exact mul_le_mul_of_nonneg_right (hTail s hs) zero_le
        _ ≤ _ := lintegral_mono_set fun _ hs => hs.1
    -- Expand the cutoff integrand and integrate the two powers.
    have hlExpand : EqOn l (fun s => g s - (q * c) * s ^ q) (Ioc 0 b) := by
      intro s hs
      have hShift : s ^ q = s ^ (q - 1) * s := by
        calc
          s ^ q = s ^ (q - 1 + 1) := by rw [hq1add]
          _ = s ^ (q - 1) * s := by rw [Real.rpow_add hs.1, Real.rpow_one]
      dsimp [l, g]
      rw [hShift]
      ring
    have hSecondInt : IntervalIntegrable (fun s : ℝ => (q * c) * s ^ q) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < q)).const_mul (q * c)
    have hlInt : IntegrableOn l (Ioc 0 b) :=
      ((hgInt b).sub hSecondInt).1.congr_fun (fun s hs => (hlExpand hs).symm) measurableSet_Ioc
    have hCutIntegral : (∫ s in Ioc 0 b, l s) = c ^ (-q) / (q + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hlExpand, ← intervalIntegral.integral_of_le hb.le,
        intervalIntegral.integral_sub (hgInt b) hSecondInt, hgPrimitive,
        intervalIntegral.integral_const_mul, hPowerIntegral q b (by linarith)]
      have hbPow : b ^ q = c ^ (-q) := by
        change c⁻¹ ^ q = c ^ (-q)
        rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le]
      rw [Real.rpow_add hb, Real.rpow_one, ← hbPow]
      have hCancel : q * c * (b ^ q * b) = q * b ^ q := by
        rw [show q * c * (b ^ q * b) = q * b ^ q * (c * b) by ring, hcb, mul_one]
      rw [← mul_div_assoc, hCancel]
      field_simp
      ring
    -- The premises supply integrability for the conversion to a real expectation.
    have hYqInt : Integrable (fun x => Y x ^ q) P :=
      integrable_centered_power_provider hq hXq a
    have hlAE : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 b)] l :=
      (ae_restrict_mem measurableSet_Ioc).mono hlNonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hlInt hlAE, hCutIntegral,
      ← ofReal_integral_eq_lintegral_ofReal hYqInt
        (Eventually.of_forall fun x => Real.rpow_nonneg (hYnonneg x) q)] at hCut
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hCut
  refine ⟨hInterval, ?_, ?_⟩
  · -- The lower bound is independent of the center, so it also bounds the infimum.
    intro q hq hXq
    unfold momentInf centeredMoment
    exact le_ciInf (hMoment q hq hXq)
  · -- At q = 2, take the center to be the mean and identify the integral with variance.
    intro hL2
    have hX2 : MemLp X (ENNReal.ofReal (2 : ℝ)) P := by simpa using hL2
    have hMean := hMoment 2 two_pos hX2 (∫ x, X x ∂P)
    have hConstant : c ^ (-(2 : ℝ)) / (2 + 1) = 1 / (12 * (κ : ℝ)^2) := by
      rw [Real.rpow_neg hc.le, Real.rpow_two]
      dsimp [c]
      field_simp
      ring
    rw [hConstant] at hMean
    simp_rw [Real.rpow_two, sq_abs] at hMean
    rw [variance_eq_integral hX.1.aemeasurable]
    exact hMean

end VarianceBound.Fluctuation
