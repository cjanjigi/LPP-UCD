module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Analysis.DensityEnvelope

@[expose] public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal

namespace VarianceBound

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]
  [MeasureSpace Y] [BorelSpace Y] [IsAddHaarMeasure (volume : Measure Y)]
  [FiniteDimensional ℝ Y]

/-- change of coordinates for eq:A. The pushforward volume supplies
the factor which normalizes the pulled-back PDF. -/
theorem exists_chart_pdf (p : PDF X) (hl : LogConcave₀ p) (e : X ≃L[ℝ] Y) :
    ∃ (c : ℝ≥0∞) (q : PDF Y), 0 < c ∧ c < ⊤ ∧
      volume.map e = c • (volume : Measure Y) ∧
      (∀ y, q y = c * p (e.symm y)) ∧ LogConcave₀ q := by
  let μ : Measure Y := volume.map e
  let _ : IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  let c : ℝ≥0 := addHaarScalarFactor μ (volume : Measure Y)
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmap : μ = (c : ℝ≥0∞) • (volume : Measure Y) :=
    isAddLeftInvariant_eq_smul μ volume
  have hm : Measurable (fun y => p (e.symm y)) :=
    p.measurable_density.comp e.symm.continuous.measurable
  let q : PDF Y :=
    { density := fun y => (c : ℝ≥0∞) * p (e.symm y)
      measurable_density := measurable_const.mul hm
      unit_mass := by
        change (∫⁻ y, (c : ℝ≥0∞) * p (e.symm y)) = 1
        rw [lintegral_const_mul _ hm]
        change (c : ℝ≥0∞) • (∫⁻ y, p (e.symm y)) = 1
        rw [← lintegral_smul_measure, ← hmap]
        change (∫⁻ y, p (e.symm y) ∂(volume.map e)) = 1
        rw [lintegral_map hm e.continuous.measurable]
        simpa only [e.symm_apply_apply] using p.unit_mass }
  exact ⟨c, q, ENNReal.coe_pos.mpr hc, ENNReal.coe_lt_top, hmap, fun _ => rfl,
    lc_scale (lc_pull hl e.symm.toLinearEquiv.toLinearMap.toAffineMap) _ ENNReal.coe_lt_top⟩

/-- The product Lebesgue measure in the translation chart of eq:peak is Haar. -/
instance translationVolumeHaar {I : Type*} [Fintype I] :
    IsAddHaarMeasure (volume : Measure (ℝ × V I)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (V I))

/-- The exponential envelope in eq:peak holds in the product norm of the
translation coordinates. -/
theorem lc_envelope_prod {I : Type*} [Fintype I]
    (p : PDF (ℝ × V I)) (hl : LogConcave₀ p) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ z, p z ≤ ENNReal.ofReal (C * Real.exp (-a * ‖z‖)) := by
  classical
  let J := Fin (1 + Fintype.card I)
  have hd : Module.finrank ℝ (ℝ × V I) = Module.finrank ℝ (V J) := by
    simp [J, Module.finrank_prod]
  let e : (ℝ × V I) ≃L[ℝ] V J := ContinuousLinearEquiv.ofFinrankEq hd
  let _ : IsAddHaarMeasure (volume : Measure (V J)) := isAddHaarMeasure_volume_pi J
  obtain ⟨c, q, hc, hcf, _, hq, hlq⟩ := exists_chart_pdf p hl e
  obtain ⟨C, a, hC, ha, hbound⟩ := lc_envelope q hlq
  let K := 1 + ‖e.symm.toContinuousLinearMap‖
  have hK : 0 < K := by dsimp [K]; positivity
  have hcR : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hcf.ne
  refine ⟨C / c.toReal, a / K, div_pos hC hcR, div_pos ha hK, fun z => ?_⟩
  have hn : ‖z‖ ≤ K * ‖e z‖ := calc
    ‖z‖ = ‖e.symm (e z)‖ := by rw [e.symm_apply_apply]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e z‖ := e.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ K * ‖e z‖ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  have hexp : Real.exp (-a * ‖e z‖) ≤ Real.exp (-(a / K) * ‖z‖) := by
    apply Real.exp_le_exp.mpr
    have h : ‖z‖ / K ≤ ‖e z‖ := (div_le_iff₀ hK).2 ((mul_comm K ‖e z‖) ▸ hn)
    calc
      -a * ‖e z‖ ≤ -a * (‖z‖ / K) := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le)
      _ = _ := by ring
  have hz := hbound (e z)
  rw [hq, e.symm_apply_apply] at hz
  calc
    p z = c⁻¹ * (c * p z) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hcf.ne, one_mul]
    _ ≤ c⁻¹ * ENNReal.ofReal (C * Real.exp (-a * ‖e z‖)) := by gcongr
    _ ≤ ENNReal.ofReal (C / c.toReal * Real.exp (-(a / K) * ‖z‖)) := by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc.ne'),
        ENNReal.toReal_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcR.le)]
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hC.le)
        (inv_nonneg.mpr hcR.le)

/-- The one-dimensional exponential majorant used in eq:peak is integrable. -/
theorem integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ => Real.exp (-a * |s|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun s hs => ?_) measurableSet_Iic
    rw [abs_of_nonpos hs]
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).congr_fun
      (fun s hs => ?_) measurableSet_Ioi
    rw [abs_of_pos hs]

/-- The radial exponential majorant in eq:peak is integrable over any finite
set of residual coordinates. -/
theorem integrable_exp_neg_pi_norm {I : Type*} [Fintype I] {a : ℝ} (ha : 0 < a) :
    Integrable (fun y : V I => Real.exp (-a * ‖y‖)) := by
  classical
  let K : ℝ := Fintype.card I + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hprod : Integrable (fun y : V I => ∏ i : I, Real.exp (-(a / K) * |y i|)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_abs (div_pos ha hK))
  refine hprod.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  have hsum : (∑ i : I, |y i|) ≤ K * ‖y‖ := calc
    _ ≤ ∑ _i : I, ‖y‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm y i
    _ ≤ _ := by simp [K, add_mul, norm_nonneg]
  have h := mul_le_mul_of_nonneg_left hsum (div_nonneg ha.le hK.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hK.ne'] at h
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact h

private theorem ae_eq_Icc_of_convex {S : Set ℝ} (hS : Convex ℝ S) (hne : S.Nonempty)
    (hl : BddBelow S) (hu : BddAbove S) : S =ᵐ[volume] Icc (sInf S) (sSup S) := by
  have hi := hS.isConnected hne
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := sInf S) (b := sSup S)]
    with x hx
  exact ⟨fun hx => subset_Icc_csInf_csSup hl hu hx, fun hx' => hi.Ioo_csInf_csSup_subset hl hu (hx.mpr hx')⟩

/-- The interval computation in tv-fiber. Its overlap with a right translate
has length equal to the original length minus the part that is lost. -/
theorem volume_inter_sub_preimage {S : Set ℝ} (hS : Convex ℝ S)
    (hl : BddBelow S) (hu : BddAbove S) {t : ℝ} (ht : 0 ≤ t) :
    volume (S ∩ (fun s : ℝ => s - t) ⁻¹' S) =
      volume S - min (ENNReal.ofReal t) (volume S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  -- Endpoints have zero volume, also after translation.
  let a := sInf S
  let b := sSup S
  have hs := ae_eq_Icc_of_convex hS hne hl hu
  have htrans := (measurePreserving_sub_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae hs
  have heq : S ∩ (fun s : ℝ => s - t) ⁻¹' S =ᵐ[volume] Icc (a + t) b := by
    filter_upwards [hs, htrans] with x hx hy
    change (x ∈ S ∧ x - t ∈ S) ↔ a + t ≤ x ∧ x ≤ b
    change x - t ∈ S ↔ x - t ∈ Icc a b at hy
    rw [hx, hy]
    simp only [mem_Icc]
    constructor <;> intro h <;> obtain ⟨h₁, h₂⟩ := h
    · exact ⟨by linarith [h₂.1], h₁.2⟩
    · exact ⟨⟨by linarith, h₂⟩, ⟨by linarith, by linarith⟩⟩
  rw [measure_congr heq, measure_congr hs, Real.volume_Icc, Real.volume_Icc]
  change ENNReal.ofReal (b - (a + t)) =
    ENNReal.ofReal (b - a) - min (ENNReal.ofReal t) (ENNReal.ofReal (b - a))
  rw [min_comm (ENNReal.ofReal t), tsub_min, ← ENNReal.ofReal_sub _ ht]
  congr 1
  ring

end

end VarianceBound
