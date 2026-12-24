module

public import VarianceBound.Comparison.TranslationRate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Comparison.Distances

@[expose] public section

open MeasureTheory Measure Set Filter Function
open scoped Topology ContDiff

namespace VarianceBound

local notation "LC" => LogConcave₀

variable {X : Type*} [MeasureSpace X]

private theorem pdf_ae_lt_top (p : PDF X) : ∀ᵐ x ∂(volume : Measure X), p x < ⊤ :=
  ae_lt_top p.measurable_density (p.unit_mass.trans_ne ENNReal.one_ne_top)

private theorem integrable_real_density (p : PDF X) :
    Integrable (fun x => (p x).toReal) :=
  integrable_toReal_of_lintegral_ne_top p.measurable_density.aemeasurable
    (p.unit_mass.trans_ne ENNReal.one_ne_top)

private theorem integrable_test {μ : Measure X} [IsFiniteMeasure μ]
    {φ : X → ℝ} (hφ : Measurable φ) (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hunit x).1]
      using (hunit x).2)

private theorem integral_test_density_sub (p q : PDF X) {φ : X → ℝ}
    (hφ : Measurable φ) (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Integrable φ p.law ∧ Integrable φ q.law ∧
    Integrable (fun x => φ x * ((q x).toReal - (p x).toReal)) ∧
    (∫ x, φ x ∂q.law) - (∫ x, φ x ∂p.law) =
      ∫ x, φ x * ((q x).toReal - (p x).toReal) := by
  have hp : Integrable φ p.law := integrable_test hφ hunit
  have hq : Integrable φ q.law := integrable_test hφ hunit
  have hp' := (integrable_withDensity_iff p.measurable_density (pdf_ae_lt_top p)).mp hp
  have hq' := (integrable_withDensity_iff q.measurable_density (pdf_ae_lt_top q)).mp hq
  refine ⟨hp, hq, ?_, ?_⟩
  · simpa only [mul_sub] using hq'.sub' hp'
  · rw [PDF.law, PDF.law,
      integral_withDensity_eq_integral_toReal_smul q.measurable_density (pdf_ae_lt_top q) _,
      integral_withDensity_eq_integral_toReal_smul p.measurable_density (pdf_ae_lt_top p) _]
    simp only [smul_eq_mul, mul_comm _ (φ _), mul_sub, integral_sub hq' hp']

private theorem tv_eq_integral_positive_set (p q : PDF X) :
    let d := fun x => (q x).toReal - (p x).toReal
    let H := {x | 0 < d x}
    MeasurableSet H ∧ Integrable (H.indicator d) ∧
      TV p q = ∫ x, H.indicator d x := by
  dsimp only
  let d := fun x => (q x).toReal - (p x).toReal
  let H := {x | 0 < d x}
  have hd : Measurable d := q.measurable_density.ennreal_toReal.sub
    p.measurable_density.ennreal_toReal
  have hH : MeasurableSet H := measurableSet_lt measurable_const hd
  have hmin : Measurable (fun x => min (p x) (q x)) :=
    p.measurable_density.min q.measurable_density
  have hminFin : (∫⁻ x, min (p x) (q x)) ≠ ⊤ :=
    ne_top_of_le_ne_top (p.unit_mass.trans_ne ENNReal.one_ne_top)
      (lintegral_mono fun _ => min_le_left ..)
  have hminInt := integrable_toReal_of_lintegral_ne_top hmin.aemeasurable hminFin
  -- The positive part of the signed density is the translated density minus the overlap.
  have hpos : H.indicator d =ᵐ[volume] fun x => (q x).toReal - (min (p x) (q x)).toReal := by
    filter_upwards [pdf_ae_lt_top p, pdf_ae_lt_top q] with x hpx hqx
    have hminReal : (min (p x) (q x)).toReal = min (p x).toReal (q x).toReal := by
      rcases le_total (p x) (q x) with h | h
      · rw [min_eq_left h, min_eq_left (ENNReal.toReal_mono hqx.ne h)]
      · rw [min_eq_right h, min_eq_right (ENNReal.toReal_mono hpx.ne h)]
    rw [hminReal]
    by_cases hx : x ∈ H
    · have hx' : (p x).toReal ≤ (q x).toReal := (sub_pos.mp hx).le
      rw [indicator_of_mem hx, min_eq_left hx']
    · have hx' : (q x).toReal ≤ (p x).toReal := sub_nonpos.mp (le_of_not_gt hx)
      rw [indicator_of_notMem hx, min_eq_right hx', sub_self]
  refine ⟨hH, ((integrable_real_density q).sub hminInt).congr hpos.symm, ?_⟩
  rw [integral_congr_ae hpos, integral_sub (integrable_real_density q) hminInt,
    integral_toReal q.measurable_density.aemeasurable (pdf_ae_lt_top q),
    show (∫⁻ x, q x) = 1 from q.unit_mass, ENNReal.toReal_one,
    integral_toReal hmin.aemeasurable (ae_lt_top hmin hminFin), tv_eq_one_sub_overlap]

private theorem integral_test_sub_le_tv (p q : PDF X) {φ : X → ℝ}
    (hφ : Measurable φ) (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Integrable φ p.law ∧ Integrable φ q.law ∧
    (∫ x, φ x ∂q.law) - (∫ x, φ x ∂p.law) ≤ TV p q := by
  let d := fun x => (q x).toReal - (p x).toReal
  let H := {x | 0 < d x}
  obtain ⟨hH, hposInt, _⟩ := tv_eq_integral_positive_set p q
  obtain ⟨hpInt, hqInt, htestInt, htest⟩ := integral_test_density_sub p q hφ hunit
  -- Testing a signed density by a function in [0,1] is bounded by testing its positive set.
  have hle : ∀ x, φ x * d x ≤ H.indicator d x := by
    intro x
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx]
      exact mul_le_of_le_one_left (le_of_lt hx) (hunit x).2
    · rw [indicator_of_notMem hx]
      exact mul_nonpos_of_nonneg_of_nonpos (hunit x).1 (le_of_not_gt hx)
  have hind : Measurable (H.indicator (1 : X → ℝ)) := measurable_const.indicator hH
  have hindUnit : ∀ x, H.indicator (1 : X → ℝ) x ∈ Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ H <;> simp [hx]
  have hevent := (integral_test_density_sub p q hind hindUnit).2.2.2
  have hm (a : PDF X) : (∫ x, H.indicator (1 : X → ℝ) x ∂a.law) = mass a.law H :=
    integral_indicator_one hH
  have hevent' : mass q.law H - mass p.law H = ∫ x, H.indicator d x := by
    rw [← hm q, ← hm p, hevent]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ H <;> simp [d, hx]
  refine ⟨hpInt, hqInt, ?_⟩
  rw [htest]
  calc
    (∫ x, φ x * d x) ≤ ∫ x, H.indicator d x := integral_mono htestInt hposInt hle
    _ = mass q.law H - mass p.law H := hevent'.symm
    _ ≤ TV p q := by
      simpa only [neg_sub] using (neg_le_abs (mass p.law H - mass q.law H)).trans
        (tv_event p q H hH)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]

private theorem exists_smooth_indicator_approx [FiniteDimensional ℝ X] {d : X → ℝ}
    (hd : Measurable d) (hdInt : Integrable d) {H : Set X} (hH : MeasurableSet H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (fun x => |φ x - H.indicator (1 : X → ℝ) x| * |d x|) ∧
      (∫ x, |φ x - H.indicator (1 : X → ℝ) x| * |d x|) < ε := by
  -- Use regularity for the finite measure with density |d|.
  let μ := (volume : Measure X).withDensity (fun x => ENNReal.ofReal |d x|)
  have hμMeas : Measurable (fun x => ENNReal.ofReal |d x|) := hd.abs.ennreal_ofReal
  have hμTop : ∀ᵐ x ∂(volume : Measure X), ENNReal.ofReal |d x| < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  let : IsFiniteMeasure μ := ⟨by
    rw [show μ = _ from rfl, withDensity_apply _ MeasurableSet.univ, restrict_univ]
    simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm d).mp hdInt.hasFiniteIntegral⟩
  have hhalf : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K, hKH, hK, hKclosed, hinner⟩ :=
    hH.exists_isCompact_isClosed_sdiff_lt (μ := μ) (measure_ne_top μ H) hhalf
  obtain ⟨O, hHO, hO, _, houter⟩ :=
    hH.exists_isOpen_sdiff_lt (μ := μ) (measure_ne_top μ H) hhalf
  have hgap : μ (O \ K) < ENNReal.ofReal ε := by
    have hsplit : O \ K = (O \ H) ∪ (H \ K) := by
      ext x
      have := @hHO x
      have := @hKH x
      simp only [Set.mem_sdiff, mem_union]
      tauto
    rw [hsplit]
    calc
      μ ((O \ H) ∪ (H \ K)) ≤ μ (O \ H) + μ (H \ K) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add houter hinner
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
        add_halves]
  -- Cut off inside a bounded open neighborhood of K contained in O.
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : X)).mp hK.isBounded
  obtain ⟨φ, hφ, hunit, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (hO.inter Metric.isOpen_ball) hKclosed
      (subset_inter (hKH.trans hHO) hR)
  have hφsupp : HasCompactSupport φ := by
    apply (isCompact_closedBall (0 : X) R).of_isClosed_subset isClosed_closure
    exact closure_minimal (hsupp ▸ (inter_subset_right.trans Metric.ball_subset_closedBall))
      Metric.isClosed_closedBall
  let e := fun x => |φ x - H.indicator (1 : X → ℝ) x|
  have heMeas : Measurable e :=
    (hφ.continuous.measurable.sub (measurable_const.indicator hH)).abs
  have heBound : ∀ x, e x ≤ (O \ K).indicator (1 : X → ℝ) x := by
    intro x
    have hφx := hunit (mem_range_self x)
    by_cases hx : x ∈ O \ K
    · rw [indicator_of_mem hx]
      by_cases hxH : x ∈ H
      · simpa [e, hxH, abs_of_nonpos (sub_nonpos.mpr hφx.2)] using hφx.1
      · simpa [e, hxH, abs_of_nonneg hφx.1] using hφx.2
    · rw [indicator_of_notMem hx]
      by_cases hxO : x ∈ O
      · have hxK : x ∈ K := by
          by_contra hxK
          exact hx ⟨hxO, hxK⟩
        simp [e, (hone x).mp hxK, hKH hxK]
      · have hxφ : φ x = 0 := by
          apply notMem_support.mp
          rw [hsupp]
          exact fun h => hxO h.1
        simp [e, hxφ, show x ∉ H from fun h => hxO (hHO h)]
  have heInt : Integrable e μ := Integrable.of_bound heMeas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (heBound x).trans (indicator_le_self' (fun _ _ => zero_le_one) x))
  refine ⟨φ, hφ, hφsupp, fun x => hunit (mem_range_self x), ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
      (integrable_withDensity_iff hμMeas hμTop).mp heInt
  · calc
      (∫ x, e x * |d x|) = ∫ x, e x ∂μ := by
        rw [show μ = _ from rfl, integral_withDensity_eq_integral_toReal_smul hμMeas hμTop _]
        simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, mul_comm]
      _ ≤ μ.real (O \ K) := by
        rw [← integral_indicator_one (hO.measurableSet.diff hK.measurableSet)]
        exact integral_mono heInt ((integrable_const _).indicator
          (hO.measurableSet.diff hK.measurableSet)) heBound
      _ < ε := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hε.le] using
          (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hgap

private theorem exists_smooth_test_near_tv [FiniteDimensional ℝ X] (p q : PDF X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ Integrable φ p.law ∧ Integrable φ q.law ∧
      TV p q - ε < (∫ x, φ x ∂q.law) - (∫ x, φ x ∂p.law) := by
  let d := fun x => (q x).toReal - (p x).toReal
  let H := {x | 0 < d x}
  obtain ⟨hH, hposInt, hTV⟩ := tv_eq_integral_positive_set p q
  have hd : Measurable d :=
    q.measurable_density.ennreal_toReal.sub p.measurable_density.ennreal_toReal
  obtain ⟨φ, hφ, hφsupp, hunit, herrInt, herr⟩ :=
    exists_smooth_indicator_approx hd ((integrable_real_density q).sub
      (integrable_real_density p)) hH hε
  obtain ⟨hpInt, hqInt, htestInt, htest⟩ :=
    integral_test_density_sub p q hφ.continuous.measurable hunit
  refine ⟨φ, hφ, hφsupp, hunit, hpInt, hqInt, ?_⟩
  -- The weighted approximation controls the difference between the two signed tests.
  have hle : ∀ x, H.indicator d x - φ x * d x ≤
      |φ x - H.indicator (1 : X → ℝ) x| * |d x| := by
    intro x
    have heq : H.indicator d x = H.indicator (1 : X → ℝ) x * d x := by
      by_cases hx : x ∈ H <;> simp [hx]
    rw [heq, ← sub_mul, abs_sub_comm (φ x), ← abs_mul]
    exact le_abs_self _
  have herrLe := integral_mono (hposInt.sub' htestInt) herrInt hle
  rw [integral_sub hposInt htestInt, ← hTV, ← htest] at herrLe
  linarith only [herr, herrLe]

variable [IsAddHaarMeasure (volume : Measure X)]

omit [NormedSpace ℝ X] in
private theorem integral_test_translate (p : PDF X) (w : X) {φ : X → ℝ}
    (hφ : Measurable φ) (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => φ (x + w)) p.law ∧ Integrable φ (translate p w).law ∧
      (∫ x, φ (x + w) ∂p.law) = ∫ x, φ x ∂(translate p w).law := by
  refine ⟨integrable_test (hφ.comp (measurable_id.add_const w)) (fun x => hunit (x + w)),
    integrable_test hφ hunit, ?_⟩
  -- Use the positive translate when the argument of the test is shifted forward.
  rw [PDF.law, PDF.law,
    integral_withDensity_eq_integral_toReal_smul p.measurable_density (pdf_ae_lt_top p) _,
    integral_withDensity_eq_integral_toReal_smul (translate p w).measurable_density
      (pdf_ae_lt_top (translate p w)) _]
  change (∫ x, (p x).toReal * φ (x + w)) = ∫ x, (p (x - w)).toReal * φ x
  simpa only [sub_add_cancel] using
    (integral_sub_right_eq_self (μ := volume) (fun x => (p x).toReal * φ (x + w)) w).symm

omit [IsAddHaarMeasure (volume : Measure X)] in
private theorem hasDerivAt_translated_test (p : PDF X) (w : X) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
    (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Integrable (fun x => (fderiv ℝ φ (x + u • w)) w) p.law ∧
      HasDerivAt (fun t : ℝ => ∫ x, φ (x + t • w) ∂p.law)
        (∫ x, (fderiv ℝ φ (x + u • w)) w ∂p.law) u := by
  have hD := (hφ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := w))
  obtain ⟨C, hC⟩ := (HasCompactSupport.fderiv_apply ℝ hcomp w).exists_bound_of_continuous hD
  have htest (t : ℝ) : Integrable (fun x => φ (x + t • w)) p.law :=
    integrable_test (hφ.continuous.measurable.comp (measurable_id.add_const _))
      (fun x => hunit (x + t • w))
  -- The same global derivative bound dominates every difference quotient locally in time.
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => φ (x + t • w)) (F' := fun t x => (fderiv ℝ φ (x + t • w)) w)
    (s := univ) (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun t => (htest t).aestronglyMeasurable) (htest u)
    ((hD.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x t _ => hC (x + t • w)) (integrable_const C) ?_
  exact ae_of_all _ fun x t _ => by
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    exact ((hφ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline

omit [IsAddHaarMeasure (volume : Measure X)] in
private theorem intervalIntegrable_translated_test_deriv (p : PDF X) (w : X) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => ∫ x, (fderiv ℝ φ (x + u • w)) w ∂p.law) volume 0 t := by
  have hD := (hφ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := w))
  obtain ⟨C, hC⟩ := (HasCompactSupport.fderiv_apply ℝ hcomp w).exists_bound_of_continuous hD
  have hJoint : Continuous (fun a : ℝ × X => (fderiv ℝ φ (a.2 + a.1 • w)) w) :=
    hD.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hMeas := hJoint.stronglyMeasurable.integral_prod_right' (ν := p.law)
  apply intervalIntegrable_iff.mpr
  refine IntegrableOn.of_bound measure_Ioc_lt_top hMeas.aestronglyMeasurable C ?_
  exact ae_of_all _ fun u => by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := p.law)
        (ae_of_all _ fun x => hC (x + u • w)))

/-- The smooth-test characterization in lem:translations, with the forward translation
identity. Compactly supported smooth tests with values in the unit
interval have integrable directional derivatives under the density law. -/
theorem translation_dual (p : PDF X) (hl : LC p) (v : Direction X) :
    A p hl v = sSup {r : ℝ | ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (fun x => (fderiv ℝ φ x) v.vec) p.law ∧
      r = ∫ x, (fderiv ℝ φ x) v.vec ∂p.law} := by
  let : FiniteDimensional ℝ X := v.chart.toLinearEquiv.symm.finiteDimensional
  let S := {r : ℝ | ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      Integrable (fun x => (fderiv ℝ φ x) v.vec) p.law ∧
      r = ∫ x, (fderiv ℝ φ x) v.vec ∂p.law}
  obtain ⟨_, hrate, _⟩ := A_spec p hl v
  have hlim := (tendsto_rightQuot_iff _ _).mp hrate
  change A p hl v = sSup S
  have hSnonempty : S.Nonempty := by
    refine ⟨0, fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · intro x
      exact ⟨le_rfl, zero_le_one⟩
    · simp
    · simp
  -- Differentiate the translated test at zero and take the right limit of the TV bound.
  have hSupper : ∀ r ∈ S, r ≤ A p hl v := by
    rintro r ⟨φ, hφ, hcomp, hunit, _, rfl⟩
    let F := fun t : ℝ => ∫ x, φ (x + t • v.vec) ∂p.law
    have hD : HasDerivAt F (∫ x, (fderiv ℝ φ x) v.vec ∂p.law) 0 := by
      simpa only [F, zero_smul, add_zero] using
        (hasDerivAt_translated_test p v.vec hφ hcomp hunit 0).2
    have hquot : Tendsto (fun t => (F t - F 0) / t) (𝓝[>] 0)
        (𝓝 (∫ x, (fderiv ℝ φ x) v.vec ∂p.law)) := by
      simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
        hD.tendsto_slope_zero_right
    refine le_of_tendsto_of_tendsto hquot hlim ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have htranslated := (integral_test_translate p (t • v.vec) hφ.continuous.measurable hunit).2.2
    have hbound : F t - F 0 ≤ U p v t := by
      simpa only [F, htranslated, zero_smul, add_zero, U] using
        (integral_test_sub_le_tv p (translate p (t • v.vec)) hφ.continuous.measurable hunit).2.2
    exact div_le_div_of_nonneg_right hbound ht.le
  have hSbdd : BddAbove S := ⟨A p hl v, hSupper⟩
  refine le_antisymm ?_ (csSup_le hSnonempty hSupper)
  -- Integrate the translated derivative, which itself tests the same law and direction.
  have htestBound (t : ℝ) (ht : 0 < t) (φ : X → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hcomp : HasCompactSupport φ) (hunit : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
      (∫ x, φ x ∂(translate p (t • v.vec)).law) - (∫ x, φ x ∂p.law) ≤
        t * sSup S := by
    let F := fun u : ℝ => ∫ x, φ (x + u • v.vec) ∂p.law
    let G := fun u : ℝ => ∫ x, (fderiv ℝ φ (x + u • v.vec)) v.vec ∂p.law
    have hderiv (u : ℝ) : HasDerivAt F (G u) u :=
      (hasDerivAt_translated_test p v.vec hφ hcomp hunit u).2
    have hG (u : ℝ) : G u ≤ sSup S := by
      let ψ := fun x => φ (x + u • v.vec)
      have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
      have hψcomp : HasCompactSupport ψ := hcomp.comp_homeomorph (Homeomorph.addRight (u • v.vec))
      have hψderiv : (fun x => (fderiv ℝ ψ x) v.vec) =
          fun x => (fderiv ℝ φ (x + u • v.vec)) v.vec := by
        funext x
        rw [show ψ = φ ∘ (fun y => y + u • v.vec) by rfl, fderiv_comp]
        · simp
        · exact hφ.differentiable (by simp) _
        · fun_prop
      apply le_csSup hSbdd
      exact ⟨ψ, hψ, hψcomp, fun x => hunit (x + u • v.vec),
        by rw [hψderiv]; exact (hasDerivAt_translated_test p v.vec hφ hcomp hunit u).1,
        by rw [hψderiv]⟩
    have hGInt : IntervalIntegrable G volume 0 t :=
      intervalIntegrable_translated_test_deriv p v.vec hφ hcomp t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hGInt
    have htranslated := (integral_test_translate p (t • v.vec) hφ.continuous.measurable hunit).2.2
    calc
      _ = F t - F 0 := by simp only [F, htranslated, zero_smul, add_zero]
      _ = ∫ u in (0 : ℝ)..t, G u := hFTC.symm
      _ ≤ ∫ _ in (0 : ℝ)..t, sSup S :=
        intervalIntegral.integral_mono_on ht.le hGInt (intervalIntegrable_const)
          (fun u _ => hG u)
      _ = t * sSup S := by simp
  -- Smooth cutoffs approximate the positive set of the translated density difference.
  have htv (t : ℝ) (ht : 0 < t) : U p v t ≤ t * sSup S := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨φ, hφ, hcomp, hunit, _, _, hnear⟩ :=
      exists_smooth_test_near_tv p (translate p (t • v.vec)) hε
    have hb := htestBound t ht φ hφ hcomp hunit
    change TV p (translate p (t • v.vec)) ≤ _
    linarith only [hnear, hb]
  -- Divide by positive time and use the right rate with its original witness.
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  exact (div_le_iff₀ ht).2 (by rw [mul_comm]; exact htv t ht)

end VarianceBound
