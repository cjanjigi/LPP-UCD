module

public import Mathlib.MeasureTheory.Integral.Marginal
public import VarianceBound.Common.Local
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Separation.CompletelyRegular
import VarianceBound.Core.LatticeArithmetic
import VarianceBound.Core.LocalKernel

@[expose] public section

open MeasureTheory Measure Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

private theorem density_mul_le_of_equal_sum (hf : LogConcaveDensity f) {a b c d : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hsum : c + d = a + b) :
    ENNReal.ofReal (f a) * ENNReal.ofReal (f b) ≤
      ENNReal.ofReal (f c) * ENNReal.ofReal (f d) := by
  -- Handle zero endpoint density before using the logarithm on the positive support.
  rcases le_or_gt (f a) 0 with ha | ha
  · rw [ENNReal.ofReal_eq_zero.mpr ha, zero_mul]
    exact zero_le
  rcases le_or_gt (f b) 0 with hb | hb
  · rw [ENNReal.ofReal_eq_zero.mpr hb, mul_zero]
    exact zero_le
  rcases eq_or_lt_of_le (hac.trans hcb) with rfl | hab
  · have hc := le_antisymm hcb hac
    have hd : d = a := by linarith only [hsum, hc]
    rw [hc, hd]
  -- The two inner increments interpolate the endpoints with complementary weights.
  let t := (c - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hac) hba.le
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr
    ((div_le_one hba).2 (sub_le_sub_right hcb a))
  have hweight : 1 - t + t = 1 := sub_add_cancel _ _
  have hweight' : t + (1 - t) = 1 := by rw [add_comm, hweight]
  have hmul : t * (b - a) = c - a := div_mul_cancel₀ _ hba.ne'
  have hc : (1 - t) * a + t * b = c := by nlinarith only [hmul]
  have hd : t * a + (1 - t) * b = d := by nlinarith only [hmul, hsum]
  obtain ⟨hconv, hlog⟩ := (lc_log hf.2.1).mp (local_site_lc hf)
  have hcpos : 0 < f c := by
    simpa only [smul_eq_mul, hc, mem_ofPred_eq] using hconv ha hb ht' ht hweight
  have hdpos : 0 < f d := by
    simpa only [smul_eq_mul, hd, mem_ofPred_eq] using hconv ha hb ht ht' hweight'
  have hlogc := hlog.2 ha hb ht' ht hweight
  have hlogd := hlog.2 ha hb ht ht' hweight'
  simp only [smul_eq_mul, hc, hd, Function.comp_apply] at hlogc hlogd
  have hlogs : Real.log (f a) + Real.log (f b) ≤ Real.log (f c) + Real.log (f d) := by
    linarith only [hlogc, hlogd]
  -- Return from the log comparison to a product of density factors.
  have hprod : f a * f b ≤ f c * f d := by
    apply (Real.log_le_log_iff (mul_pos ha hb) (mul_pos hcpos hdpos)).mp
    rw [Real.log_mul ha.ne' hb.ne', Real.log_mul hcpos.ne' hdpos.ne']
    exact hlogs
  rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hcpos.le]
  exact ENNReal.ofReal_le_ofReal hprod

private theorem density_height_factor_mtp (hf : LogConcaveDensity f) {ι : Type*}
    (i j : ι) (x y : ι → ℝ) :
    ENNReal.ofReal (f (x j - x i)) * ENNReal.ofReal (f (y j - y i)) ≤
      ENNReal.ofReal (f ((x ⊓ y) j - (x ⊓ y) i)) *
        ENNReal.ofReal (f ((x ⊔ y) j - (x ⊔ y) i)) := by
  change _ ≤ ENNReal.ofReal (f (min (x j) (y j) - min (x i) (y i))) *
    ENNReal.ofReal (f (max (x j) (y j) - max (x i) (y i)))
  -- Ordered pairs give equality. Crossed pairs place the original increments at the extremes.
  rcases le_total (x i) (y i) with hi | hi <;> rcases le_total (x j) (y j) with hj | hj
  · rw [min_eq_left hi, min_eq_left hj, max_eq_right hi, max_eq_right hj]
  · rw [min_eq_left hi, min_eq_right hj, max_eq_right hi, max_eq_left hj, mul_comm
      (ENNReal.ofReal (f (x j - x i)))]
    exact density_mul_le_of_equal_sum hf (sub_le_sub_left hi _) (sub_le_sub_right hj _) (by ring)
  · rw [min_eq_right hi, min_eq_left hj, max_eq_left hi, max_eq_right hj]
    exact density_mul_le_of_equal_sum hf (sub_le_sub_left hi _) (sub_le_sub_right hj _) (by ring)
  · rw [min_eq_right hi, min_eq_right hj, max_eq_left hi, max_eq_left hj, mul_comm
      (ENNReal.ofReal (f (x j - x i)))]

private theorem gap_height_factor_mtp {ι : Type*} (i j : ι) (c : ℝ) (x y : ι → ℝ) :
    (if c < x j - x i then 1 else 0 : ℝ≥0∞) * (if c < y j - y i then 1 else 0) ≤
      (if c < (x ⊓ y) j - (x ⊓ y) i then 1 else 0) *
        (if c < (x ⊔ y) j - (x ⊔ y) i then 1 else 0) := by
  rcases le_or_gt (x j - x i) c with hx | hx
  · simp only [ite_eq_right hx.not_gt, zero_mul, zero_le]
  rcases le_or_gt (y j - y i) c with hy | hy
  · simp only [ite_eq_right hy.not_gt, mul_zero, zero_le]
  -- For the meet use the input attaining the smaller right height.
  have hmeet : c < (x ⊓ y) j - (x ⊓ y) i := by
    change c < min (x j) (y j) - min (x i) (y i)
    rw [lt_sub_iff_add_lt, lt_min_iff]
    exact ⟨by linarith only [min_le_left (x i) (y i), hx],
      by linarith only [min_le_right (x i) (y i), hy]⟩
  -- For the join use the input attaining the larger left height.
  have hjoin : c < (x ⊔ y) j - (x ⊔ y) i := by
    change c < max (x j) (y j) - max (x i) (y i)
    rcases le_total (x i) (y i) with hi | hi
    · rw [max_eq_right hi]
      exact hy.trans_le (sub_le_sub_right (le_max_right _ _) _)
    · rw [max_eq_left hi]
      exact hx.trans_le (sub_le_sub_right (le_max_left _ _) _)
  simp only [ite_eq_left hx, ite_eq_left hy, ite_eq_left hmeet, ite_eq_left hjoin, le_refl]

private theorem height_kernel_mtp (D : LocalBlock π) (hf : Normalized f) (e : Ext D)
    (x y : Fin (D.length + 1) → ℝ) :
    K f D e x * K f D e y ≤ K f D e (x ⊓ y) * K f D e (x ⊔ y) := by
  -- Apply the lattice inequality to each factor of the height kernel.
  let p (h : Fin (D.length + 1) → ℝ) :=
    ∏ i : Fin D.length, ENNReal.ofReal (f (h i.succ - h i.castSucc))
  let r (h : Fin (D.length + 1) → ℝ) :=
    ∏ g ∈ D.localExcursions,
      (if D.threshold e g < h (D.right g) - h (D.left g) then 1 else 0 : ℝ≥0∞)
  simp only [height_kernel D hf]
  change (p x * r x) * (p y * r y) ≤ (p (x ⊓ y) * r (x ⊓ y)) * (p (x ⊔ y) * r (x ⊔ y))
  have hp : p x * p y ≤ p (x ⊓ y) * p (x ⊔ y) := by
    simp only [p, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => density_height_factor_mtp hf.1.1 i.castSucc i.succ x y
  have hr : r x * r y ≤ r (x ⊓ y) * r (x ⊔ y) := by
    simp only [r, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun g _ =>
      gap_height_factor_mtp (D.left g) (D.right g) (D.threshold e g) x y
  rw [mul_mul_mul_comm (p x), mul_mul_mul_comm (p (x ⊓ y))]
  exact mul_le_mul' hp hr

private theorem measurable_height_kernel (D : LocalBlock π) (hf : Normalized f) (e : Ext D) :
    Measurable (K f D e) := by
  change Measurable (fun h => K f D e h)
  simp_rw [height_kernel D hf]
  apply Measurable.mul
  · exact Finset.measurable_prod _ fun i _ =>
      hf.1.1.1.ennreal_ofReal.comp ((measurable_pi_apply i.succ).sub (measurable_pi_apply i.castSucc))
  · exact Finset.measurable_prod _ fun g _ =>
      Measurable.ite (measurableSet_lt measurable_const
        ((measurable_pi_apply (D.right g)).sub (measurable_pi_apply (D.left g))))
        measurable_const measurable_const

private theorem ennreal_mtp_pair_sum (A B C D : ℝ≥0∞)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤) (hD : D ≠ ⊤)
    (hAC : A ≤ C) (hBC : B ≤ C) (hprod : A * B ≤ C * D) :
    A + B ≤ C + D := by
  -- All four products are finite, so the real arithmetic lemma applies.
  have hreal : A.toReal * B.toReal ≤ C.toReal * D.toReal := by
    simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top hC hD) hprod
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hA, hB⟩)
    (ENNReal.add_ne_top.mpr ⟨hC, hD⟩)).mp
  rw [ENNReal.toReal_add hA hB, ENNReal.toReal_add hC hD]
  exact VarianceBound.mtp_pair_sum _ _ _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (ENNReal.toReal_mono hC hAC) (ENNReal.toReal_mono hC hBC) hreal

private theorem lintegral_prod_triangle (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(volume : Measure ℝ).prod volume) =
      ∫⁻ z in {z : ℝ × ℝ | z.1 < z.2}, F z + F z.swap ∂(volume : Measure ℝ).prod volume := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let H : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hH : MeasurableSet H := measurableSet_lt measurable_fst measurable_snd
  -- The diagonal has null vertical sections under Lebesgue measure.
  have hdiag : ∀ᵐ z ∂μ, z.1 ≠ z.2 := by
    apply (ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    refine ae_of_all _ fun t => ?_
    rw [ae_iff]
    have heq : {u : ℝ | ¬ t ≠ u} = {t} := by
      ext u
      simp [eq_comm]
    change (volume : Measure ℝ) {u | ¬ t ≠ u} = 0
    rw [heq, measure_singleton]
  -- Reflect the complementary triangle by swapping the two integration variables.
  have hswap : (∫⁻ z in Hᶜ, F z ∂μ) = ∫⁻ z in H, F z.swap ∂μ := by
    rw [← lintegral_indicator hH.compl, ← lintegral_indicator hH]
    calc
      _ = ∫⁻ z, (Hᶜ.indicator F) z.swap ∂μ := (lintegral_prod_swap _).symm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hdiag] with z hz
        change (Hᶜ.indicator F) z.swap = H.indicator (fun w => F w.swap) z
        by_cases h : z.1 < z.2
        · have hn : z.swap ∈ Hᶜ := not_lt_of_ge h.le
          rw [indicator_of_mem hn, indicator_of_mem (show z ∈ H from h)]
        · have hn : z.swap ∉ Hᶜ := not_not_intro (lt_of_le_of_ne (le_of_not_gt h) hz.symm)
          rw [indicator_of_notMem hn, indicator_of_notMem (show z ∉ H from h)]
  change (∫⁻ z, F z ∂μ) = ∫⁻ z in H, F z + F z.swap ∂μ
  rw [lintegral_add_left hF, ← hswap, lintegral_add_compl F hH]

private theorem update_lattice {ι : Type*} [DecidableEq ι] (i : ι) (x y : ι → ℝ)
    (t u : ℝ) (htu : t ≤ u) :
    (Function.update x i t ⊓ Function.update y i u) = Function.update (x ⊓ y) i t ∧
      (Function.update x i t ⊔ Function.update y i u) = Function.update (x ⊔ y) i u := by
  constructor <;> ext j
  · by_cases hj : j = i
    · subst j
      simp only [Pi.inf_apply, Function.update_self, inf_eq_left.mpr htu]
    · simp only [Pi.inf_apply, Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst j
      simp only [Pi.sup_apply, Function.update_self, sup_eq_right.mpr htu]
    · simp only [Pi.sup_apply, Function.update_of_ne hj]

private theorem height_section_pair_le {ι : Type*} [DecidableEq ι] (i : ι)
    (q : (ι → ℝ) → ℝ≥0∞) (hfin : ∀ x, q x ≠ ⊤)
    (hmtp : ∀ x y, q x * q y ≤ q (x ⊓ y) * q (x ⊔ y))
    (x y : ι → ℝ) (t u : ℝ) (htu : t ≤ u) :
    q (Function.update x i t) * q (Function.update y i u) +
        q (Function.update x i u) * q (Function.update y i t) ≤
      q (Function.update (x ⊓ y) i t) * q (Function.update (x ⊔ y) i u) +
        q (Function.update (x ⊓ y) i u) * q (Function.update (x ⊔ y) i t) := by
  let X := q ∘ Function.update x i
  let Y := q ∘ Function.update y i
  let L := q ∘ Function.update (x ⊓ y) i
  let U := q ∘ Function.update (x ⊔ y) i
  -- The two crossed-height comparisons bound A and B by C.
  have horder (x y : ι → ℝ) (t u : ℝ) (h : t ≤ u) :
      q (Function.update x i t) * q (Function.update y i u) ≤
        q (Function.update (x ⊓ y) i t) * q (Function.update (x ⊔ y) i u) := by
    obtain ⟨hmin, hmax⟩ := update_lattice i x y t u h
    simpa only [hmin, hmax] using hmtp (Function.update x i t) (Function.update y i u)
  have hAC : X t * Y u ≤ L t * U u := horder x y t u htu
  have hBC : X u * Y t ≤ L t * U u := by
    simpa only [X, Y, L, U, Function.comp_apply, inf_comm y x, sup_comm y x,
      mul_comm (q (Function.update y i t))] using horder y x t u htu
  -- Multiplying the two fixed-height comparisons bounds AB by CD'.
  have hprod : (X t * Y u) * (X u * Y t) ≤ (L t * U u) * (L u * U t) := calc
    _ = (X t * Y t) * (X u * Y u) := by ac_rfl
    _ ≤ (L t * U t) * (L u * U u) :=
      mul_le_mul' (horder x y t t le_rfl) (horder x y u u le_rfl)
    _ = _ := by ac_rfl
  exact ennreal_mtp_pair_sum _ _ _ _
    (ENNReal.mul_ne_top (hfin _) (hfin _)) (ENNReal.mul_ne_top (hfin _) (hfin _))
    (ENNReal.mul_ne_top (hfin _) (hfin _)) (ENNReal.mul_ne_top (hfin _) (hfin _))
    hAC hBC hprod

private theorem lintegral_height_mtp {ι : Type*} [DecidableEq ι] (i : ι)
    (q : (ι → ℝ) → ℝ≥0∞) (hq : Measurable q) (hfin : ∀ x, q x ≠ ⊤)
    (hmtp : ∀ x y, q x * q y ≤ q (x ⊓ y) * q (x ⊔ y)) (x y : ι → ℝ) :
    (∫⁻ t : ℝ, q (Function.update x i t)) * (∫⁻ u : ℝ, q (Function.update y i u)) ≤
      (∫⁻ t : ℝ, q (Function.update (x ⊓ y) i t)) *
        (∫⁻ u : ℝ, q (Function.update (x ⊔ y) i u)) := by
  have hm (z : ι → ℝ) : Measurable (fun t => q (Function.update z i t)) :=
    hq.comp (measurable_update z)
  have hprod (a b : ι → ℝ) :
      Measurable (fun z : ℝ × ℝ => q (Function.update a i z.1) * q (Function.update b i z.2)) :=
    ((hm a).comp measurable_fst).mul ((hm b).comp measurable_snd)
  -- Tonelli makes each product a double integral. Fold both onto the same triangle.
  rw [← lintegral_prod_mul (μ := volume) (ν := volume) (hm x).aemeasurable (hm y).aemeasurable,
    ← lintegral_prod_mul (μ := volume) (ν := volume)
      (hm (x ⊓ y)).aemeasurable (hm (x ⊔ y)).aemeasurable,
    lintegral_prod_triangle _ (hprod x y), lintegral_prod_triangle _ (hprod (x ⊓ y) (x ⊔ y))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_lt
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) measurable_snd)] with z hz
  exact height_section_pair_le i q hfin hmtp x y z.1 z.2 (show z.1 < z.2 from hz).le

/-- The lattice inequality in `eq:mtp` holds after integrating out any subset of
internal heights of the same local kernel. The resulting marginal is finite everywhere. -/
theorem kernel_mtp_marginal (D : LocalBlock π) (hf : Normalized f) :
    ∀ e (S : Finset (Fin (D.length + 1))),
      S ⊆ D.internalHeights →
      let p := lmarginal (fun _ => (volume : Measure ℝ)) S (K f D e)
      (∀ h, p h < ⊤) ∧ ∀ x y, p x * p y ≤ p (x ⊓ y) * p (x ⊔ y) := by
  classical
  intro e S hS
  have hfin (T : Finset (Fin (D.length + 1))) (hT : T ⊆ D.internalHeights) (h) :
      lmarginal (fun _ => (volume : Measure ℝ)) T (K f D e) h < ⊤ :=
    (height_partial_bound hf D e T hT h).trans_lt ENNReal.one_lt_top
  refine ⟨hfin S hS, ?_⟩
  -- Start from the product kernel and integrate one internal height at a time.
  induction S using Finset.induction_on with
  | empty =>
    simpa only [lmarginal_empty] using height_kernel_mtp D hf e
  | insert i S hi ih =>
    have hsub : S ⊆ D.internalHeights := (Finset.subset_insert i S).trans hS
    intro x y
    have hK := measurable_height_kernel D hf e
    simp only [lmarginal_insert _ hK hi]
    exact lintegral_height_mtp i _ (hK.lmarginal (fun _ => (volume : Measure ℝ)))
      (fun h => (hfin S hsub h).ne) (ih hsub) x y

end

end VarianceBound.Fluctuation
