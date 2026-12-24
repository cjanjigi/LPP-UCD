module

public import VarianceBound.Common.PlanDefs
public import VarianceBound.Core.DyadicGeometry
public import VarianceBound.Core.Pressure
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import VarianceBound.Core.FiberRatio
import VarianceBound.Core.PressureAux

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

private theorem ac_of_log_lipschitz {g : ℝ → ℝ} {a b : ℝ}
    (hpos : ∀ x ∈ uIcc a b, 0 < g x)
    (hac : AbsolutelyContinuousOnInterval (Real.log ∘ g) a b) :
    AbsolutelyContinuousOnInterval g a b := by
  let L := Real.log ∘ g
  have hcompact : IsCompact (L '' uIcc a b) := isCompact_uIcc.image_of_continuousOn hac.continuousOn
  let J := Icc (sInf (L '' uIcc a b)) (sSup (L '' uIcc a b))
  obtain ⟨C, hC⟩ := (Real.contDiff_exp.contDiffOn (s := J)).exists_lipschitzOnWith
    (n := 1) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo L (uIcc a b) J := by
    intro x hx
    have hm : L x ∈ L '' uIcc a b := ⟨x, hx, rfl⟩
    exact ⟨csInf_le hcompact.bddBelow hm, le_csSup hcompact.bddAbove hm⟩
  exact (hC.comp_absolutelyContinuousOnInterval hmaps hac).congr
    (fun x hx => Real.exp_log (hpos x hx))

private theorem lintegral_pos_neg_deriv_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval g a b)
    (hbound : ∀ x ∈ Icc a b, g x ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ ⦃x y z⦄, x ≤ z → z ≤ y → min (g x) (g y) ≤ g z) :
    (∫⁻ s in Icc a b, ENNReal.ofReal (max 0 (-deriv g s))) ≤ 1 := by
  -- A compact interval splits into the increasing and decreasing parts of the kernel.
  have hc : ContinuousOn g (Icc a b) := uIcc_of_le hab ▸ hac.continuousOn
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hc
  have hup : MonotoneOn g (Icc a v) := by
    intro x hx y hy hxy
    rw [← min_eq_left (hmax (show x ∈ Icc a b from ⟨hx.1, hx.2.trans hv.2⟩))]
    exact hmin hxy hy.2
  have hdown : AntitoneOn g (Icc v b) := by
    intro x hx y hy hxy
    rw [← min_eq_right (hmax (show y ∈ Icc a b from ⟨hv.1.trans hy.1, hy.2⟩))]
    exact hmin hx.1 hxy
  have hl : (∫⁻ s in Icc a v, ENNReal.ofReal (max 0 (-deriv g s))) = 0 := by
    rw [← lintegral_zero (μ := volume.restrict (Icc a v))]
    apply lintegral_congr_ae
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hs := hup.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hs
    simp [max_eq_left (neg_nonpos.mpr hs)]
  have hr : (∫⁻ s in Icc v b, ENNReal.ofReal (max 0 (-deriv g s))) =
      ENNReal.ofReal (g v - g b) := by
    have ha : AbsolutelyContinuousOnInterval g v b := by
      apply hac.mono
      rw [uIcc_of_le hv.2, uIcc_of_le hab]
      exact Icc_subset_Icc_left hv.1
    have hs : ∀ᵐ x ∂volume.restrict (Icc v b), 0 ≤ -deriv g x := by
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hh := hdown.derivWithin_nonpos (x := x)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at hh
      exact neg_nonneg.mpr hh
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hv.2).mp ha.intervalIntegrable_deriv
    calc
      _ = ∫⁻ s in Icc v b, ENNReal.ofReal (-deriv g s) := by
        apply lintegral_congr_ae
        exact hs.mono fun _ hx => by simp only [max_eq_right hx]
      _ = _ := by
        have he := ofReal_integral_eq_lintegral_ofReal
          (f := fun x => -deriv g x) hi.neg hs
        rw [← he, integral_neg,
          ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hv.2,
          ha.integral_deriv_eq_sub, neg_sub]
  rw [← Icc_union_Icc_eq_Icc hv.1 hv.2]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [hl, hr, zero_add, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ (hbound b (right_mem_Icc.mpr hab)).1 |>.trans
    (hbound v hv).2)

private theorem lintegral_open_interval_le {J : Set ℝ} (hJ : IsOpen J)
    (F : ℝ → ℝ≥0∞) (hF : ∀ a b : J, a ≤ b → (∫⁻ s in Icc a.val b.val, F s) ≤ 1) :
    (∫⁻ s in J, F s) ≤ 1 := by
  -- Exhaust the open interval by compact sets contained in closed subintervals.
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let K := CompactExhaustion.choice J
  let C (j : ℕ) : Set ℝ := Subtype.val '' K j
  have hC (j : ℕ) : IsCompact (C j) := (K.isCompact j).image continuous_subtypeVal
  have hCJ (j : ℕ) : C j ⊆ J := by rintro _ ⟨s, _, rfl⟩; exact s.property
  have hcover : (⋃ j, C j) = J := by
    rw [← image_iUnion, K.iUnion_eq, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
  have hdir : Directed (· ⊆ ·) C := fun j l =>
    ⟨max j l, image_mono (K.subset (le_max_left _ _)), image_mono (K.subset (le_max_right _ _))⟩
  rw [← hcover, setLIntegral_iUnion_of_directed F hdir]
  refine iSup_le fun j => ?_
  by_cases hne : (C j).Nonempty
  · let a : J := ⟨sInf (C j), hCJ j ((hC j).sInf_mem hne)⟩
    let b : J := ⟨sSup (C j), hCJ j ((hC j).sSup_mem hne)⟩
    have hsub : C j ⊆ Icc a.val b.val := fun _ hs =>
      ⟨csInf_le (hC j).bddBelow hs, le_csSup (hC j).bddAbove hs⟩
    have hab : a ≤ b := by obtain ⟨s, hs⟩ := hne; exact (hsub hs).1.trans (hsub hs).2
    exact (lintegral_mono_set hsub).trans (hF a b hab)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private theorem lintegral_kernel_pressure_compact (hf : Normalized f)
    (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (F : ℝ → ℝ≥0∞),
      (∀ s : Sums f D e, F s.val = ENNReal.ofReal (max 0 (ψ hf D e s) * k f D e s.val)) →
      ∀ a b : Sums f D e, a ≤ b → (∫⁻ s in Icc a.val b.val, F s) ≤ 1 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  change ∀ (F : ℝ → ℝ≥0∞), _ → _
  intro F hF a b hab
  let g := k f D e
  let J := {s | 0 < g s}
  have hJ : IsOpen J := isOpen_positive_local_sum hf D e
  have hab' : a.val ≤ b.val := hab
  have hlog := concave_log_local_sum hf D e
  have hbounds := ((local_kernel D hf).2 e).2.1
  obtain ⟨hac, hae⟩ := (pressure_ac hf D).2 e a b hab
  have hpos := hlog.1.ordConnected.out a.property b.property
  have hc : AbsolutelyContinuousOnInterval g a.val b.val :=
    ac_of_log_lipschitz (fun x hx => hpos (uIcc_of_le hab' ▸ hx)) hac
  calc
    _ = ∫⁻ s in Icc a.val b.val, ENNReal.ofReal (max 0 (-deriv g s)) := by
      apply lintegral_congr_ae
      filter_upwards [hae] with s ⟨hs, hd⟩
      have he : (fun x => Real.exp ((Real.log ∘ g) x)) =ᶠ[𝓝 s] g :=
        (show ∀ᶠ x in 𝓝 s, x ∈ J from hJ.mem_nhds hs).mono fun x hx => Real.exp_log hx
      have hd' := hd.exp.congr_of_eventuallyEq he.symm
      rw [Function.comp_apply, Real.exp_log hs] at hd'
      rw [hF ⟨s, hs⟩, hd'.deriv]
      congr 1
      change max 0 (ψ hf D e ⟨s, hs⟩) * g s = _
      rw [max_mul_of_nonneg _ _ hs.le, zero_mul]
      congr 1
      ring
    _ ≤ 1 := lintegral_pos_neg_deriv_le hab' hc (fun s _ => hbounds s) (by
      intro x y z hxz hzy
      by_contra! hz
      have hconv := lc_levels ((local_kernel D hf).2 e).1 (ENNReal.ofReal (g z))
      have hh {s} (hs : g z < g s) : ENNReal.ofReal (g z) < ENNReal.ofReal (g s) :=
        (ENNReal.ofReal_lt_ofReal_iff (hs.trans_le' (hbounds z).1)).mpr hs
      have hz' : ENNReal.ofReal (g z) < ENNReal.ofReal (g z) := hconv.ordConnected.out
        (hh (hz.trans_le (min_le_left _ _))) (hh (hz.trans_le (min_le_right _ _))) ⟨hxz, hzy⟩
      exact (lt_irrefl _) hz')

private theorem measurable_pressure_on_sums (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (ψ hf D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let lift (s : Sums f D e) : {z : Ext D × ℝ // 0 < k f D z.1 z.2} :=
    ⟨(e, s.val), s.property⟩
  have hpair : Measurable (fun s : Sums f D e => (e, s.val)) :=
    measurable_const.prodMk measurable_subtypeVal
  have hlift : Measurable lift :=
    hpair.subtype_mk (p := fun z : Ext D × ℝ => 0 < k f D z.1 z.2) (h := fun s => s.property)
  let ψjoint (z : {z : Ext D × ℝ // 0 < k f D z.1 z.2}) :=
    ψ hf D z.val.1 ⟨z.val.2, z.property⟩
  have hm : Measurable ψjoint := (pressure_ac hf D).1
  change Measurable (ψjoint ∘ lift)
  exact hm.comp hlift

private theorem integrable_subtype_of_nonneg {J : Set ℝ} (hJ : MeasurableSet J)
    (F : J → ℝ) (hF : Measurable F) (hnon : ∀ s, 0 ≤ F s) (H : ℝ → ℝ≥0∞)
    (heq : ∀ s : J, H s.val = ENNReal.ofReal (F s))
    (hH : (∫⁻ s in J, H s) < ⊤) :
    Integrable F ((volume : Measure ℝ).comap Subtype.val) := by
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  rw [← lintegral_subtype_comap hJ] at hH
  exact lt_of_eq_of_lt (lintegral_congr fun s =>
    (Real.eNorm_of_nonneg (hnon s)).trans (heq s).symm) hH

private theorem integrable_positive_pressure_of_compact {g : ℝ → ℝ}
    (hg : Measurable g) (hJ : IsOpen {s | 0 < g s})
    (p : {s | 0 < g s} → ℝ) (hp : Measurable p)
    (hCompact : ∀ H : ℝ → ℝ≥0∞,
      (∀ s : {s | 0 < g s}, H s.val = ENNReal.ofReal (max 0 (p s) * g s.val)) →
      ∀ a b : {s | 0 < g s}, a ≤ b → (∫⁻ s in Icc a.val b.val, H s) ≤ 1) :
    Integrable (fun s : {s | 0 < g s} => max 0 (p s) * g s.val)
      ((volume : Measure ℝ).comap Subtype.val) := by
  let J := {s | 0 < g s}
  let F (s : J) := max 0 (p s) * g s.val
  have hF : Measurable F := (measurable_const.max hp).mul (hg.comp measurable_subtypeVal)
  have hnon (s : J) : 0 ≤ F s := mul_nonneg (le_max_left _ _) s.property.le
  let H : ℝ → ℝ≥0∞ := fun s => if hs : s ∈ J then ENNReal.ofReal (F ⟨s, hs⟩) else 0
  have hH (s : J) : H s.val = ENNReal.ofReal (F s) := dite_eq_left s.property
  exact integrable_subtype_of_nonneg hJ.measurableSet F hF hnon H hH
    ((lintegral_open_interval_le hJ H (hCompact H hH)).trans_lt ENNReal.one_lt_top)

/-- The positive kernel pressure is integrable for `eq:positive`.
The corresponding absolute-pressure estimate is the private `lintegral_pressure_sum_le`
(`VarianceBound/Core/Pressure.lean:241`), which uses the private compact-interval bound
`lintegral_local_sum_deriv_le` (`VarianceBound/Core/Pressure.lean:179`). -/
private theorem integrable_positive_kernel_pressure (hf : Normalized f)
    (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Integrable (fun s : Sums f D e => max 0 (ψ hf D e s) * k f D e s.val)
      (sumVolume f D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hJoint : Measurable (fun z : Ext D × ℝ => k f D z.1 z.2) := (local_kernel D hf).1
  have hSection := hJoint.comp (measurable_prodMk_left (β := ℝ) (x := e))
  change Measurable (fun s : ℝ => k f D e s) at hSection
  let g : ℝ → ℝ := k f D e
  have hg : Measurable g := hSection
  have hJ : IsOpen {s | 0 < g s} := isOpen_positive_local_sum hf D e
  have hψ : Measurable (ψ hf D e) := measurable_pressure_on_sums hf D e
  have hi := integrable_positive_pressure_of_compact (g := g) hg hJ (ψ hf D e) hψ
    (lintegral_kernel_pressure_compact hf D e)
  exact hi

private theorem positive_sum_lt_upper (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ s : Sums f D e, (s.val : EReal) < upperSum f D e := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro s
  have hj : ∀ᶠ v in 𝓝[>] s.val, 0 < k f D e v :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_positive_local_sum hf D e).mem_nhds s.property)
  have htail : ∀ᶠ v in 𝓝[>] s.val, 0 < k f D e v ∧ s.val < v :=
    hj.and self_mem_nhdsWithin
  obtain ⟨v, hv, hsv⟩ := htail.exists
  exact (EReal.coe_lt_coe_iff.mpr hsv).trans_le (le_sSup ⟨v, hv, rfl⟩)

private theorem upper_sum_small (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (s : Sums f D e) {ε : ℝ}, 0 < ε →
      ∃ u : Sums f D e, s < u ∧ k f D e u.val < ε := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro s ε hε
  have hs := positive_sum_lt_upper hf D e s
  have hlim := ((pressure_kernel hf D) e).2 ⟨s⟩ |>.2
  have hsmall := hlim.eventually (eventually_lt_nhds hε)
  obtain ⟨A, hA, hsub⟩ := Filter.mem_comap.mp hsmall
  obtain ⟨w, hw, hwA⟩ := (nhdsLT_basis_of_exists_lt ⟨_, hs⟩).mem_iff.mp hA
  have hlt : max w (s.val : EReal) < upperSum f D e := max_lt hw hs
  obtain ⟨_, ⟨u, hu, rfl⟩, hwu⟩ := lt_sSup_iff.mp hlt
  let z : Sums f D e := ⟨u, hu⟩
  exact ⟨z, EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hwu),
    hsub (hwA ⟨(le_max_left _ _).trans_lt hwu, positive_sum_lt_upper hf D e z⟩)⟩

private theorem neg_deriv_integral_le {g K F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hK : ∀ x ∈ Icc a b, 0 < K x)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hq : MonotoneOn (fun x => g x / K x) (Icc a b))
    (hder : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ ψ : ℝ,
      HasDerivAt K (-ψ * K x) x ∧ ψ * g x ≤ F x)
    (hF : IntegrableOn F (Icc a b)) :
    g a - g b ≤ ∫ x in Icc a b, F x := by
  have hrel : ∀ᵐ x ∂volume.restrict (Icc a b), -deriv g x ≤ F x := by
    have hgd := hg.ae_differentiableAt
    rw [uIcc_of_le hab] at hgd
    have hgd := (ae_restrict_iff' measurableSet_Icc).mpr hgd
    rw [← restrict_Ioo_eq_restrict_Icc] at hgd hder ⊢
    filter_upwards [hgd, hder, ae_restrict_mem measurableSet_Ioo] with x hx ⟨ψ, hK', hψ⟩ hxI
    have hpos := hK x ⟨hxI.1.le, hxI.2.le⟩
    have hr := hq.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hxI.1 hxI.2),
      (hx.hasDerivAt.fun_div hK' hpos.ne').deriv] at hr
    have hr' : 0 ≤ deriv g x * K x - g x * (-ψ * K x) :=
      le_of_not_gt fun hn => (div_neg_of_neg_of_pos hn (sq_pos_of_ne_zero hpos.ne')).not_ge hr
    exact (show -deriv g x ≤ ψ * g x by
      apply le_of_mul_le_mul_right _ hpos
      nlinarith only [hr']).trans hψ
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg.intervalIntegrable_deriv
  have hFTC : (∫ x in a..b, deriv g x) = g b - g a := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) a b :=
      (LipschitzWith.const 1).lipschitzOnWith.absolutelyContinuousOnInterval
    simpa only [one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero, sub_zero] using
      hconst.integral_mul_deriv_eq_deriv_mul hg
  calc
    g a - g b = ∫ x in Icc a b, -deriv g x := by
      rw [integral_neg, ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab,
        hFTC, neg_sub]
    _ ≤ _ := integral_mono_ae hi.neg hF hrel

private theorem positive_peak_on_kernel (hf : Normalized f) (D : LocalBlock π)
    (e : Ext D) (φ : ℝ → ℝ) (hnn : ∀ s, 0 ≤ φ s) (hm : Measurable φ)
    (hlog : ConcaveOn ℝ {s | 0 < φ s} (Real.log ∘ φ)) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∀ s, 0 < φ s → 0 < k f D e s) →
    Monotone (fun s : Sums f D e => φ s.val / k f D e s.val) →
    ∀ M : ℝ, (∀ s : Sums f D e, φ s.val / k f D e s.val ≤ M) →
    let a := fun s : Sums f D e => max 0 (ψ hf D e s) * φ s.val
    Integrable a (sumVolume f D e) ∧ essSup φ volume ≤ ∫ s, a s ∂sumVolume f D e := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  change (∀ s, 0 < φ s → 0 < k f D e s) → _ → _
  intro hSJ hmono M hM
  let K := k f D e
  let J := {s | 0 < K s}
  let S := {s | 0 < φ s}
  let a := fun s : J => max 0 (ψ hf D e s) * φ s.val
  change Integrable a (sumVolume f D e) ∧ essSup φ volume ≤ ∫ s, a s ∂sumVolume f D e
  have hdom (s : J) : φ s.val ≤ max 0 M * K s.val :=
    ((div_le_iff₀ s.property).mp (hM s)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) s.property.le)
  have hJ : IsOpen J := isOpen_positive_local_sum hf D e
  have ha : Measurable a := by
    have hψ := measurable_pressure_on_sums hf D e
    exact (measurable_const.max hψ).mul (hm.comp measurable_subtypeVal)
  have ha0 (s : J) : 0 ≤ a s := mul_nonneg (le_max_left _ _) (hnn _)
  have hi : Integrable a (sumVolume f D e) := by
    apply ((integrable_positive_kernel_pressure hf D e).const_mul (max 0 M)).mono'
      ha.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha0 s)]
      exact (mul_le_mul_of_nonneg_left (hdom s) (le_max_left _ _)).trans_eq (by ring)
  refine ⟨hi, essSup_le_of_ae_le _ ?_ ?_⟩
  swap
  · exact isCoboundedUnder_le_of_le _ hnn
  -- The lower boundary of the positive fiber has zero Lebesgue measure.
  have hfront : ∀ᵐ s : ℝ, s ∉ frontier S := by
    rw [ae_iff]
    rw [show {a | ¬a ∉ frontier S} = frontier S from ext fun s => not_not]
    exact hlog.1.addHaar_frontier (volume : Measure ℝ)
  filter_upwards [hfront] with x hx
  by_cases hxp : x ∈ S
  swap
  · have hx0 : φ x = 0 := le_antisymm (le_of_not_gt hxp) (hnn x)
    rw [hx0]
    exact integral_nonneg ha0
  have hxi : x ∈ interior S :=
    Classical.byContradiction fun hh => hx ⟨subset_closure hxp, hh⟩
  let xJ : J := ⟨x, hSJ x hxp⟩
  -- Ratio monotonicity keeps this fiber positive throughout the remaining kernel interval.
  have htail (z : J) (hz : xJ ≤ z) : z.val ∈ S := by
    have hq : 0 < φ z.val / K z.val := (div_pos hxp xJ.property).trans_le (hmono hz)
    exact (div_pos_iff_of_pos_right z.property).mp hq
  -- The bounded ratio and the existing kernel limit allow the upper truncation to vanish.
  apply le_of_forall_pos_le_add
  intro ε hε
  have hB : 0 < max 0 M + 1 := by linarith [le_max_left (0 : ℝ) M]
  obtain ⟨z, hxz, hsmall⟩ := upper_sum_small hf D e xJ (div_pos hε hB)
  have hzsmall : φ z.val < ε := by
    have hbound := hdom z
    have hmul := (lt_div_iff₀ hB).mp hsmall
    nlinarith only [hbound, hmul, z.property]
  have hxz' : x ≤ z.val := hxz.le
  have hzI : z.val ∈ interior S := by
    have hopen : IsOpen (J ∩ Ioi x) := hJ.inter isOpen_Ioi
    have htailS : J ∩ Ioi x ⊆ S := fun u hu => htail ⟨u, hu.1⟩ hu.2.le
    exact interior_maximal htailS hopen ⟨z.property, hxz⟩
  have hsub : Icc x z.val ⊆ interior S := hlog.1.interior.ordConnected.out hxi hzI
  obtain ⟨C, hC⟩ := (hlog.locallyLipschitzOn_interior.mono hsub).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  have hac : AbsolutelyContinuousOnInterval φ x z.val := by
    apply ac_of_log_lipschitz
    · rw [uIcc_of_le hxz']
      exact fun u hu => interior_subset (hsub hu)
    · rw [← uIcc_of_le hxz'] at hC
      exact hC.absolutelyContinuousOnInterval
  have hsubJ : Icc x z.val ⊆ J := fun u hu => hSJ u (interior_subset (hsub hu))
  -- Compare ordinary derivatives on the compact positive interval and integrate.
  let H : ℝ → ℝ := fun s => if hs : s ∈ J then a ⟨s, hs⟩ else 0
  have hHof (s : J) : H s.val = a s := dite_eq_left s.property
  have hmap : (sumVolume f D e).map (Subtype.val : J → ℝ) = volume.restrict J :=
    map_comap_subtypeVal hJ.measurableSet volume
  have hH : IntegrableOn H J := by
    rw [IntegrableOn, ← hmap, (MeasurableEmbedding.subtypeVal hJ.measurableSet).integrable_map_iff]
    exact hi.congr (ae_of_all _ fun s => (hHof s).symm)
  have hdiff := ((pressure_ac hf D).2 e xJ z hxz.le).2
  have hpt : φ x - φ z.val ≤ ∫ s in Icc x z.val, H s := by
    apply neg_deriv_integral_le (K := K) (F := H) hxz' (fun u hu => hsubJ hu) hac
    · exact fun u hu v hv huv => hmono (show (⟨u, hsubJ hu⟩ : J) ≤ ⟨v, hsubJ hv⟩ from huv)
    · filter_upwards [hdiff] with u ⟨hu, hd⟩
      have he : (fun r => Real.exp ((Real.log ∘ K) r)) =ᶠ[𝓝 u] K :=
        (show ∀ᶠ r in 𝓝 u, r ∈ J from hJ.mem_nhds hu).mono fun r hr => Real.exp_log hr
      have hd' := hd.exp.congr_of_eventuallyEq he.symm
      rw [Function.comp_apply, Real.exp_log hu] at hd'
      refine ⟨ψ hf D e ⟨u, hu⟩, ?_, ?_⟩
      · simpa only [mul_comm] using hd'
      exact (mul_le_mul_of_nonneg_right (le_max_right 0 (ψ hf D e ⟨u, hu⟩)) (hnn u)).trans_eq
        (hHof ⟨u, hu⟩).symm
    · exact hH.mono_set hsubJ
  have hwhole : (∫ s in J, H s) = ∫ s, a s ∂sumVolume f D e := by
    rw [← integral_subtype_comap hJ.measurableSet]
    exact integral_congr_ae (ae_of_all _ hHof)
  have hnon : ∀ᵐ s ∂volume.restrict J, 0 ≤ H s :=
    (ae_restrict_mem hJ.measurableSet).mono fun s hs =>
      (ha0 ⟨s, hs⟩).trans_eq (hHof ⟨s, hs⟩).symm
  have hle := setIntegral_mono_set hH hnon (ae_of_all _ fun s hs => hsubJ hs)
  linarith only [hpt, hwhole, hle, hzsmall]

/-- The fiber peak bound of `eq:positive`. The monotone bounded ratio
and support inclusion are `ratio_monotone` and `positive_first_sum`. -/
theorem positive_pressure_peak_of_deps
    (h_ratio_monotone : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
        (hbDE : Disjoint D.buffer.levels E.buffer.levels),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
        ∀ y : ResidualRecord c.val D.toBlock E.toBlock h,
          let q := fun s : Sums f D (extD D E y) =>
            pDE hf.1 c D E h s.val y / k f D (extD D E y) s.val
          Monotone q ∧ ∃ M : ℝ, ∀ s, q s ≤ M)
    (h_positive_first_sum : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
        (hf : Normalized f) (c : Cell f b hn) (D E : LocalBlock c.val)
        (hbDE : Disjoint D.buffer.levels E.buffer.levels),
        letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
        let h : Disjoint D.toBlock.levels E.toBlock.levels := local_disjoint hbDE
        ∀ {y : ResidualRecord c.val D.toBlock E.toBlock h},
          ∀ s : ℝ, 0 < pDE hf.1 c D E h s y → 0 < k f D (extD D E y) s)
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ} (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let h := local_disjoint hbDE
    ∀ y : ResidualRecord c.val D.toBlock E.toBlock h,
      let e := extD D E y
      let a := fun s : Sums f D e => max 0 (ψ hf D e s) * pDE hf.1 c D E h s.val y
      Integrable a (sumVolume f D e) ∧
        essSup (fun s : ℝ => pDE hf.1 c D E h s y) volume ≤
          ∫ s, a s ∂sumVolume f D e := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let h := local_disjoint hbDE
  change ∀ y : ResidualRecord c.val D.toBlock E.toBlock h, _
  intro y
  let e := extD D E y
  let φ := fun s => pDE hf.1 c D E h s y
  -- The actual record density is finite, measurable and log-concave on this section.
  let L : ℝ →ₗ[ℝ] PairRecord c.val D.toBlock E.toBlock h :=
    { toFun := fun s => s • sumVec c.val (twoBlocks D.toBlock E.toBlock h) 0
      map_add' := fun x y => add_smul x y _
      map_smul' := fun x y => mul_smul x y _ }
  let T := L.toAffineMap + AffineMap.const ℝ ℝ (insertPair 0 y)
  have hT (s : ℝ) : T s = insertPair s y := by
    funext i
    rcases i with j | x
    · by_cases hj : j = 0
      · subst j
        simp [T, L, sumVec, insertPair]
      · simp [T, L, sumVec, insertPair, hj]
    · simp [T, L, sumVec, insertPair]
  let p := cellPDF hf.1 c
  let Ds := twoBlocks D.toBlock E.toBlock h
  let q := recordPDF p c.val Ds
  have hpdf := record_pdf p (cell_pdf_lc hf.1 c) c.val Ds
  have hφ (s : ℝ) : ENNReal.ofReal (φ s) = q (T s) := by
    rw [hT]
    exact ENNReal.ofReal_toReal (hpdf.2.2.1 _).ne
  have hnn (s : ℝ) : 0 ≤ φ s := ENNReal.toReal_nonneg
  have hTm : Measurable (fun s => T s) :=
    (continuous_pi fun i => by
      rcases i with j | x
      · by_cases hj : j = 0
        · rw [funext hT]
          simp only [insertPair, hj, ite_true]
          exact continuous_id
        · simpa only [funext hT, insertPair, hj, ite_false] using continuous_const
      · simpa only [funext hT, insertPair] using continuous_const).measurable
  have hm : Measurable φ := by
    have hM : Measurable (fun s => (q (T s)).toReal) :=
      (q.measurable_density.comp hTm).ennreal_toReal
    exact (show (fun s => (q (T s)).toReal) = φ from funext fun s => by rw [hT]; rfl) ▸ hM
  have hcφ : LogConcave₀ (ENNReal.ofReal ∘ φ) := by
    change LogConcave₀ (fun s => ENNReal.ofReal (φ s))
    rw [funext hφ]
    exact lc_pull hpdf.2.1 T
  have hlog := ((lc_log hnn).mp hcφ).2
  obtain ⟨hmono, M, hM⟩ := h_ratio_monotone hf c D E hbDE y
  exact positive_peak_on_kernel hf D e φ hnn hm hlog
    (fun s hs => h_positive_first_sum hf c D E hbDE s hs) hmono M hM

/-- The positive pressure integral in `eq:positive` bounds the residual-fiber peak. -/
theorem positive_pressure_peak (hf : Normalized f) (c : Cell f b hn)
    (D E : LocalBlock c.val) (hbDE : Disjoint D.buffer.levels E.buffer.levels) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    let h := local_disjoint hbDE
    ∀ y : ResidualRecord c.val D.toBlock E.toBlock h,
      let e := extD D E y
      let a := fun s : Sums f D e => max 0 (ψ hf D e s) * pDE hf.1 c D E h s.val y
      Integrable a (sumVolume f D e) ∧
        essSup (fun s : ℝ => pDE hf.1 c D E h s y) volume ≤
          ∫ s, a s ∂sumVolume f D e := by
  exact positive_pressure_peak_of_deps ratio_monotone positive_first_sum hf c D E hbDE

end

end VarianceBound.Fluctuation
