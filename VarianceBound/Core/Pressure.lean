module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import VarianceBound.Core.LocalKernel
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Core.PressureAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux
import VarianceBound.Fluctuation.Model.StrictCells

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

/-- In `eq:pressure`, the logarithm has a finite right derivative at every
positive sum. -/
theorem pressure_right (hf : Normalized f) (D : LocalBlock π)
    (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ s : Sums f D e, ∃ a : ℝ, HasDerivWithinAt (Real.log ∘ k f D e) a (Ici s.val) s.val := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro s
  have hc := (concave_log_local_sum hf D e).neg
  have hs : s.val ∈ interior {s | 0 < k f D e s} := by
    rw [(isOpen_positive_local_sum hf D e).interior_eq]
    exact s.property
  refine ⟨-derivWithin (-(Real.log ∘ k f D e)) (Ioi s.val) s.val, ?_⟩
  simpa only [neg_neg] using (hc.hasDerivWithinAt_rightDeriv_of_mem_interior hs).neg.Ici_of_Ioi

/-- The pressure in `eq:pressure` is the negative right derivative on the
positive sum interval. -/
def ψ (hf : Normalized f) (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Sums f D e → ℝ :=
  fun s => -Classical.choose (pressure_right hf D e s)

/-- The pressure in `eq:pressure` evaluated at the observed sum of a strict
cell field. -/
def ψAt (hf : Normalized f) (c : Cell f b hn) (D : LocalBlock c.val) (w : Ωπ c) : ℝ :=
  ψ hf D (exterior D w.val) ⟨blockSum D w.val, strict_local_sum_pos hf c D w⟩

variable (hf : Normalized f)

private theorem hasDerivWithinAt_pressure (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ s : Sums f D e, HasDerivWithinAt (Real.log ∘ k f D e) (-ψ hf D e s) (Ici s.val) s.val := by
  intro s
  simpa only [ψ, neg_neg] using Classical.choose_spec (pressure_right hf D e s)

private theorem monotone_pressure (D : LocalBlock π) (e : Ext D) : Monotone (ψ hf D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hc := (concave_log_local_sum hf D e).neg.monotoneOn_rightDeriv
  rw [(isOpen_positive_local_sum hf D e).interior_eq] at hc
  have hder (s : Sums f D e) :
      derivWithin (-(Real.log ∘ k f D e)) (Ioi s.val) s.val = ψ hf D e s := by
    simpa only [neg_neg] using
      ((hasDerivWithinAt_pressure hf D e s).Ioi_of_Ici.neg.derivWithin (uniqueDiffWithinAt_Ioi _))
  intro s t hst
  rw [← hder s, ← hder t]
  exact hc s.property t.property hst

/-- In `sec:lift` and `eq:pressure`, pressure is nondecreasing and the kernel
vanishes at the upper endpoint of every nonempty positive sum interval. -/
theorem pressure_kernel (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ e, Monotone (ψ hf D e) ∧
      (Nonempty (Sums f D e) →
        upperSum f D e = (D.length : EReal) * upperSupport f ∧
        Tendsto (k f D e) (approachUpperSum f D e) (𝓝 0)) :=
  fun e => ⟨monotone_pressure hf D e, local_sum_upper_limit hf D e⟩

private theorem measurable_pressure (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (fun z : {z : Ext D × ℝ // 0 < k f D z.1 z.2} =>
      ψ hf D z.val.1 ⟨z.val.2, z.property⟩) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hδ : ∀ j, 0 < δ j := fun j => by dsimp [δ]; positivity
  have hzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Q := {z : Ext D × ℝ // 0 < k f D z.1 z.2}
  let diff (j : ℕ) (z : Q) :=
    if 0 < k f D z.val.1 (z.val.2 + δ j) then
      -(Real.log (k f D z.val.1 (z.val.2 + δ j)) - Real.log (k f D z.val.1 z.val.2)) / δ j
    else 0
  refine measurable_of_tendsto_metrizable (f := diff) (fun j => ?_) (tendsto_pi_nhds.mpr fun z => ?_)
  · have hk := (local_kernel D hf).1
    have h₁ : Measurable (fun z : Q => k f D z.val.1 (z.val.2 + δ j)) :=
      hk.comp ((measurable_fst.comp measurable_subtypeVal).prodMk
        ((measurable_snd.comp measurable_subtypeVal).add_const _))
    have h₂ : Measurable (fun z : Q => k f D z.val.1 z.val.2) := hk.comp measurable_subtypeVal
    exact (((h₁.log.sub h₂.log).neg).div_const _).ite
      (measurableSet_lt measurable_const h₁) measurable_const
  · -- Joint Borel measurability follows from pointwise limits of forward slopes.
    have hshift : Tendsto (fun j => z.val.2 + δ j) atTop (𝓝[>] z.val.2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => ?_⟩
      · simpa only [add_zero] using (tendsto_const_nhds (x := z.val.2)).add hzero
      · exact lt_add_of_pos_right _ (hδ j)
    have hd := (hasDerivWithinAt_pressure hf D z.val.1 ⟨z.val.2, z.property⟩).Ioi_of_Ici
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd |>.comp hshift
    have hnear := (isOpen_positive_local_sum hf D z.val.1).mem_nhds z.property
    have hpositive := (hshift.mono_right nhdsWithin_le_nhds).eventually hnear
    have hneg := hlim.neg
    rw [neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [hpositive] with j hj
    simp only [diff, ite_eq_left hj, Function.comp_apply, slope_def_field, add_sub_cancel_left, neg_div]

/-- In `eq:pressure`, the log kernel is absolutely continuous on compact
positive sum intervals and its ordinary derivative agrees almost everywhere
with the negative pressure. The pressure is jointly Borel as the limit of forward slopes. -/
theorem pressure_ac (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (fun z : {z : Ext D × ℝ // 0 < k f D z.1 z.2} =>
      ψ hf D z.val.1 ⟨z.val.2, z.property⟩) ∧
    (∀ e (a b : Sums f D e), a ≤ b →
      AbsolutelyContinuousOnInterval (Real.log ∘ k f D e) a.val b.val ∧
      ∀ᵐ s ∂volume.restrict (Icc a.val b.val),
        ∃ hs : 0 < k f D e s,
          HasDerivAt (Real.log ∘ k f D e) (-ψ hf D e ⟨s, hs⟩) s) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  refine ⟨measurable_pressure hf D, fun e a b hab => ?_⟩
  -- Concavity gives a Lipschitz bound on each compact interior subinterval.
  have hc := concave_log_local_sum hf D e
  have hsub : Icc a.val b.val ⊆ {s | 0 < k f D e s} :=
    hc.1.ordConnected.out a.property b.property
  obtain ⟨C, hC⟩ := ((hc.locallyLipschitzOn (isOpen_positive_local_sum hf D e)).mono
    hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hcI : LipschitzOnWith C (Real.log ∘ k f D e) (uIcc a.val b.val) := by
    rwa [uIcc_of_le (show a.val ≤ b.val from hab)]
  have hac := hcI.absolutelyContinuousOnInterval
  refine ⟨hac, ?_⟩
  -- At ordinary differentiability points the right-hand derivative is unique.
  have hae := hac.ae_differentiableAt
  rw [uIcc_of_le (show a.val ≤ b.val from hab)] at hae
  have hae := (ae_restrict_iff' measurableSet_Icc).mpr hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hd hs
  refine ⟨hsub hs, ?_⟩
  have hright := (hasDerivWithinAt_pressure hf D e ⟨s, hsub hs⟩).derivWithin
    (uniqueDiffWithinAt_Ici s)
  have hord := hd.hasDerivAt.hasDerivWithinAt (s := Ici s) |>.derivWithin (uniqueDiffWithinAt_Ici s)
  exact (hright.symm.trans hord).symm ▸ hd.hasDerivAt

private theorem local_sum_ac (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ a b : Sums f D e, a ≤ b → AbsolutelyContinuousOnInterval (k f D e) a.val b.val := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro a b hab
  let L := Real.log ∘ k f D e
  have hL := ((pressure_ac hf D).2 e a b hab).1
  have hcompact : IsCompact (L '' uIcc a.val b.val) :=
    isCompact_uIcc.image_of_continuousOn hL.continuousOn
  obtain ⟨C, hC⟩ := (Real.contDiff_exp.contDiffOn (s :=
    Icc (sInf (L '' uIcc a.val b.val)) (sSup (L '' uIcc a.val b.val)))).exists_lipschitzOnWith
    (n := 1) one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo L (uIcc a.val b.val) (Icc (sInf (L '' uIcc a.val b.val))
      (sSup (L '' uIcc a.val b.val))) := by
    intro x hx
    have him : L x ∈ L '' uIcc a.val b.val := ⟨x, hx, rfl⟩
    exact ⟨csInf_le hcompact.bddBelow him, le_csSup hcompact.bddAbove him⟩
  apply (hC.comp_absolutelyContinuousOnInterval hmaps hL).congr
  intro x hx
  rw [uIcc_of_le (show a.val ≤ b.val from hab)] at hx
  have hpos := (concave_log_local_sum hf D e).1.ordConnected.out a.property b.property hx
  exact Real.exp_log hpos

private theorem lintegral_abs_deriv_eq {g : ℝ → ℝ} {a b ε : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hsign : ∀ᵐ s ∂volume.restrict (Icc a b), |deriv g s| = ε * deriv g s) :
    (∫⁻ s in Icc a b, ENNReal.ofReal |deriv g s|) = ENNReal.ofReal (ε * (g b - g a)) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg.intervalIntegrable_deriv
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _ => abs_nonneg _),
    integral_congr_ae hsign, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, hg.integral_deriv_eq_sub]

private theorem lintegral_local_sum_deriv_le (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ a b : Sums f D e, a ≤ b →
      (∫⁻ s in Icc a.val b.val, ENNReal.ofReal |deriv (k f D e) s|) ≤ 2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro a b hab
  let g := k f D e
  have hab' : a.val ≤ b.val := hab
  have hg := local_sum_ac hf D e a b hab
  have hsub : Icc a.val b.val ⊆ {s | 0 < g s} :=
    (concave_log_local_sum hf D e).1.ordConnected.out a.property b.property
  have hgc := hg.continuousOn
  rw [uIcc_of_le hab'] at hgc
  -- On a compact positive interval choose a maximizer and use convex superlevels.
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a.val, left_mem_Icc.mpr hab'⟩ hgc
  let u : Sums f D e := ⟨v, hsub hv⟩
  have hqc {x y z : ℝ} (hxz : x ≤ z) (hzy : z ≤ y) : min (g x) (g y) ≤ g z := by
    by_contra! hz
    have hc := lc_levels ((local_kernel D hf).2 e).1 (ENNReal.ofReal (g z))
    have hlt {s : ℝ} (h : g z < g s) : ENNReal.ofReal (g z) < ENNReal.ofReal (g s) :=
      (ENNReal.ofReal_lt_ofReal_iff (h.trans_le' (((local_kernel D hf).2 e).2.1 z).1)).mpr h
    have h := hc.ordConnected.out (hlt (hz.trans_le (min_le_left _ _)))
      (hlt (hz.trans_le (min_le_right _ _))) ⟨hxz, hzy⟩
    exact (lt_irrefl (ENNReal.ofReal (g z))) h
  have lup : MonotoneOn g (Icc a.val v) := by
    intro x hx y hy hxy
    have hm : g x ≤ g v := hmax (show x ∈ Icc a.val b.val from ⟨hx.1, hx.2.trans hv.2⟩)
    simpa only [min_eq_left hm] using hqc hxy hy.2
  have rdown : AntitoneOn g (Icc v b.val) := by
    intro x hx y hy hxy
    have hm : g y ≤ g v := hmax (show y ∈ Icc a.val b.val from ⟨hv.1.trans hy.1, hy.2⟩)
    simpa only [min_eq_right hm] using hqc hx.1 hxy
  -- The fundamental theorem gives the increase to the maximum and the subsequent decrease.
  have hleft : (∫⁻ s in Icc a.val v, ENNReal.ofReal |deriv g s|) =
      ENNReal.ofReal (g v - g a.val) := by
    simpa only [one_mul] using lintegral_abs_deriv_eq (ε := 1) hv.1
      (local_sum_ac hf D e a u hv.1) (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsign := lup.derivWithin_nonneg (x := s)
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hsign
        rw [abs_of_nonneg hsign, one_mul])
  have hright : (∫⁻ s in Icc v b.val, ENNReal.ofReal |deriv g s|) =
      ENNReal.ofReal (g v - g b.val) := by
    simpa only [neg_one_mul, neg_sub] using lintegral_abs_deriv_eq (ε := -1) hv.2
      (local_sum_ac hf D e u b hv.2) (by
        rw [← restrict_Ioo_eq_restrict_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hsign := rdown.derivWithin_nonpos (x := s)
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at hsign
        rw [abs_of_nonpos hsign, neg_one_mul])
  change (∫⁻ s in Icc a.val b.val, ENNReal.ofReal |deriv g s|) ≤ 2
  rw [← Icc_union_Icc_eq_Icc hv.1 hv.2]
  apply (lintegral_union_le _ _ _).trans
  rw [hleft, hright]
  have hbounds := ((local_kernel D hf).2 e).2.1
  calc
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 := add_le_add
      (ENNReal.ofReal_le_ofReal (by linarith [(hbounds v).2, (hbounds a.val).1]))
      (ENNReal.ofReal_le_ofReal (by linarith [(hbounds v).2, (hbounds b.val).1]))
    _ = 2 := by norm_num

private theorem lintegral_pressure_sum_le (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      (∀ s : Sums f D e, F s.val = ENNReal.ofReal |ψ hf D e s|) →
      (∫⁻ s, F s ∂volume.withDensity (ENNReal.ofReal ∘ k f D e)) ≤ 2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro F hF hFpos
  let J := {s | 0 < k f D e s}
  have hJ : IsOpen J := isOpen_positive_local_sum hf D e
  have hk : Measurable (ENNReal.ofReal ∘ k f D e) :=
    ((local_kernel D hf).1.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  let g (s : ℝ) := ENNReal.ofReal (k f D e s) * F s
  rw [lintegral_withDensity_eq_lintegral_mul volume hk hF]
  change (∫⁻ s, g s) ≤ 2
  have heq : J.indicator g = g := by
    funext s
    by_cases hs : s ∈ J
    · rw [indicator_of_mem hs]
    · rw [indicator_of_notMem hs]
      have hzero := le_antisymm (le_of_not_gt hs) (((local_kernel D hf).2 e).2.1 s).1
      simp [g, hzero]
  rw [← heq, lintegral_indicator hJ.measurableSet]
  -- Exhaust the positive interval by compact sets, each contained in an interior interval.
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let K := CompactExhaustion.choice J
  let C (j : ℕ) : Set ℝ := Subtype.val '' K j
  have hC (j : ℕ) : IsCompact (C j) := (K.isCompact j).image continuous_subtypeVal
  have hCJ (j : ℕ) : C j ⊆ J := by rintro _ ⟨s, _, rfl⟩; exact s.property
  have hcover : (⋃ j, C j) = J := by
    rw [← image_iUnion, K.iUnion_eq, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]
  have hdir : Directed (· ⊆ ·) C := fun j l =>
    ⟨max j l, image_mono (K.subset (le_max_left _ _)),
      image_mono (K.subset (le_max_right _ _))⟩
  rw [← hcover, setLIntegral_iUnion_of_directed g hdir]
  refine iSup_le fun j => ?_
  by_cases hne : (C j).Nonempty
  · let a : Sums f D e := ⟨sInf (C j), hCJ j ((hC j).sInf_mem hne)⟩
    let b : Sums f D e := ⟨sSup (C j), hCJ j ((hC j).sSup_mem hne)⟩
    have hsub : C j ⊆ Icc a.val b.val := fun _ hs =>
      ⟨csInf_le (hC j).bddBelow hs, le_csSup (hC j).bddAbove hs⟩
    have hab : a ≤ b := by obtain ⟨s, hs⟩ := hne; exact (hsub hs).1.trans (hsub hs).2
    refine (lintegral_mono_set hsub).trans ?_
    have hae := ((pressure_ac hf D).2 e a b hab).2
    calc
      _ = ∫⁻ s in Icc a.val b.val, ENNReal.ofReal |deriv (k f D e) s| := by
        apply lintegral_congr_ae
        filter_upwards [hae] with s ⟨hs, hd⟩
        -- Exponentiating the log differentiability formula identifies k' with -ψ k.
        have hop : (fun t => Real.exp ((Real.log ∘ k f D e) t)) =ᶠ[𝓝 s] k f D e :=
          (show ∀ᶠ t in 𝓝 s, t ∈ J from hJ.mem_nhds hs).mono fun t ht => Real.exp_log ht
        have hder := hd.exp.congr_of_eventuallyEq hop.symm
        rw [Function.comp_apply, Real.exp_log hs] at hder
        dsimp only [g]
        rw [hFpos ⟨s, hs⟩, hder.deriv, abs_mul, abs_neg, abs_of_pos hs, ← ENNReal.ofReal_mul hs.le]
      _ ≤ 2 := lintegral_local_sum_deriv_le hf D e a b hab
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private theorem activeSite_injective (D : LocalBlock π) :
    Function.Injective (fun i => π.val.scoredSite (D.toBlock.index i)) := by
  intro i j hij
  apply (D.toBlock.levels.orderIsoOfFin rfl).injective
  apply Subtype.ext
  apply Fin.ext
  exact (scoredSite_level π.val _).symm.trans
    ((congrArg (fun x : Site d n => level x.val) hij).trans (scoredSite_level π.val _))

private theorem pressure_coordinates (D : LocalBlock π) [Fact (LogConcaveDensity f)] :
    MeasurePreserving (fun w : W d n => (exterior D w, localWeights D w)) (μ f)
      ((Measure.pi fun _ : {x : Site d n // ∀ i : Fin D.length,
        π.val.scoredSite (D.toBlock.index i) ≠ x} => μf f).prod
        (Measure.pi fun _ : Fin D.length => μf f)) := by
  classical
  let active (i : Fin D.length) := π.val.scoredSite (D.toBlock.index i)
  let : Fintype (range active) := Subtype.fintype (· ∈ range active)
  let ai := Equiv.ofInjective active (activeSite_injective D)
  let ei := Equiv.subtypeEquivRight (show ∀ x : Site d n, (∀ i, active i ≠ x) ↔ x ∉ range active
    from fun x => not_exists.symm)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Site d n => ℝ) (· ∈ range active)
  let act := MeasurableEquiv.piCongrLeft (fun _ : range active => ℝ) ai
  let ext := MeasurableEquiv.piCongrLeft (fun _ : {x : Site d n // x ∉ range active} => ℝ) ei
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Site d n => μf f) (· ∈ range active)
  have hact := (measurePreserving_piCongrLeft (fun _ : range active => μf f) ai).symm act
  have hext := (measurePreserving_piCongrLeft (fun _ : {x : Site d n // x ∉ range active} => μf f) ei).symm ext
  have hp := Measure.measurePreserving_swap.comp ((hact.prod hext).comp hsplit)
  unfold μ
  exact hp

private theorem measurable_pressure_assemble (D : LocalBlock π) :
    Measurable (fun z : Ext D × V (Fin D.length) => assemble z.1 z.2) := by
  classical
  apply Measurable.of_eval
  intro x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left hx]
    exact (measurable_pi_apply (Classical.choose hx)).comp measurable_snd
  · simp only [assemble, dite_eq_right hx]
    exact (measurable_pi_apply _).comp measurable_fst

private theorem assemble_pressure_coordinates (D : LocalBlock π) (w : W d n) :
    assemble (exterior D w) (localWeights D w) = w := by
  classical
  ext x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
  · simp only [assemble, dite_eq_right hx, exterior]

private theorem feasible_of_assembled_strict (D : LocalBlock π) (e : Ext D)
    (v : V (Fin D.length)) (h : assemble e v ∈ Strict f b π) : v ∈ Feasible f D e := by
  classical
  refine ⟨fun i => ?_, fun g _ => (excursion_rule π _).mp h.2 g⟩
  let x := π.val.scoredSite (D.toBlock.index i)
  have hex : ∃ j : Fin D.length, π.val.scoredSite (D.toBlock.index j) = x := ⟨i, rfl⟩
  have hj : Classical.choose hex = i := activeSite_injective D (Classical.choose_spec hex)
  simpa only [assemble, dite_eq_left hex, hj] using h.1 x

private theorem lintegral_cell_sum_le (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) (F : Ext D × ℝ → ℝ≥0∞) (hF : Measurable F) (M : ℝ≥0∞) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∀ e, (∫⁻ s, F (e, s) ∂volume.withDensity (ENNReal.ofReal ∘ k f D e)) ≤ M) →
    (∫⁻ w : Ωπ c, F (exterior D w.val, blockSum D w.val) ∂Pπ c) ≤
      (μ f (Strict f b c.val))⁻¹ * M := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro hM
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  have hS := (cell_law (hb := hb) hf.1 c).1
  let Z := Ext D × V (Fin D.length)
  let coordinates (w : W d n) : Z := (exterior D w, localWeights D w)
  let μA := Measure.pi fun _ : Fin D.length => μf f
  let μE := Measure.pi fun _ : {x : Site d n // ∀ i : Fin D.length,
    c.val.val.scoredSite (D.toBlock.index i) ≠ x} => μf f
  have hcoords : MeasurePreserving coordinates (μ f) (μE.prod μA) := pressure_coordinates D
  have hsum : Measurable (fun v : V (Fin D.length) => ∑ i, v i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  let test (z : Z) := F (z.1, ∑ i, z.2 i)
  let G := ((fun z : Z => assemble z.1 z.2) ⁻¹' Strict f b c.val).indicator test
  have hG : Measurable G := (hF.comp (measurable_fst.prodMk (hsum.comp measurable_snd))).indicator
    (hS.preimage (measurable_pressure_assemble D))
  -- Freeze the exterior, enlarge each strict section to local feasibility, and use the sum law.
  have hinner (e : Ext D) : (∫⁻ v, G (e, v) ∂μA) ≤ M := by
    calc
      _ ≤ ∫⁻ v in Feasible f D e, F (e, ∑ i, v i) ∂μA := by
        rw [← lintegral_indicator (isOpen_feasible hf.1 D e).measurableSet]
        apply lintegral_mono
        intro v
        by_cases hv : (e, v) ∈ (fun z : Z => assemble z.1 z.2) ⁻¹' Strict f b c.val
        · simp only [G, test, indicator_of_mem hv, indicator_of_mem (feasible_of_assembled_strict D e v hv), le_refl]
        · simp only [G, indicator_of_notMem hv, zero_le]
      _ = ∫⁻ s, F (e, s) ∂volume.withDensity (ENNReal.ofReal ∘ k f D e) := by
        rw [← lintegral_subtype_comap (isOpen_feasible hf.1 D e).measurableSet]
        have hlaw := ((local_kernel D hf).2 e).2.2.2
        have hFs : Measurable (fun s => F (e, s)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        have hvs : Measurable (fun v : Feasible f D e => ∑ i, v.val i) :=
          hsum.comp measurable_subtypeVal
        rw [← hlaw, lintegral_map hFs hvs]
        rfl
      _ ≤ M := hM e
  have hwhole : (∫⁻ z, G z ∂μE.prod μA) ≤ M := by
    rw [lintegral_prod G hG.aemeasurable]
    exact (lintegral_mono hinner).trans_eq (by simp [μE])
  -- Normalize only after the unnormalized integral has been bounded.
  rw [Pπ, lintegral_smul_measure]
  apply mul_le_mul_right
  have heq (w : Ωπ c) : F (exterior D w.val, blockSum D w.val) = G (coordinates w.val) := by
    have hw : coordinates w.val ∈ (fun z : Z => assemble z.1 z.2) ⁻¹' Strict f b c.val := by
      change assemble (exterior D w.val) (localWeights D w.val) ∈ Strict f b c.val
      rw [assemble_pressure_coordinates]
      exact w.property
    simp only [G, indicator_of_mem hw]
    rfl
  simp_rw [heq]
  change (∫⁻ w : Strict f b c.val, (G ∘ coordinates) w.val ∂(μ f).comap Subtype.val) ≤ M
  rw [lintegral_subtype_comap (μ := μ f) hS (G ∘ coordinates)]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    ((hcoords.lintegral_comp hG).trans_le hwhole)

private theorem measurable_pressure_at (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) : Measurable (ψAt hf c D) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hsum : Measurable (fun v : V (Fin D.length) => ∑ i, v i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hcoords : Measurable (fun w : W d n => (exterior D w, localWeights D w)) :=
    (pressure_coordinates (f := f) D).measurable
  have hpair : Measurable (fun w : Ωπ c => (exterior D w.val, blockSum D w.val)) :=
    (measurable_fst.prodMk (hsum.comp measurable_snd)).comp
      (hcoords.comp measurable_subtypeVal)
  let sumRecord (w : Ωπ c) : {z : Ext D × ℝ // 0 < k f D z.1 z.2} :=
    ⟨(exterior D w.val, blockSum D w.val), strict_local_sum_pos hf c D w⟩
  have hrecord : Measurable sumRecord := hpair.subtype_mk
  let p (z : {z : Ext D × ℝ // 0 < k f D z.1 z.2}) :=
    ψ hf D z.val.1 ⟨z.val.2, z.property⟩
  have hp : Measurable p := measurable_pressure hf D
  have hcomp : Measurable (p ∘ sumRecord) := hp.comp hrecord
  have heq : p ∘ sumRecord = ψAt hf c D := by
    funext w
    rfl
  exact heq ▸ hcomp

private theorem lintegral_pressure_cell_le (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∫⁻ w : Ωπ c, ENNReal.ofReal |ψAt hf c D w| ∂Pπ c) ≤
      (μ f (Strict f b c.val))⁻¹ * 2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let Q := {z : Ext D × ℝ | 0 < k f D z.1 z.2}
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const (local_kernel D hf).1
  let F₀ (z : Q) := ENNReal.ofReal |ψ hf D z.val.1 ⟨z.val.2, z.property⟩|
  have hF₀ : Measurable F₀ := (pressure_ac hf D).1.abs.ennreal_ofReal
  -- Extend only the nonnegative test integrand for the measure transfers.
  let F := Function.extend (Subtype.val : Q → Ext D × ℝ) F₀ 0
  have hF : Measurable F := (MeasurableEmbedding.subtypeVal hQ).measurable_extend hF₀ measurable_const
  have hFpos (e : Ext D) (s : Sums f D e) : F (e, s.val) = ENNReal.ofReal |ψ hf D e s| :=
    Subtype.val_injective.extend_apply F₀ 0 (⟨(e, s.val), s.property⟩ : Q)
  have htestBound := lintegral_cell_sum_le hf c D F hF 2 fun e =>
    lintegral_pressure_sum_le hf D e _
      (hF.comp (measurable_const.prodMk measurable_id)) (hFpos e)
  have heq (w : Ωπ c) : F (exterior D w.val, blockSum D w.val) = ENNReal.ofReal |ψAt hf c D w| :=
    hFpos _ ⟨_, strict_local_sum_pos hf c D w⟩
  simpa only [heq] using htestBound

/-- For `eq:mass-test`, the absolute pressure is integrable under the
strict-cell law, with the uniform fiber bound divided by the cell mass. -/
theorem pressure_cell_integrable (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Integrable (ψAt hf c D) (Pπ c) ∧
    ∫ w, |ψAt hf c D w| ∂Pπ c ≤ 2 / mass (μ f) (Strict f b c.val) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let m := μ f (Strict f b c.val)
  have hmass : m ≠ 0 := c.property.ne'
  have hcell := lintegral_pressure_cell_le hf c D
  have hint : Integrable (ψAt hf c D) (Pπ c) :=
    ⟨(measurable_pressure_at hf c D).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr (by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact hcell.trans_lt (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hmass).lt_top (by norm_num)))⟩
  refine ⟨hint, ?_⟩
  have hfin : m⁻¹ * 2 ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hmass).lt_top (by norm_num)).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hint.abs (ae_of_all _ fun _ => abs_nonneg _)] at hcell
  have hreal := ENNReal.toReal_mono hfin hcell
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mass, measureReal_def,
    div_eq_mul_inv, mul_comm] using hreal

private theorem measurableSet_pressure_exception (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    MeasurableSet {z : Ext D × ℝ | ∃ hs : 0 < k f D z.1 z.2,
      ¬ HasDerivAt (Real.log ∘ k f D z.1) (-ψ hf D z.1 ⟨z.2, hs⟩) z.2} := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let Q := {z : Ext D × ℝ | 0 < k f D z.1 z.2}
  let R (z : Q) := -ψ hf D z.val.1 ⟨z.val.2, z.property⟩
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hzero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let diff (j : ℕ) (z : Q) :=
    if 0 < k f D z.val.1 (z.val.2 + -δ j) then
      (Real.log (k f D z.val.1 (z.val.2 + -δ j)) - Real.log (k f D z.val.1 z.val.2)) / -δ j
    else 0
  have hdiff (j : ℕ) : Measurable (diff j) := by
    have hk := (local_kernel D hf).1
    have hnear : Measurable (fun z : Q => k f D z.val.1 (z.val.2 + -δ j)) :=
      hk.comp ((measurable_fst.comp measurable_subtypeVal).prodMk
      ((measurable_snd.comp measurable_subtypeVal).add_const (-δ j)))
    exact ((hnear.log.sub (hk.comp measurable_subtypeVal).log).div_const _).ite
      (measurableSet_lt measurable_const hnear) measurable_const
  -- Backward slopes converge to the right derivative exactly at ordinary differentiability points.
  have hagree (z : Q) : HasDerivAt (Real.log ∘ k f D z.val.1) (R z) z.val.2 ↔
      Tendsto (fun j => diff j z) atTop (𝓝 (R z)) := by
    have hopen := isOpen_positive_local_sum hf D z.val.1
    have hs : z.val.2 ∈ interior {s | 0 < k f D z.val.1 s} := hopen.interior_eq.symm ▸ z.property
    have hconvex := (concave_log_local_sum hf D z.val.1).neg
    have hleft := (hconvex.hasDerivWithinAt_leftDeriv_of_mem_interior hs).neg
    rw [neg_neg] at hleft
    have hshift : Tendsto (fun j => z.val.2 + -δ j) atTop (𝓝[<] z.val.2) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun j => ?_⟩
      · simpa only [neg_zero, add_zero] using (tendsto_const_nhds (x := z.val.2)).add hzero.neg
      · exact add_lt_of_neg_right _ (neg_lt_zero.mpr (by dsimp [δ]; positivity))
    have hlim {a : ℝ} (hd : HasDerivWithinAt (Real.log ∘ k f D z.val.1) a (Iio z.val.2) z.val.2) :
        Tendsto (fun j => diff j z) atTop (𝓝 a) := by
      refine (((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hd).comp hshift).congr' ?_
      filter_upwards [(hshift.mono_right nhdsWithin_le_nhds).eventually (hopen.mem_nhds z.property)] with j hj
      simp only [diff, ite_eq_left hj, Function.comp_apply, slope_def_field, add_sub_cancel_left]
    refine ⟨fun hd => hlim hd.hasDerivWithinAt, fun hr => ?_⟩
    rw [tendsto_nhds_unique (hlim hleft) hr] at hleft
    have hboth := hleft.Iic_of_Iio.union
      (hasDerivWithinAt_pressure hf D z.val.1 ⟨z.val.2, z.property⟩)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hboth
  have hQ : MeasurableSet Q := measurableSet_lt measurable_const (local_kernel D hf).1
  have hbad : MeasurableSet (Subtype.val '' {z : Q | ¬ Tendsto (fun j => diff j z) atTop (𝓝 (R z))}) :=
    (MeasurableEmbedding.subtypeVal hQ).measurableSet_image.mpr
      (measurableSet_tendsto_fun hdiff (pressure_ac hf D).1.neg).compl
  convert hbad using 1
  ext z
  exact ⟨fun ⟨hs, hn⟩ => ⟨⟨z, hs⟩, hn ∘ (hagree ⟨z, hs⟩).mpr, rfl⟩,
    fun ⟨⟨_, hs⟩, hn, rfl⟩ => ⟨hs, hn ∘ (hagree ⟨_, hs⟩).mp⟩⟩

private theorem ae_pressure_on_positive (D : LocalBlock π) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ᵐ s ∂volume.restrict {s | 0 < k f D e s}, ∃ hs : 0 < k f D e s,
      HasDerivAt (Real.log ∘ k f D e) (-ψ hf D e ⟨s, hs⟩) s := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let J := {s | 0 < k f D e s}
  let : LocallyCompactSpace J := (isOpen_positive_local_sum hf D e).locallyCompactSpace
  obtain ⟨C, hcompact, hcover⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace J)
  -- Each nonempty compact piece lies between its minimum and maximum in the positive domain.
  change ∀ᵐ s ∂volume.restrict J, _
  rw [← hcover, ae_restrict_iUnion_iff]
  intro j
  by_cases hne : (C j).Nonempty
  · have hC := hcompact j
    have hsub : C j ⊆ J := hcover ▸ subset_iUnion C j
    let a : Sums f D e := ⟨sInf (C j), hsub (hC.sInf_mem hne)⟩
    let b : Sums f D e := ⟨sSup (C j), hsub (hC.sSup_mem hne)⟩
    have hI : C j ⊆ Icc a.val b.val := fun _ hs =>
      ⟨csInf_le hC.bddBelow hs, le_csSup hC.bddAbove hs⟩
    have hab : a ≤ b := by obtain ⟨s, hs⟩ := hne; exact (hI hs).1.trans (hI hs).2
    exact ae_mono (Measure.restrict_mono_set volume hI) ((pressure_ac hf D).2 e a b hab).2
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- For `eq:pressure` and its use in `eq:gdiff`, the log kernel has ordinary
derivative equal to the negative pressure at the observed sum almost surely under the strict-cell law. -/
theorem pressure_cell_ae_hasDerivAt (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ᵐ w : Ωπ c ∂Pπ c, HasDerivAt (Real.log ∘ k f D (exterior D w.val))
      (-ψAt hf c D w) (blockSum D w.val) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let E := {z : Ext D × ℝ | ∃ hs : 0 < k f D z.1 z.2,
    ¬ HasDerivAt (Real.log ∘ k f D z.1) (-ψ hf D z.1 ⟨z.2, hs⟩) z.2}
  have hE : MeasurableSet E := measurableSet_pressure_exception hf D
  let F := E.indicator (1 : Ext D × ℝ → ℝ≥0∞)
  have htest {α : Type} [MeasurableSpace α] (ν : Measure α)
      (g : α → Ext D × ℝ) (hg : Measurable g) :
      (∫⁻ x, F (g x) ∂ν) = ν (g ⁻¹' E) := by
    simpa only [F, ← indicator_comp_right, Pi.one_comp, Function.comp_apply] using
      (lintegral_indicator_one (μ := ν) (hE.preimage hg))
  -- Use the actual sum density in each section and transfer the zero bound to the cell law.
  have hcell := lintegral_cell_sum_le hf c D F (measurable_const.indicator hE) 0 fun e => by
    let g (s : ℝ) := (e, s)
    rw [htest _ g (measurable_const.prodMk measurable_id)]
    have hae := (ae_restrict_iff' (isOpen_positive_local_sum hf D e).measurableSet).mp
      (ae_pressure_on_positive hf D e)
    have hnull : volume (g ⁻¹' E) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae)
      rintro _ ⟨hp, hbad⟩ h
      exact hbad (h hp).choose_spec
    exact ((withDensity_absolutelyContinuous _ _) hnull).le
  have hsum : Measurable (fun v : V (Fin D.length) => ∑ i, v i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  let g (w : Ωπ c) := (exterior D w.val, blockSum D w.val)
  have hg : Measurable g := (measurable_fst.prodMk (hsum.comp measurable_snd)).comp
    ((pressure_coordinates (f := f) D).measurable.comp measurable_subtypeVal)
  rw [htest _ g hg, mul_zero] at hcell
  rw [ae_iff]
  refine measure_mono_null ?_ (le_antisymm hcell bot_le)
  exact fun w hw => ⟨strict_local_sum_pos hf c D w, hw⟩

end

end VarianceBound.Fluctuation
