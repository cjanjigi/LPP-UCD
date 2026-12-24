module

public import VarianceBound.Common.PlanDefsAux
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Analysis.AffineMarginal
import VarianceBound.Core.QuantileChartLawAux

@[expose] public section

open Function MeasureTheory Measure Set
open scoped ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

namespace QuantileChart

variable {D : LocalBlock π}

private theorem length_succ (D : LocalBlock π) : D.length - 1 + 1 = D.length := by
  have := D.two
  omega

/-- Restore the omitted first weight from the fixed sum used in `eq:kernel`
and `eq:ratio`. The other weights are the Lebesgue coordinates of the slice. -/
def fillSum (D : LocalBlock π) (s : ℝ) (v : V (Fin (D.length - 1))) : V (Fin D.length) :=
  Fin.cons (α := fun _ => ℝ) (s - ∑ i, v i) v ∘
    Fin.cast (by have := D.two; omega : D.length = D.length - 1 + 1)

private def splitFirst (D : LocalBlock π) : V (Fin D.length) ≃ᵐ ℝ × V (Fin (D.length - 1)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (D.length - 1 + 1) => ℝ)
    (Fin.castOrderIso (length_succ D)).symm.toEquiv).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

private theorem sum_fillSum (s : ℝ) (v : V (Fin (D.length - 1))) :
    ∑ i, fillSum D s v i = s := by
  rw [← (Fin.castOrderIso (length_succ D)).toEquiv.sum_comp]
  simp [fillSum, Function.comp_apply, Fin.sum_univ_succ]

private theorem splitFirst_symm_fill (s : ℝ) (v : V (Fin (D.length - 1))) :
    (splitFirst D).symm (s - ∑ i, v i, v) = fillSum D s v := by
  funext i
  change Fin.insertNth (α := fun _ => ℝ) (0 : Fin (D.length - 1 + 1)) (s - ∑ i, v i) v (i.cast (length_succ D).symm) =
    Fin.cons (α := fun _ => ℝ) (s - ∑ i, v i) v (i.cast (length_succ D).symm)
  rw [Fin.insertNth_zero]
  rfl

private theorem measurable_fillSum :
    Measurable (fun z : ℝ × V (Fin (D.length - 1)) => fillSum D z.1 z.2) := by
  simp_rw [← splitFirst_symm_fill]
  exact (splitFirst D).symm.measurable.comp
    ((measurable_fst.sub (Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd)

private def heightSteps (h : HeightState D) : V (Fin D.length) :=
  fun i => h i.succ - h i.castSucc

private theorem measurable_heightSteps : Measurable (heightSteps (D := D)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i.succ).sub (measurable_pi_apply i.castSucc)

private theorem prefix_zero (w : V (Fin D.length)) : «prefix» w 0 = 0 := by
  simp [«prefix»]

private theorem prefix_last (w : V (Fin D.length)) : «prefix» w (Fin.last D.length) = ∑ i, w i := by
  unfold «prefix»
  rw [Finset.filter_true_of_mem fun i _ => i.isLt]

private theorem heightSteps_prefix (w : V (Fin D.length)) : heightSteps («prefix» w) = w := by
  funext i
  have hfilter : Finset.univ.filter (fun j : Fin D.length => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin D.length => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj]
    omega
  have hi : i ∉ Finset.univ.filter (fun j : Fin D.length => j.val < i.castSucc.val) := by simp
  simp only [heightSteps, «prefix», hfilter, Finset.sum_insert hi, add_sub_cancel_right]

/-- The telescope used in `lem:lift`, also used as the private `prefix_increments`. -/
private theorem prefix_heightSteps (h : HeightState D) (j : Fin (D.length + 1)) :
    «prefix» (heightSteps h) j = h j - h 0 := by
  let H (k : ℕ) := h ⟨min k D.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  calc
    _ = ∑ k ∈ Finset.range j.val, (H (k + 1) - H k) := by
      unfold «prefix»
      apply Finset.sum_nbij Fin.val
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i _ k _ hik
        exact Fin.ext hik
      · intro k hk
        have hkj := Finset.mem_range.mp hk
        let i : Fin D.length := ⟨k, hkj.trans_le (Nat.le_of_lt_succ j.isLt)⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
      · intro i _
        simp only [heightSteps, H, Nat.min_eq_left i.isLt.le,
          Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
        rfl
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp only [H, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt), Nat.zero_min]
      congr 1

private theorem heightSteps_blockHeights (s : ℝ) (v : V (Fin (D.length - 1))) :
    heightSteps (blockHeights D 0 s v) = fillSum D s (retainedIncrements s v) := by
  let h := blockHeights D 0 s v
  have hl : h 0 = 0 := by simp [h, blockHeights, completeHeights]
  have hr : h (Fin.last D.length) = s := by
    change completeHeights 0 s v ((Fin.last D.length).cast _) = _
    rw [show (Fin.last D.length).cast _ = (Fin.last (D.length - 1)).succ from
      Fin.ext (by have := length_succ D; simp)]
    simp only [completeHeights, Fin.cons_succ, Fin.lastCases_last]
  have hsum : ∑ i, heightSteps h i = s := by
    rw [← prefix_last, prefix_heightSteps, hr, hl, sub_zero]
  have htail (j : Fin (D.length - 1)) :
      heightSteps h (j.succ.cast (length_succ D)) = retainedIncrements s v j := by
    have hright : ((j.succ.cast (length_succ D)).succ).cast
        (congrArg (· + 1) (length_succ D)).symm = j.succ.succ := Fin.ext rfl
    have hleft : ((j.succ.cast (length_succ D)).castSucc).cast
        (congrArg (· + 1) (length_succ D)).symm = j.castSucc.succ := Fin.ext rfl
    simp only [heightSteps, h, blockHeights, hright, hleft, completeHeights, Fin.cons_succ,
      Fin.lastCases_castSucc, retainedIncrements]
  rw [← (Fin.castOrderIso (length_succ D)).toEquiv.sum_comp] at hsum
  change (∑ j : Fin (D.length - 1 + 1), heightSteps h (j.cast (length_succ D))) = s at hsum
  rw [Fin.sum_univ_succ] at hsum
  simp_rw [htail] at hsum
  funext i
  obtain ⟨j, rfl⟩ := (Fin.castOrderIso (length_succ D)).surjective i
  change heightSteps h (j.cast (length_succ D)) = Fin.cons (α := fun _ => ℝ)
    (s - ∑ i, retainedIncrements s v i) (retainedIncrements s v) ((j.cast (length_succ D)).cast (length_succ D).symm)
  rw [Fin.cast_cast]
  exact Fin.cases (eq_sub_of_add_eq hsum) htail j

private def localDensity (e : Ext D) (w : V (Fin D.length)) : ℝ≥0∞ :=
  (Feasible f D e).indicator (fun v => ∏ i, ENNReal.ofReal (f (v i))) w

private theorem kernel_steps (e : Ext D) (h : HeightState D) :
    K f D e h = localDensity (f := f) e (heightSteps h) := height_kernel_restrict D e h

private theorem localDensity_pos (e : Ext D) (w : V (Fin D.length)) :
    0 < localDensity (f := f) e w ↔ w ∈ Feasible f D e := by
  by_cases hw : w ∈ Feasible f D e
  · rw [localDensity, indicator_of_mem hw]
    exact ⟨fun _ => hw, fun _ => bot_lt_iff_ne_bot.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hw.1 i)).ne')⟩
  · simp only [localDensity, indicator_of_notMem hw, lt_self_iff_false, hw]

private theorem measurable_prefix : Measurable («prefix» (m := D.length)) := by
  apply Measurable.of_eval
  intro j
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

private theorem measurable_localDensity (hf : Normalized f) (e : Ext D) :
    Measurable (localDensity (f := f) e) := by
  have h := (measurable_kernel hf).comp (measurable_const.prodMk (measurable_prefix (D := D)) :
    Measurable (fun w => (e, «prefix» w)))
  convert h using 1
  funext w
  exact ((kernel_steps e («prefix» w)).trans (congrArg (localDensity (f := f) e)
    (heightSteps_prefix w))).symm

variable [Fact (LogConcaveDensity f)]

private def sumEndpoint (hf : Normalized f) (e : Ext D) (s : Sums f D e) :
    EndpointHeights f D e := by
  refine ⟨(0, s.val), ?_⟩
  obtain ⟨w, hw, hsum⟩ := ((local_kernel D hf).2 e).2.2.1 s.val |>.mp s.property
  refine ⟨«prefix» w, prefix_zero w, (prefix_last w).trans hsum, ?_⟩
  rw [kernel_steps, heightSteps_prefix]
  exact (localDensity_pos e w).mpr hw

private theorem sumEndpoint_val (hf : Normalized f) (e : Ext D) (s : Sums f D e) :
    (sumEndpoint hf e s).val = (0, s.val) := rfl

private def toHeights (w : Local f D) :
    {z : Ext D × HeightState D // 0 < K f D z.1 z.2} :=
  ⟨(w.val.1, «prefix» w.val.2), by
    rw [kernel_steps, heightSteps_prefix]
    exact (localDensity_pos _ _).mpr w.property⟩

private def toHeightInput (hf : Normalized f) (z : ChartTarget f D) : HeightInput f D :=
  ⟨((z.val.1, (0, z.val.2.1)), z.val.2.2),
    sumEndpoint hf z.val.1 ⟨z.val.2.1, z.property⟩, sumEndpoint_val hf _ _⟩

private def chartForward (hf : Normalized f) (w : Local f D) : ChartTarget f D :=
  ⟨(w.val.1, ∑ i, w.val.2 i, ((heightQuantileEquiv hf) (toHeights w)).val.2),
    local_sum_pos hf D w.val.1 ⟨w.val.2, w.property⟩⟩

private def chartBackward (hf : Normalized f) (z : ChartTarget f D) : Local f D :=
  let h := (heightQuantileEquiv hf).symm (toHeightInput hf z)
  ⟨(z.val.1, heightSteps h.val.2), (localDensity_pos z.val.1 _).mp
    ((kernel_steps z.val.1 h.val.2) ▸ h.property)⟩

private theorem chartBackward_sample (hf : Normalized f) (z : ChartTarget f D)
    (a : EndpointHeights f D z.val.1) (ha : a.val = (0, z.val.2.1)) :
    (chartBackward hf z).val.2 = heightSteps (sampledHeights hf a z.val.2.2).val := by
  have he : a = ⟨(toHeightInput hf z).val.1.2,
      (toHeightInput hf z).property.choose_spec ▸ (toHeightInput hf z).property.choose.property⟩ :=
    Subtype.ext ha
  rw [he]
  rfl

private theorem chartBackward_sum (hf : Normalized f) (z : ChartTarget f D) :
    ∑ i, (chartBackward hf z).val.2 i = z.val.2.1 := by
  let a := sumEndpoint hf z.val.1 ⟨z.val.2.1, z.property⟩
  have ha := sumEndpoint_val hf z.val.1 ⟨z.val.2.1, z.property⟩
  obtain ⟨hl, hr⟩ := sampledHeights_ends hf a z.val.2.2
  rw [chartBackward_sample hf z a ha, ← prefix_last, prefix_heightSteps, hl, hr, ha, sub_zero]

private def chartEquiv (hf : Normalized f) : Local f D ≃ᵐ ChartTarget f D where
  toFun := chartForward hf
  invFun := chartBackward hf
  left_inv w := by
    have he : toHeightInput hf (chartForward hf w) = heightQuantileEquiv hf (toHeights w) := by
      apply Subtype.ext
      exact Prod.ext (Prod.ext rfl (Prod.ext (prefix_zero _).symm (prefix_last _).symm)) rfl
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change heightSteps ((heightQuantileEquiv hf).symm (toHeightInput hf (chartForward hf w))).val.2 = _
    rw [he, MeasurableEquiv.symm_apply_apply]
    exact heightSteps_prefix _
  right_inv z := by
    let h := (heightQuantileEquiv hf).symm (toHeightInput hf z)
    have hl : h.val.2 0 = 0 := (sampledHeights_ends hf _ _).1
    have he : toHeights (chartBackward hf z) = h := by
      apply Subtype.ext
      exact Prod.ext rfl (funext fun j => by
        change «prefix» (heightSteps h.val.2) j = h.val.2 j
        rw [prefix_heightSteps, hl, sub_zero])
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (chartBackward_sum hf z) ?_)
    change ((heightQuantileEquiv hf) (toHeights (chartBackward hf z))).val.2 = _
    rw [he, MeasurableEquiv.apply_symm_apply]
    rfl
  measurable_toFun := by
    have hm : Measurable (toHeights (f := f) (D := D)) :=
      (((measurable_fst : Measurable (Prod.fst : Ext D × V (Fin D.length) → Ext D)).prodMk
        (measurable_prefix.comp measurable_snd)).comp measurable_subtypeVal).subtype_mk
    apply Measurable.subtype_mk
    exact (measurable_fst.comp measurable_subtypeVal).prodMk
      (((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).comp
        (measurable_snd.comp measurable_subtypeVal)).prodMk
        (measurable_snd.comp (measurable_subtypeVal.comp ((heightQuantileEquiv hf).measurable.comp hm))))
  measurable_invFun := by
    have hi : Measurable (toHeightInput hf (D := D)) := by
      apply Measurable.subtype_mk
      exact ((measurable_fst.prodMk (measurable_const.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)).comp
        measurable_subtypeVal
    apply Measurable.subtype_mk
    exact (measurable_fst.comp measurable_subtypeVal).prodMk
      (measurable_heightSteps.comp (measurable_snd.comp
        (measurable_subtypeVal.comp ((heightQuantileEquiv hf).symm.measurable.comp hi))))

private def fiberEquiv (hf : Normalized f) (e : Ext D) :
    Feasible f D e ≃ᵐ Sums f D e × Quantiles D where
  toFun w :=
    let z := chartForward hf ⟨(e, w.val), w.property⟩
    (⟨z.val.2.1, z.property⟩, z.val.2.2)
  invFun su :=
    let w := chartBackward hf ⟨(e, su.1.val, su.2), su.1.property⟩
    ⟨w.val.2, w.property⟩
  left_inv w := Subtype.ext (congrArg (fun x : Local f D => x.val.2)
    ((chartEquiv hf).symm_apply_apply ⟨(e, w.val), w.property⟩))
  right_inv su := by
    have he := (chartEquiv hf).apply_symm_apply ⟨(e, su.1.val, su.2), su.1.property⟩
    exact Prod.ext (Subtype.ext (congrArg (fun z : ChartTarget f D => z.val.2.1) he))
      (congrArg (fun z : ChartTarget f D => z.val.2.2) he)
  measurable_toFun := by
    let incl (w : Feasible f D e) : Local f D := ⟨(e, w.val), w.property⟩
    have hi : Measurable incl := (measurable_const.prodMk measurable_subtypeVal).subtype_mk
    have hm := measurable_subtypeVal.comp ((chartEquiv hf).measurable.comp hi)
    exact ((measurable_fst.comp (measurable_snd.comp hm)).subtype_mk).prodMk
      (measurable_snd.comp (measurable_snd.comp hm))
  measurable_invFun := by
    let incl (su : Sums f D e × Quantiles D) : ChartTarget f D :=
      ⟨(e, su.1.val, su.2), su.1.property⟩
    have hi : Measurable incl := (measurable_const.prodMk
      ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd)).subtype_mk
    exact (measurable_snd.comp (measurable_subtypeVal.comp
      ((chartEquiv hf).symm.measurable.comp hi))).subtype_mk

/-- Use the same product-density identity as the private kernel
`pi_site_density`, here before disintegrating over the sum. -/
private theorem pi_site_density (hf : Normalized f) :
    (Measure.pi fun _ : Fin D.length => μf f) =
      volume.withDensity (fun w : V (Fin D.length) => ∏ i, ENNReal.ofReal (f (w i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ w : V (Fin D.length), (∏ i, ENNReal.ofReal (f (w i)))
    ∂((Measure.pi fun _ : Fin D.length => (volume : Measure ℝ)).restrict (univ.pi s))) = _
  rw [Measure.restrict_pi_pi]
  have hint : Integrable (fun w : V (Fin D.length) => ∏ i, f (w i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (fun _ => hf.1.1.2.2.1.restrict)
  simp only [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hf.1.1.2.1 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => hf.1.1.2.1 _),
    integral_fintype_prod_eq_prod (fun _ : Fin D.length => f),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => hf.1.1.2.1 _)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [μf, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal hf.1.1.2.2.1.restrict (ae_of_all _ hf.1.1.2.1)]
    rfl

omit [Fact (LogConcaveDensity f)] in
private theorem measurableSet_feasible (hf : Normalized f) (e : Ext D) :
    MeasurableSet (Feasible f D e) := by
  have he : Feasible f D e = {w | 0 < localDensity (f := f) e w} :=
    Set.ext fun w => (localDensity_pos e w).symm
  rw [he]
  exact measurableSet_lt measurable_const (measurable_localDensity hf e)

private theorem localMeasure_incl (hf : Normalized f) (e : Ext D) :
    (localMeasure f D e).map Subtype.val = volume.withDensity (localDensity (f := f) e) := by
  have hs := measurableSet_feasible hf e
  rw [localMeasure, map_comap_subtypeVal hs, pi_site_density hf, restrict_withDensity hs,
    ← withDensity_indicator hs]
  rfl

private theorem fillSum_preserving :
    MeasurePreserving (fun z : ℝ × V (Fin (D.length - 1)) => fillSum D z.1 z.2) volume volume := by
  let c : V (Fin (D.length - 1)) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  have hc (v : V (Fin (D.length - 1))) : c v = ∑ i, v i := by
    simp only [c, LinearMap.sum_apply, LinearMap.proj_apply]
  have hsplit : MeasurePreserving (splitFirst D) volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (D.length - 1 + 1) => ℝ) 0).comp
      (volume_measurePreserving_piCongrLeft _ (Fin.castOrderIso (length_succ D)).symm.toEquiv)
  -- The sum coordinate differs from the first weight by a translation on each slice.
  have hshear := map_sum_coordinate (fun _ : ℝ × V (Fin (D.length - 1)) => (1 : ℝ≥0∞))
    measurable_const (-c).toAffineMap
  change (volume.withDensity (1 : ℝ × V (Fin (D.length - 1)) → ℝ≥0∞)).map _ =
    volume.withDensity (1 : ℝ × V (Fin (D.length - 1)) → ℝ≥0∞) at hshear
  have hshift : MeasurePreserving
      (fun z : ℝ × V (Fin (D.length - 1)) => (z.1 - ∑ i, z.2 i, z.2)) volume volume := by
    constructor
    · exact (measurable_fst.sub (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd)).prodMk measurable_snd
    · simpa only [withDensity_one, LinearMap.coe_toAffineMap, LinearMap.neg_apply, ← sub_eq_add_neg,
        hc] using hshear
  exact (funext fun z : ℝ × V (Fin (D.length - 1)) => splitFirst_symm_fill (D := D) z.1 z.2) ▸
    ((hsplit.symm (splitFirst D)).comp hshift)

private theorem local_lintegral_sum (hf : Normalized f) (e : Ext D)
    (φ : V (Fin D.length) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ w : Feasible f D e, φ w.val ∂localMeasure f D e) =
      ∫⁻ s : ℝ, ∫⁻ v : V (Fin (D.length - 1)),
        localDensity (f := f) e (fillSum D s v) * φ (fillSum D s v) := by
  have hp := measurable_localDensity hf e
  rw [← lintegral_map hφ measurable_subtypeVal, localMeasure_incl hf e,
    lintegral_withDensity_eq_lintegral_mul _ hp hφ,
    ← fillSum_preserving.lintegral_comp (hp.mul hφ), Measure.volume_eq_prod]
  exact lintegral_prod _ ((hp.mul hφ).comp measurable_fillSum).aemeasurable

private theorem fiber_lintegral_at (hf : Normalized f) (e : Ext D) (s : Sums f D e)
    (φ : V (Fin D.length) → ℝ≥0∞) (hφ : Measurable φ) :
    ENNReal.ofReal (k f D e s.val) *
      (∫⁻ u, φ ((fiberEquiv hf e).symm (s, u)).val ∂uniformCube D) =
      ∫⁻ v : V (Fin (D.length - 1)),
        localDensity (f := f) e (fillSum D s.val v) * φ (fillSum D s.val v) := by
  let a := sumEndpoint hf e s
  have ha : a.val = (0, s.val) := sumEndpoint_val hf e s
  -- Integrate the height sample with both endpoints held fixed.
  have h := sampledHeights_lintegral hf a (φ ∘ heightSteps) (hφ.comp measurable_heightSteps)
  simp only [ha, sub_zero, Function.comp_apply] at h
  have hinv (u : Quantiles D) :
      ((fiberEquiv hf e).symm (s, u)).val = heightSteps (sampledHeights hf a u).val :=
    chartBackward_sample hf ⟨(e, s.val, u), s.property⟩ a ha
  simp_rw [hinv]
  rw [h]
  -- Retained increments preserve volume on this same fixed sum.
  have hm : Measurable (fun v : V (Fin (D.length - 1)) =>
      localDensity (f := f) e (fillSum D s.val v) * φ (fillSum D s.val v)) :=
    ((measurable_localDensity hf e).mul hφ).comp
      (measurable_fillSum.comp (measurable_const.prodMk measurable_id))
  simp_rw [kernel_steps, heightSteps_blockHeights]
  exact (retainedIncrements_preserving s.val).lintegral_comp hm

private theorem localDensity_zero_off_sums (hf : Normalized f) (e : Ext D) {s : ℝ}
    (hs : ¬ 0 < k f D e s) (v : V (Fin (D.length - 1))) :
    localDensity (f := f) e (fillSum D s v) = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply le_of_not_gt
  intro hp
  let w : Feasible f D e := ⟨fillSum D s v, (localDensity_pos e _).mp hp⟩
  have hw := local_sum_pos hf D e w
  have he : (∑ i, w.val i) = s := sum_fillSum s v
  exact hs (Eq.mp (congrArg (fun t => 0 < k f D e t) he) hw)

private theorem lintegral_on_support {A : Set ℝ} (hA : MeasurableSet A)
    (F : ℝ → ℝ≥0∞) (hF : ∀ s ∉ A, F s = 0) :
    (∫⁻ s, F s) = ∫⁻ s : A, F s.val ∂(volume : Measure ℝ).comap Subtype.val := by
  have hsupport : Function.support F ⊆ A := Function.support_subset_iff'.2 hF
  rw [lintegral_subtype_comap hA F, MeasureTheory.setLIntegral_eq_of_support_subset hsupport]

private theorem lintegral_positive_sums (hf : Normalized f) (e : Ext D)
    (φ : V (Fin D.length) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ w : Feasible f D e, φ w.val ∂localMeasure f D e) =
      ∫⁻ s : Sums f D e, (∫⁻ v : V (Fin (D.length - 1)),
        localDensity (f := f) e (fillSum D s.val v) * φ (fillSum D s.val v)) ∂sumVolume f D e := by
  let F (s : ℝ) := ∫⁻ v : V (Fin (D.length - 1)),
    localDensity (f := f) e (fillSum D s v) * φ (fillSum D s v)
  have hk : Measurable (fun s : ℝ => k f D e s) :=
    Measurable.of_uncurry_left (f := fun (a : Ext D) (s : ℝ) => k f D a s)
      (x := e) (local_kernel D hf).1
  let A : Set ℝ := {s | 0 < k f D e s}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hk
  -- The omitted-coordinate density is zero when no feasible weight has this sum.
  have hF (s : ℝ) (hs : s ∉ A) : F s = 0 := by
    have hz := localDensity_zero_off_sums hf e (s := s) hs
    simp only [F, hz, zero_mul, lintegral_zero]
  exact (local_lintegral_sum hf e φ hφ).trans (lintegral_on_support hA F hF)

private theorem fiberEquiv_lintegral (hf : Normalized f) (e : Ext D)
    (φ : V (Fin D.length) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ w : Feasible f D e, φ w.val ∂localMeasure f D e) =
      ∫⁻ z, φ ((fiberEquiv hf e).symm z).val ∂(sumMeasure f D e).prod (uniformCube D) := by
  let G (z : Sums f D e × Quantiles D) := φ ((fiberEquiv hf e).symm z).val
  let H (s : Sums f D e) := ∫⁻ u, G (s, u) ∂uniformCube D
  have hσ : SigmaFinite (uniformCube D) := by unfold uniformCube; infer_instance
  have hG : Measurable G :=
    hφ.comp (measurable_subtypeVal.comp (fiberEquiv hf e).symm.measurable)
  have hH : Measurable H := hG.lintegral_prod_right'
  have hk : Measurable (fun s : Sums f D e => ENNReal.ofReal (k f D e s.val)) :=
    ((local_kernel D hf).1.comp
      (measurable_const.prodMk measurable_subtypeVal)).ennreal_ofReal
  -- Tonelli integrates the fixed-sum law against the actual sum density.
  calc
    _ = ∫⁻ s : Sums f D e, (∫⁻ v : V (Fin (D.length - 1)),
        localDensity (f := f) e (fillSum D s.val v) * φ (fillSum D s.val v)) ∂sumVolume f D e :=
      lintegral_positive_sums hf e φ hφ
    _ = ∫⁻ s : Sums f D e, ENNReal.ofReal (k f D e s.val) * H s ∂sumVolume f D e :=
      lintegral_congr fun s => (fiber_lintegral_at hf e s φ hφ).symm
    _ = ∫⁻ s, H s ∂sumMeasure f D e :=
      (lintegral_withDensity_eq_lintegral_mul _ hk hH).symm
    _ = ∫⁻ z, G z ∂(sumMeasure f D e).prod (uniformCube D) :=
      (lintegral_prod G hG.aemeasurable).symm

private theorem fiberEquiv_law (hf : Normalized f) (e : Ext D) :
    (localMeasure f D e).map (fiberEquiv hf e) = (sumMeasure f D e).prod (uniformCube D) := by
  let E := fiberEquiv hf e
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_feasible hf e)
  apply E.symm.measurableEmbedding.map_injective
  have hcomp : E.symm ∘ E = id := E.symm_comp_self
  rw [Measure.map_map E.symm.measurable E.measurable, hcomp, Measure.map_id]
  apply hemb.map_injective
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [lintegral_map hφ measurable_subtypeVal, Measure.map_map measurable_subtypeVal E.symm.measurable,
    lintegral_map hφ (measurable_subtypeVal.comp E.symm.measurable)]
  exact fiberEquiv_lintegral hf e φ hφ

private def buildChart (hf : Normalized f) : QuantileChart f D where
  equiv := chartEquiv hf
  exterior_eq := fun _ => rfl
  sum_eq := fun _ => rfl
  fiber := fiberEquiv hf
  fiber_eq := fun _ _ => rfl
  fiber_law := fiberEquiv_law hf
  den_pos := fun _ _ x => (prefixMass_pos_fin hf x).1
  den_fin := fun _ _ x => (prefixMass_pos_fin hf x).2
  cdf := fun _ _ x => nextCDFEquiv hf x
  cdf_eq := fun _ _ x a => nextCDFEquiv_apply hf x a
  inv := fun _ _ x => (nextCDFEquiv hf x).symm
  cdf_inv := fun _ _ x => (nextCDFEquiv hf x).apply_symm_apply
  inv_cdf := fun _ _ x => (nextCDFEquiv hf x).symm_apply_apply
  heights := fun _ z u => (sampledHeights hf z u).val
  heights_ends := fun _ => sampledHeights_ends hf
  heights_feasible := fun _ z u => (sampledHeights hf z u).property
  heights_step := fun _ z u i ha => sampledHeights_step hf z u i ha.choose ha.choose_spec
  heights_mono := fun _ => sampledHeights_mono hf
  heights_add := fun _ => sampledHeights_add hf
  weights_eq := fun e s u z hz i => congrFun
    (chartBackward_sample hf ⟨(e, s.val, u), s.property⟩ z hz) i

/-- At each positive sum, the chart pushes uniform quantiles to the normalized
feasible product measure in omitted-weight coordinates. This derives the slice law for `eq:ratio` from the successive
inverses in `lem:lift` and the density in `eq:kernel`. `sampledHeights_lintegral`
gives the normalized height law, and `fiber_lintegral_at` uses
`retainedIncrements_preserving` for the retained-increment change of coordinates. -/
theorem weights_fixed_sum_law (hf : Normalized f) (τ : QuantileChart f D)
    (e : Ext D) (s : Sums f D e) :
    (uniformCube D).map (τ.weights e s) =
      ((volume : Measure (V (Fin (D.length - 1)))).withDensity
        (fun v => (Feasible f D e).indicator
          (fun w => ∏ i, ENNReal.ofReal (f (w i))) (fillSum D s.val v) /
          ENNReal.ofReal (k f D e s.val))).map (fillSum D s.val) := by
  -- Uniqueness identifies the chart used by the consumer with the constructed one.
  have he : τ = buildChart hf := (chart_subsingleton hf).allEq _ _
  subst τ
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hm : Measurable (fun v : V (Fin (D.length - 1)) => fillSum D s.val v) :=
    measurable_fillSum.comp (measurable_const.prodMk measurable_id)
  have hw : Measurable ((buildChart hf).weights e s) :=
    measurable_subtypeVal.comp ((fiberEquiv hf e).symm.measurable.comp
      (measurable_const.prodMk measurable_id))
  rw [lintegral_map hφ hw, lintegral_map hφ hm]
  change (∫⁻ u, φ ((fiberEquiv hf e).symm (s, u)).val ∂uniformCube D) =
    ∫⁻ v, φ (fillSum D s.val v) ∂volume.withDensity
      (fun v => localDensity (f := f) e (fillSum D s.val v) / ENNReal.ofReal (k f D e s.val))
  have hd : Measurable (fun v => localDensity (f := f) e (fillSum D s.val v)) :=
    (measurable_localDensity hf e).comp hm
  have ht : Measurable (fun v => φ (fillSum D s.val v)) := hφ.comp hm
  rw [lintegral_withDensity_eq_lintegral_mul _ (hd.div_const _) ht]
  have hp := ENNReal.ofReal_pos.mpr s.property
  apply (ENNReal.mul_right_inj hp.ne' ENNReal.ofReal_ne_top).mp
  rw [fiber_lintegral_at hf e s φ hφ, ← lintegral_const_mul _ ((hd.div_const _).mul ht)]
  apply lintegral_congr
  intro v
  rw [Pi.mul_apply, ← mul_assoc, ENNReal.mul_div_cancel hp.ne' ENNReal.ofReal_ne_top]

end QuantileChart

open QuantileChart in
/-- The inverse conditional CDFs in `lem:lift` determine a unique chart.
Existence uses the fixed-sum iteration and uniqueness is `QuantileChart.chart_subsingleton`. -/
theorem quantile_chart (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  exact ⟨⟨buildChart hf⟩, chart_subsingleton hf⟩

/-- Select the unique chart of `lem:lift`. -/
def quantile (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    QuantileChart f D :=
  Classical.choice (quantile_chart hf D).1

/-- The pinned measurable CDF interface for `lem:lift`, from
`QuantileChart.measurable_cdf`. -/
theorem quantile_cdf_measurable (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (τ : QuantileChart f D) (i : Fin (D.length - 1)),
      Measurable fun z : CDFInput f D i =>
        let x : FeasiblePrefix f D z.val.1.val.1 i :=
          ⟨z.val.1.val.2, z.val.1.property.choose_spec ▸ z.val.1.property.choose.property⟩
        (τ.cdf z.val.1.val.1 i x
          ⟨z.val.2, z.property.choose_spec ▸ z.property.choose.property⟩).val := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  intro τ i
  convert τ.measurable_cdf hf i using 1
  funext z
  have ha : (⟨z.val.2, z.property.choose_spec ▸ z.property.choose.property⟩ :
      NextSupport f D z.val.1.val.1 i (QuantileChart.prefixInput i z.val.1)) = z.property.choose :=
    Subtype.ext z.property.choose_spec.symm
  exact congrArg (fun a => (τ.cdf _ i (QuantileChart.prefixInput i z.val.1) a).val) ha

/-- The pinned measurable inverse interface for `lem:lift`, from
`QuantileChart.measurable_inv`. -/
theorem quantile_inv_measurable (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ (τ : QuantileChart f D) (i : Fin (D.length - 1)),
      Measurable fun z : PrefixInput f D i × Ioo (0 : ℝ) 1 =>
        let x : FeasiblePrefix f D z.1.val.1 i :=
          ⟨z.1.val.2, z.1.property.choose_spec ▸ z.1.property.choose.property⟩
        (τ.inv z.1.val.1 i x z.2).val := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  exact fun τ i => τ.measurable_inv hf i

/-- The pinned measurable height interface for `lem:lift`, from
`QuantileChart.measurable_heights`. -/
theorem quantile_heights_measurable (hf : Normalized f) (D : LocalBlock π) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∀ τ : QuantileChart f D,
      Measurable fun z : HeightInput f D =>
        τ.heights z.val.1.1
          ⟨z.val.1.2, z.property.choose_spec ▸ z.property.choose.property⟩ z.val.2 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  exact fun τ => τ.measurable_heights hf

end

end VarianceBound.Fluctuation
