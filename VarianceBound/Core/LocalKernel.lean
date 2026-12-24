module

public import VarianceBound.Core.LocalKernelAux
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Analysis.AffineMarginal
import VarianceBound.Analysis.MarginalSupport
import VarianceBound.Analysis.Prekopa
import VarianceBound.Fluctuation.Model.Excursion

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}

private def assembleLinear (D : LocalBlock π) : Ext D × V (Fin D.length) →ₗ[ℝ] W d n := by
  classical
  refine LinearMap.pi fun x => ?_
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · exact (LinearMap.proj (Classical.choose hx)).comp (LinearMap.snd ℝ _ _)
  · exact (LinearMap.proj ⟨x, fun i hi => hx ⟨i, hi⟩⟩).comp (LinearMap.fst ℝ _ _)

private theorem assembleLinear_apply (D : LocalBlock π) (z : Ext D × V (Fin D.length)) :
    assembleLinear D z = assemble z.1 z.2 := by
  classical
  ext x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simp [assembleLinear, assemble, hx]
  · simp [assembleLinear, assemble, hx]

private def localGap (D : LocalBlock π) (g : Exc π) : Ext D × V (Fin D.length) →ᵃ[ℝ] ℝ :=
  let coeff : W d n →ₗ[ℝ] ℝ := ∑ x : Site d n, GapCoeff g x • LinearMap.proj x
  (AffineMap.const ℝ (W d n) (gap g 0) + coeff.toAffineMap).comp (assembleLinear D).toAffineMap

private theorem localGap_apply (D : LocalBlock π) (g : Exc π)
    (z : Ext D × V (Fin D.length)) : localGap D g z = gap g (assemble z.1 z.2) := by
  rw [(excursion_affine g).1 (assemble z.1 z.2)]
  simp only [localGap, AffineMap.comp_apply, add_apply, AffineMap.const_apply,
    LinearMap.coe_toAffineMap, assembleLinear_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

private theorem isOpen_local (D : LocalBlock π) (hf : OpenDensity f) :
    IsOpen {z : Ext D × V (Fin D.length) | z.2 ∈ Feasible f D z.1} := by
  have heq :
      {z : Ext D × V (Fin D.length) | z.2 ∈ Feasible f D z.1} =
        (⋂ i : Fin D.length, (fun z : Ext D × V (Fin D.length) => z.2 i) ⁻¹' {x | 0 < f x}) ∩
        ⋂ g : ↥D.localExcursions, localGap D g.val ⁻¹' Ioi 0 := by
    ext z
    simp [Feasible, localGap_apply]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => hf.2.preimage ((continuous_apply i).comp continuous_snd)).inter
    (isOpen_iInter_of_finite fun g =>
      isOpen_Ioi.preimage (localGap D g.val).continuous_of_finiteDimensional)

private theorem convex_feasible (D : LocalBlock π) (hf : LogConcaveDensity f) (e : Ext D) :
    Convex ℝ (Feasible f D e) := by
  let eval (i : Fin D.length) : V (Fin D.length) →ₗ[ℝ] ℝ := LinearMap.proj i
  let incl : V (Fin D.length) →ᵃ[ℝ] Ext D × V (Fin D.length) :=
    (AffineMap.const ℝ _ e).prod (AffineMap.id ℝ _)
  let gmap (g : Exc π) : V (Fin D.length) →ᵃ[ℝ] ℝ := (localGap D g).comp incl
  have hg (g : Exc π) (w : V (Fin D.length)) : gmap g w = gap g (assemble e w) := by
    change localGap D g (e, w) = _
    exact localGap_apply D g (e, w)
  have heq : Feasible f D e =
      (⋂ i, eval i ⁻¹' {x | 0 < f x}) ∩ ⋂ g : ↥D.localExcursions, gmap g.val ⁻¹' Ioi 0 := by
    ext w
    simp [Feasible, eval, hg]
  rw [heq]
  have hs : Convex ℝ {x | 0 < f x} := ((lc_log hf.2.1).mp (local_site_lc hf)).1
  exact (convex_iInter fun i => hs.linear_preimage (eval i)).inter
    (convex_iInter fun g => (convex_Ioi (0 : ℝ)).affine_preimage (gmap g.val))

private def localDensity (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D) (w : V (Fin D.length)) :
    ℝ≥0∞ := (Feasible f D e).indicator (fun w => ∏ i, ENNReal.ofReal (f (w i))) w

private theorem measurable_localDensity (D : LocalBlock π) (hf : OpenDensity f) :
    Measurable (fun z : Ext D × V (Fin D.length) => localDensity f D z.1 z.2) :=
  (Finset.measurable_prod _ fun i _ =>
    hf.1.1.ennreal_ofReal.comp ((measurable_pi_apply i).comp measurable_snd)).indicator
    (isOpen_local D hf).measurableSet

private theorem lc_localDensity (D : LocalBlock π) (hf : LogConcaveDensity f) (e : Ext D) :
    LogConcave₀ (localDensity f D e) := by
  classical
  refine lc_indicator ?_ (convex_feasible D hf e)
  have hprod (S : Finset (Fin D.length)) :
      LogConcave₀ (fun w : V (Fin D.length) => ∏ i ∈ S, ENNReal.ofReal (f (w i))) := by
    induction S using Finset.induction_on with
    | empty => simp [LogConcave₀]
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact lc_mul (lc_pull (local_site_lc hf) (LinearMap.proj (R := ℝ) (φ := fun _ : Fin D.length => ℝ) i).toAffineMap) ih
  exact hprod Finset.univ

private theorem localDensity_pos (D : LocalBlock π) (e : Ext D) (w : V (Fin D.length)) :
    0 < localDensity f D e w ↔ w ∈ Feasible f D e := by
  by_cases hw : w ∈ Feasible f D e
  · rw [localDensity, indicator_of_mem hw]
    refine ⟨fun _ => hw, fun _ => ?_⟩
    exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (ENNReal.ofReal_pos.mpr (hw.1 i)).ne')
  · simp only [localDensity, indicator_of_notMem hw, lt_self_iff_false, hw]

/-- The finite product of the site laws in `sec:lift` has the product density.
This restates the private `box_law_density` in `LPP.StrictCells` for general finite indices,
and that lemma could replace this proof by reindexing the one-dimensional box if exported. -/
private theorem pi_site_density {J : Type*} [Fintype J] (hf : LogConcaveDensity f) :
    (Measure.pi fun _ : J => μf f) =
      volume.withDensity (fun w : V J => ∏ i, ENNReal.ofReal (f (w i))) := by
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  -- Compute both measures on measurable rectangles by product integration.
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ w : V J, (∏ i, ENNReal.ofReal (f (w i)))
    ∂((Measure.pi fun _ : J => (volume : Measure ℝ)).restrict (univ.pi s))) = _
  rw [Measure.restrict_pi_pi]
  have hint : Integrable (fun w : V J => ∏ i, f (w i))
      (Measure.pi fun i => volume.restrict (s i)) :=
    Integrable.fintype_prod (fun _ => hf.2.2.1.restrict)
  simp only [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hf.2.1 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => hf.2.1 _),
    integral_fintype_prod_eq_prod (fun _ : J => f),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => hf.2.1 _)]
  exact Finset.prod_congr rfl fun i _ => by
    rw [μf, withDensity_apply _ (hs i),
      ofReal_integral_eq_lintegral_ofReal hf.2.2.1.restrict (ae_of_all _ hf.2.1)]
    rfl

private theorem localMeasure_incl (D : LocalBlock π) (hf : OpenDensity f) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    (localMeasure f D e).map Subtype.val = volume.withDensity (localDensity f D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  have hs : MeasurableSet (Feasible f D e) :=
    ((isOpen_local D hf).preimage (continuous_const.prodMk continuous_id)).measurableSet
  rw [localMeasure, map_comap_subtypeVal hs, pi_site_density hf.1, restrict_withDensity hs,
    ← withDensity_indicator hs]
  rfl

private theorem length_succ (D : LocalBlock π) : D.length - 1 + 1 = D.length := by
  have := D.two
  omega

private abbrev Retained (D : LocalBlock π) := V (Fin (D.length - 1))

private def retainedSum (D : LocalBlock π) : Retained D →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := Finset.mul_sum _ _ _ |>.symm

private def splitFirst (D : LocalBlock π) : V (Fin D.length) ≃ᵐ ℝ × Retained D :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (D.length - 1 + 1) => ℝ)
    (Fin.castOrderIso (length_succ D)).symm.toEquiv).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

private theorem splitFirst_preserving (D : LocalBlock π) :
    MeasurePreserving (splitFirst D) volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (D.length - 1 + 1) => ℝ) 0).comp
    (volume_measurePreserving_piCongrLeft _ (Fin.castOrderIso (length_succ D)).symm.toEquiv)

private theorem splitFirst_symm_apply (D : LocalBlock π) (z : ℝ × Retained D) (i : Fin D.length) :
    (splitFirst D).symm z i = Fin.cons (α := fun _ => ℝ) z.1 z.2 (i.cast (length_succ D).symm) := by
  change Fin.insertNth (α := fun _ => ℝ) (0 : Fin (D.length - 1 + 1)) z.1 z.2 _ = _
  rw [Fin.insertNth_zero]
  rfl

private def fillSum (D : LocalBlock π) : ℝ × Retained D →ₗ[ℝ] V (Fin D.length) where
  toFun z i := Fin.cons (α := fun _ => ℝ) (z.1 - retainedSum D z.2) z.2
    (i.cast (length_succ D).symm)
  map_add' x y := by
    ext i
    let j := i.cast (length_succ D).symm
    change Fin.cons (α := fun _ => ℝ) ((x + y).1 - retainedSum D (x + y).2) (x + y).2 j =
      Fin.cons (α := fun _ => ℝ) (x.1 - retainedSum D x.2) x.2 j +
      Fin.cons (α := fun _ => ℝ) (y.1 - retainedSum D y.2) y.2 j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [Fin.cons_zero, Prod.fst_add, Prod.snd_add, map_add]
      ring
    · rfl
  map_smul' r x := by
    ext i
    let j := i.cast (length_succ D).symm
    change Fin.cons (α := fun _ => ℝ) ((r • x).1 - retainedSum D (r • x).2) (r • x).2 j =
      r * Fin.cons (α := fun _ => ℝ) (x.1 - retainedSum D x.2) x.2 j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [Fin.cons_zero]
      change r * x.1 - retainedSum D (r • x.2) = r * (x.1 - retainedSum D x.2)
      rw [map_smul, smul_eq_mul, mul_sub]
    · rfl

private theorem fillSum_eq (D : LocalBlock π) (z : ℝ × Retained D) :
    fillSum D z = (splitFirst D).symm (z.1 - retainedSum D z.2, z.2) :=
  (funext (splitFirst_symm_apply D (z.1 - retainedSum D z.2, z.2))).symm

private theorem sum_fillSum (D : LocalBlock π) (z : ℝ × Retained D) :
    ∑ i, fillSum D z i = z.1 := by
  rw [← (Fin.castOrderIso (length_succ D)).toEquiv.sum_comp]
  simp [fillSum, Fin.sum_univ_succ, retainedSum]

private theorem shift_splitFirst (D : LocalBlock π) (w : V (Fin D.length)) :
    ((splitFirst D w).1 + retainedSum D (splitFirst D w).2, (splitFirst D w).2) =
      (∑ i, w i, (splitFirst D w).2) := by
  ext1
  · change (splitFirst D w).1 + retainedSum D (splitFirst D w).2 = ∑ i, w i
    have h := sum_fillSum D
      ((splitFirst D w).1 + retainedSum D (splitFirst D w).2, (splitFirst D w).2)
    simpa only [fillSum_eq, add_sub_cancel_right, Prod.eta, MeasurableEquiv.symm_apply_apply]
      using h.symm
  · rfl

private theorem prod_fillSum (D : LocalBlock π) (q : ℝ → ℝ≥0∞) (z : ℝ × Retained D) :
    ∏ i, q (fillSum D z i) = q (z.1 - retainedSum D z.2) * ∏ i, q (z.2 i) := by
  rw [← (Fin.castOrderIso (length_succ D)).toEquiv.prod_comp]
  simp [fillSum, Fin.prod_univ_succ]

private def sumDensity (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (z : ℝ × Retained D) : ℝ≥0∞ :=
  localDensity f D e (fillSum D z)

private theorem measurable_fillSum (D : LocalBlock π) :
    Measurable (fun z : ℝ × Retained D => fillSum D z) := by
  have hs : Measurable (fun v : Retained D => retainedSum D v) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have he : Measurable (fun z : ℝ × Retained D => (z.1 - retainedSum D z.2, z.2)) :=
    (measurable_fst.sub (hs.comp measurable_snd)).prodMk measurable_snd
  simp only [fillSum_eq]
  exact (splitFirst D).symm.measurable.comp he

private theorem measurable_sumDensity (D : LocalBlock π) (hf : OpenDensity f) :
    Measurable (fun z : Ext D × (ℝ × Retained D) => sumDensity f D z.1 z.2) := by
  let coord (x : Ext D × (ℝ × Retained D)) : Ext D × V (Fin D.length) :=
    (x.1, fillSum D x.2)
  have hcoord : Measurable coord :=
    measurable_fst.prodMk ((measurable_fillSum D).comp measurable_snd)
  change Measurable ((fun x : Ext D × V (Fin D.length) => localDensity f D x.1 x.2) ∘ coord)
  exact (measurable_localDensity D hf).comp hcoord

private theorem section_bound (D : LocalBlock π) (hf : Normalized f)
    (e : Ext D) (s : ℝ) (v : Retained D) :
    sumDensity f D e (s, v) ≤ ∏ i, ENNReal.ofReal (f (v i)) := by
  by_cases hv : fillSum D (s, v) ∈ Feasible f D e
  · rw [sumDensity, localDensity, indicator_of_mem hv, (show (∏ i, ENNReal.ofReal (f (fillSum D (s, v) i))) =
        ENNReal.ofReal (f (s - retainedSum D v)) * ∏ i, ENNReal.ofReal (f (v i)) from
        prod_fillSum D (ENNReal.ofReal ∘ f) (s, v))]
    exact mul_le_of_le_one_left' (normalized_site_cap hf _)
  · simp [sumDensity, localDensity, hv]

private theorem lintegral_site_prod {J : Type*} [Fintype J] (hf : LogConcaveDensity f) :
    ∫⁻ w : V J, ∏ i, ENNReal.ofReal (f (w i)) = 1 := by
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure (V J))), ← withDensity_apply _ MeasurableSet.univ,
    ← pi_site_density hf, measure_univ]

private theorem lintegral_sumDensity_le (D : LocalBlock π) (hf : Normalized f) (e : Ext D) (s : ℝ) :
    (∫⁻ v, sumDensity f D e (s, v)) ≤ 1 :=
  (lintegral_mono (section_bound D hf e s)).trans_eq (lintegral_site_prod hf.1.1)

private theorem k_eq_toReal (D : LocalBlock π) (hf : Normalized f) (e : Ext D) (s : ℝ) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    k f D e s = (∫⁻ v, sumDensity f D e (s, v)).toReal := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- The finite nonnegative section and the real integral in k use the same integrand.
  let coord (v : Retained D) : Ext D × (ℝ × Retained D) := (e, s, v)
  have hcoord : Measurable coord :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun v : Retained D => sumDensity f D e (s, v)) := by
    change Measurable ((fun z : Ext D × (ℝ × Retained D) => sumDensity f D z.1 z.2) ∘ coord)
    exact (measurable_sumDensity D hf.1).comp hcoord
  have hfin : ∀ v : Retained D, sumDensity f D e (s, v) < ⊤ :=
    fun v => (section_bound D hf e s v).trans_lt
      (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ hfin)]
  change (∫ v : Retained D, ((fun u => fillSum D (s, u)) ⁻¹' Feasible f D e).indicator
      (fun u => f (s - ∑ j, u j) * ∏ j, f (u j)) v) =
    ∫ v : Retained D, (sumDensity f D e (s, v)).toReal
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  change ((fun u => fillSum D (s, u)) ⁻¹' Feasible f D e).indicator
    (fun u => f (s - ∑ j, u j) * ∏ j, f (u j)) v = (sumDensity f D e (s, v)).toReal
  by_cases hv : fillSum D (s, v) ∈ Feasible f D e
  · rw [indicator_of_mem (show v ∈ (fun u => fillSum D (s, u)) ⁻¹' Feasible f D e from hv),
      show sumDensity f D e (s, v) = localDensity f D e (fillSum D (s, v)) from rfl,
      localDensity, indicator_of_mem hv, (show (∏ i, ENNReal.ofReal (f (fillSum D (s, v) i))) =
        ENNReal.ofReal (f (s - retainedSum D v)) * ∏ i, ENNReal.ofReal (f (v i)) from
        prod_fillSum D (ENNReal.ofReal ∘ f) (s, v))]
    simp [retainedSum, ENNReal.toReal_mul, ENNReal.toReal_prod, hf.1.1.2.1]
  · rw [indicator_of_notMem (show v ∉ (fun u => fillSum D (s, u)) ⁻¹' Feasible f D e from hv),
      show sumDensity f D e (s, v) = localDensity f D e (fillSum D (s, v)) from rfl,
      localDensity, indicator_of_notMem hv, ENNReal.toReal_zero]

private theorem fillSum_sum (D : LocalBlock π) (w : V (Fin D.length)) :
    fillSum D (∑ i, w i, (splitFirst D w).2) = w := by
  rw [← shift_splitFirst]
  rw [fillSum_eq, add_sub_cancel_right, Prod.eta, MeasurableEquiv.symm_apply_apply]

private theorem measurable_sumDensity_fixed (D : LocalBlock π) (hf : OpenDensity f) (e : Ext D) :
    Measurable (sumDensity f D e) := by
  let coord (z : ℝ × Retained D) : Ext D × (ℝ × Retained D) := (e, z)
  have hcoord : Measurable coord := measurable_const.prodMk measurable_id
  change Measurable ((fun z : Ext D × (ℝ × Retained D) => sumDensity f D z.1 z.2) ∘ coord)
  exact (measurable_sumDensity D hf).comp hcoord

private theorem splitFirst_law (D : LocalBlock π) (e : Ext D) :
    (volume.withDensity (localDensity f D e)).map (splitFirst D) =
      volume.withDensity (localDensity f D e ∘ (splitFirst D).symm) := by
  let split : V (Fin D.length) ≃ᵐ ℝ × Retained D := splitFirst D
  let p : ℝ × Retained D → ℝ≥0∞ := localDensity f D e ∘ split.symm
  change (volume.withDensity (localDensity f D e)).map split = volume.withDensity p
  -- Splitting off the first site reindexes product Lebesgue measure.
  refine Measure.ext fun t ht => ?_
  rw [MeasurableEquiv.map_apply, withDensity_apply _ (split.measurable ht), withDensity_apply _ ht,
    ← lintegral_indicator (split.measurable ht), ← lintegral_indicator ht]
  refine Eq.trans (lintegral_congr ?_)
    ((splitFirst_preserving D).lintegral_map_equiv (t.indicator p) split).symm
  intro w
  by_cases hw : split w ∈ t
  · rw [indicator_of_mem (show w ∈ split ⁻¹' t from hw), indicator_of_mem hw]
    simp only [p, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  · rw [indicator_of_notMem (show w ∉ split ⁻¹' t from hw), indicator_of_notMem hw]

private def addRetained (D : LocalBlock π) (z : ℝ × Retained D) : ℝ × Retained D :=
  (z.1 + retainedSum D z.2, z.2)

private theorem addRetained_law (D : LocalBlock π) (hf : OpenDensity f) (e : Ext D) :
    (volume.withDensity (localDensity f D e ∘ (splitFirst D).symm)).map (addRetained D) =
      volume.withDensity (sumDensity f D e) := by
  let p : ℝ × Retained D → ℝ≥0∞ := localDensity f D e ∘ (splitFirst D).symm
  let incl (w : V (Fin D.length)) : Ext D × V (Fin D.length) := (e, w)
  have hincl : Measurable incl := measurable_const.prodMk measurable_id
  have hm : Measurable (localDensity f D e) := by
    change Measurable ((fun x : Ext D × V (Fin D.length) => localDensity f D x.1 x.2) ∘ incl)
    exact (measurable_localDensity D hf).comp hincl
  have hp : Measurable p := hm.comp (splitFirst D).symm.measurable
  -- The sum shear has unit Jacobian .
  calc
    (volume.withDensity p).map (addRetained D) =
        volume.withDensity (fun z => p (z.1 - retainedSum D z.2, z.2)) :=
      map_sum_coordinate p hp (retainedSum D).toAffineMap
    _ = _ := by
      congr 1
      funext z
      exact congrArg (localDensity f D e) (fillSum_eq D z).symm

private theorem sumDensity_law (D : LocalBlock π) (hf : OpenDensity f) (e : Ext D) :
    (volume.withDensity (localDensity f D e)).map (fun w => ∑ i, w i) =
      volume.withDensity (fun s => ∫⁻ v, sumDensity f D e (s, v)) := by
  let split : V (Fin D.length) ≃ᵐ ℝ × Retained D := splitFirst D
  have hretained : Measurable (fun v : Retained D => retainedSum D v) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hshift : Measurable (addRetained D) :=
    (measurable_fst.add (hretained.comp measurable_snd)).prodMk measurable_snd
  have hsum : (fun w : V (Fin D.length) => ∑ i, w i) = Prod.fst ∘ addRetained D ∘ split :=
    funext fun w => (congrArg Prod.fst (shift_splitFirst D w)).symm
  have hsplit : (volume.withDensity (localDensity f D e)).map split =
      volume.withDensity (localDensity f D e ∘ split.symm) := splitFirst_law D e
  have hshear : (volume.withDensity (localDensity f D e ∘ split.symm)).map (addRetained D) =
      volume.withDensity (sumDensity f D e) := addRetained_law D hf e
  -- Tonelli projects the joint density in sum coordinates onto its first coordinate.
  have hproj := map_marginal (volume : Measure ℝ) (volume : Measure (Retained D))
    (sumDensity f D e) (measurable_sumDensity_fixed D hf e)
  rw [← Measure.volume_eq_prod] at hproj
  rw [hsum, ← Measure.map_map measurable_fst (hshift.comp split.measurable),
    ← Measure.map_map hshift split.measurable, hsplit, hshear]
  exact hproj

private theorem local_sum_law (D : LocalBlock π) (hf : Normalized f) (e : Ext D) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (localMeasure f D e).map (fun w => ∑ i, w.val i) =
      volume.withDensity (fun s => ∫⁻ v, sumDensity f D e (s, v)) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hsum : Measurable (fun w : V (Fin D.length) => ∑ i, w i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  have hsub : (localMeasure f D e).map Subtype.val = volume.withDensity (localDensity f D e) :=
    localMeasure_incl D hf.1 e
  show (localMeasure f D e).map ((fun w : V (Fin D.length) => ∑ i, w i) ∘ Subtype.val) = _
  rw [← Measure.map_map hsum measurable_subtypeVal, hsub]
  exact sumDensity_law D hf.1 e

private theorem measurable_k (D : LocalBlock π) (hf : Normalized f) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (fun z : Ext D × ℝ => k f D z.1 z.2) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- Parameterized integration retains joint measurability in the exterior and the sum.
  let assoc (z : (Ext D × ℝ) × Retained D) : Ext D × (ℝ × Retained D) :=
    (z.1.1, z.1.2, z.2)
  have hassoc : Measurable assoc :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hm : Measurable ((fun z : Ext D × (ℝ × Retained D) => sumDensity f D z.1 z.2) ∘ assoc) :=
    (measurable_sumDensity D hf.1).comp hassoc
  have heq : (fun z : Ext D × ℝ => k f D z.1 z.2) =
      fun z => (∫⁻ v, sumDensity f D z.1 (z.2, v)).toReal :=
    funext fun z => k_eq_toReal D hf z.1 z.2
  rw [heq]
  exact hm.lintegral_prod_right'.ennreal_toReal

private theorem positive_sumDensity (D : LocalBlock π) (hf : OpenDensity f) (e : Ext D)
    (hlc : LogConcave₀ (sumDensity f D e)) (s : ℝ) :
    (0 < ∫⁻ v, sumDensity f D e (s, v)) ↔ ∃ w ∈ Feasible f D e, ∑ i, w i = s := by
  -- Convexity applies to the open positivity set in sum coordinates.
  have hpos (z : ℝ × Retained D) : 0 < sumDensity f D e z ↔ fillSum D z ∈ Feasible f D e :=
    localDensity_pos D e _
  have ho : IsOpen {z | 0 < sumDensity f D e z} := by
    simp only [hpos]
    exact (isOpen_local D hf).preimage
      (continuous_const.prodMk (fillSum D).continuous_of_finiteDimensional)
  have hprojection := (marginal_pos (measurable_sumDensity_fixed D hf e) hlc ho).1
  change s ∈ {x | 0 < ∫⁻ v, sumDensity f D e (x, v)} ↔ _
  rw [hprojection]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fillSum D z, (hpos z).mp hz, sum_fillSum D z⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(∑ i, w i, (splitFirst D w).2), (hpos _).mpr ?_, rfl⟩
    rwa [fillSum_sum]

/-- In `sec:lift`, the actual omitted-coordinate marginal is jointly measurable,
log-concave and bounded by one. Its positive set is exactly the feasible sums,
and it represents the unnormalized sum law. -/
theorem local_kernel (D : LocalBlock π) (hf : Normalized f) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Measurable (fun z : Ext D × ℝ => k f D z.1 z.2) ∧
    ∀ e, LogConcave₀ (ENNReal.ofReal ∘ k f D e) ∧
      (∀ s, 0 ≤ k f D e s ∧ k f D e s ≤ 1) ∧
      (∀ s, 0 < k f D e s ↔ ∃ w ∈ Feasible f D e, ∑ i, w i = s) ∧
      (localMeasure f D e).map (fun w => ∑ i, w.val i) =
        volume.withDensity (ENNReal.ofReal ∘ k f D e) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  refine ⟨measurable_k D hf, fun e => ?_⟩
  have hlc : LogConcave₀ (sumDensity f D e) :=
    lc_pull (lc_localDensity D hf.1.1 e) (fillSum D).toAffineMap
  have hreal (s : ℝ) :
      ENNReal.ofReal (k f D e s) = ∫⁻ v, sumDensity f D e (s, v) := by
    rw [k_eq_toReal D hf, ENNReal.ofReal_toReal]
    exact ((lintegral_sumDensity_le D hf e s).trans_lt ENNReal.one_lt_top).ne
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : ENNReal.ofReal ∘ k f D e = fun s => ∫⁻ v, sumDensity f D e (s, v) := funext hreal
    rw [heq]
    exact (prekopa (measurable_sumDensity_fixed D hf.1 e) hlc).2
  · intro s
    rw [k_eq_toReal D hf]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa only [ENNReal.ofReal_one] using lintegral_sumDensity_le D hf e s)⟩
  · intro s
    rw [← ENNReal.ofReal_pos, hreal]
    exact positive_sumDensity D hf.1 e hlc s
  · have heq : ENNReal.ofReal ∘ k f D e = fun s => ∫⁻ v, sumDensity f D e (s, v) := funext hreal
    rw [heq]
    exact local_sum_law D hf e

/-- A locally feasible vector gives a positive sum in `sec:lift`. -/
theorem local_sum_pos (hf : Normalized f) (D : LocalBlock π)
    (e : Ext D) (w : Feasible f D e) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    0 < k f D e (∑ i, w.val i) :=
  ((local_kernel D hf).2 e).2.2.1 _ |>.mpr ⟨w.val, w.property, rfl⟩

/-- The weights of the representative on its active block in `sec:lift`. -/
def localWeights (D : LocalBlock π) (w : W d n) : V (Fin D.length) :=
  fun i => w (π.val.scoredSite (D.toBlock.index i))

/-- The fixed weights in `sec:lift`. -/
def exterior (D : LocalBlock π) (w : W d n) : Ext D :=
  fun x => w x.val

/-- The active block sum in `sec:lift`. -/
def blockSum (D : LocalBlock π) (w : W d n) : ℝ :=
  ∑ i, localWeights D w i

/-- A strict-cell field gives a positive local sum in `sec:lift`, by the
`sec:condition` excursion rule. -/
theorem strict_local_sum_pos (hf : Normalized f) (c : Cell f b hn)
    (D : LocalBlock c.val) (w : Ωπ c) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    0 < k f D (exterior D w.val) (blockSum D w.val) := by
  classical
  -- Reassemble the original field, so the strict-cell gaps are the local gaps.
  have hreassemble : assemble (exterior D w.val) (localWeights D w.val) = w.val := by
    ext x
    by_cases hx : ∃ i : Fin D.length, c.val.val.scoredSite (D.toBlock.index i) = x
    · simp only [assemble, dite_eq_left hx, localWeights, Classical.choose_spec hx]
    · simp only [assemble, dite_eq_right hx, exterior]
  have hgap := (excursion_rule c.val w.val).mp w.property.2
  have hfeas : localWeights D w.val ∈ Feasible f D (exterior D w.val) :=
    ⟨fun i => w.property.1 _, fun g _ => hreassemble.symm ▸ hgap g⟩
  exact local_sum_pos hf D (exterior D w.val) ⟨localWeights D w.val, hfeas⟩

set_option linter.unusedVariables false in
/-- The factors of `eq:kernel` use adjacent height differences for the density
and boundary height differences for the strict excursion tests. -/
theorem height_kernel (D : LocalBlock π) (hf : Normalized f) :
    ∀ e (h : Fin (D.length + 1) → ℝ),
      K f D e h =
        (∏ i : Fin D.length, ENNReal.ofReal (f (h i.succ - h i.castSucc))) *
        ∏ g ∈ D.localExcursions,
          (if D.threshold e g < h (D.right g) - h (D.left g) then 1 else 0) :=
  fun _ _ => rfl

private theorem sum_height_steps {m : ℕ} (h : V (Fin (m + 1))) :
    ∑ i : Fin m, (h i.succ - h i.castSucc) = h (Fin.last m) - h 0 := by
  let H (j : ℕ) : ℝ := h ⟨min j m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  calc
    _ = ∑ j ∈ Finset.range m, (H (j + 1) - H j) := by
      apply Finset.sum_nbij Fin.val
      · intro i _
        exact Finset.mem_range.mpr i.isLt
      · intro i _ j _ he
        exact Fin.ext he
      · intro j hj
        exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
      · intro i _
        simp only [H, Nat.min_eq_left i.isLt.le, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
        rfl
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [H, Fin.last]

/-- In `eq:kernel`, the heights have the prescribed endpoints, with
the internal coordinates between them. -/
def blockHeights (D : LocalBlock π) (l r : ℝ) (u : V (Fin (D.length - 1))) :
    V (Fin (D.length + 1)) :=
  have hlen : D.length - 1 + 1 = D.length := by have := D.two; omega
  fun i => completeHeights l r u (i.cast (congrArg (· + 1) hlen).symm)

private theorem fillSum_height (D : LocalBlock π) (l r : ℝ) (u : Retained D) :
    fillSum D (r - l, retainedIncrements r u) =
      fun i => blockHeights D l r u i.succ - blockHeights D l r u i.castSucc := by
  let h := blockHeights D l r u
  let w (i : Fin D.length) := h i.succ - h i.castSucc
  have hs : ∑ i, w i = r - l := by
    rw [sum_height_steps h]
    have hr : (Fin.last D.length).cast (congrArg (· + 1) (length_succ D)).symm =
        (Fin.last (D.length - 1)).succ := Fin.ext (by have := length_succ D; simp)
    change completeHeights l r u ((Fin.last D.length).cast
      (congrArg (· + 1) (length_succ D)).symm) - l = _
    rw [hr, completeHeights, Fin.cons_succ, Fin.lastCases_last]
  have htail (j : Fin (D.length - 1)) :
      w (j.succ.cast (length_succ D)) = retainedIncrements r u j := by
    change h (j.succ.cast (length_succ D)).succ -
      h (j.succ.cast (length_succ D)).castSucc = _
    have hright : ((j.succ.cast (length_succ D)).succ).cast
        (congrArg (· + 1) (length_succ D)).symm = j.succ.succ := Fin.ext rfl
    have hleft : ((j.succ.cast (length_succ D)).castSucc).cast
        (congrArg (· + 1) (length_succ D)).symm = j.castSucc.succ := Fin.ext rfl
    simp only [h, blockHeights, hright, hleft, completeHeights, Fin.cons_succ,
      Fin.lastCases_castSucc, retainedIncrements]
  have hhead : w ((0 : Fin (D.length - 1 + 1)).cast (length_succ D)) =
      r - l - retainedSum D (retainedIncrements r u) := by
    rw [← (Fin.castOrderIso (length_succ D)).toEquiv.sum_comp] at hs
    change (∑ j : Fin (D.length - 1 + 1), w (j.cast (length_succ D))) = _ at hs
    rw [Fin.sum_univ_succ] at hs
    simp_rw [htail] at hs
    exact eq_sub_of_add_eq hs
  change fillSum D (r - l, retainedIncrements r u) = w
  ext i
  obtain ⟨j, rfl⟩ := (Fin.castOrderIso (length_succ D)).surjective i
  change Fin.cons (α := fun _ => ℝ) (r - l - retainedSum D (retainedIncrements r u))
    (retainedIncrements r u) ((j.cast (length_succ D)).cast (length_succ D).symm) =
      w (j.cast (length_succ D))
  rw [Fin.cast_cast]
  exact Fin.cases hhead.symm (fun j => (htail j).symm) j

/-- The internal-height integral in `eq:kernel` is the same actual marginal
as the omitted-coordinate integral in `sec:lift`, for any fixed endpoints. -/
theorem height_kernel_marginal (D : LocalBlock π) (hf : Normalized f) (e : Ext D) (l r : ℝ) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    (∫⁻ u : V (Fin (D.length - 1)), K f D e (blockHeights D l r u)) =
      ENNReal.ofReal (k f D e (r - l)) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- The adjacent differences identify the restricted density on each height fiber.
  have hpoint (u : Retained D) :
      K f D e (blockHeights D l r u) = sumDensity f D e (r - l, retainedIncrements r u) := by
    rw [height_kernel_restrict]
    change _ = localDensity f D e (fillSum D (r - l, retainedIncrements r u))
    rw [fillSum_height]
    rfl
  have hk := k_eq_toReal D hf e (r - l)
  have hfin := (lintegral_sumDensity_le D hf e (r - l)).trans_lt ENNReal.one_lt_top
  -- The triangular change of internal coordinates preserves Lebesgue measure.
  let coord (u : Retained D) : Ext D × (ℝ × Retained D) := (e, r - l, u)
  have hcoord : Measurable coord := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun u : Retained D => sumDensity f D e (r - l, u)) := by
    change Measurable ((fun z : Ext D × (ℝ × Retained D) => sumDensity f D z.1 z.2) ∘ coord)
    exact (measurable_sumDensity D hf.1).comp hcoord
  rw [hk, ENNReal.ofReal_toReal hfin.ne]
  calc
    _ = ∫⁻ u, sumDensity f D e (r - l, retainedIncrements r u) := lintegral_congr hpoint
    _ = _ := (retainedIncrements_preserving r).lintegral_comp hm

end

end VarianceBound.Fluctuation
