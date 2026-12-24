module

public import VarianceBound.Common.PlanDefsAux
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Analysis.MarginalSupport
import VarianceBound.Core.LatticeMarginal
import VarianceBound.Core.LocalKernel

@[expose] public section

open Function MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
variable {D : LocalBlock π}

namespace QuantileChart

/-- Read the feasible prefix represented by the exterior and height state
in the joint domain of the conditional quantiles in `lem:lift`. -/
def prefixInput (i : Fin (D.length - 1)) (p : PrefixInput f D i) :
    FeasiblePrefix f D p.val.1 i :=
  ⟨p.val.2, (Classical.choose_spec p.property) ▸ (Classical.choose p.property).property⟩

private theorem mem_remaining {i : Fin (D.length - 1)} {j : Fin (D.length + 1)} :
    j ∈ remainingHeights D i ↔ i.val < j.val ∧ j.val < D.length := by
  simp only [remainingHeights, LocalBlock.internalHeights, Finset.mem_filter,
    Finset.mem_univ, true_and]
  omega

/-- At the current step in `lem:lift`, the next height is still integrated out. -/
theorem next_mem (i : Fin (D.length - 1)) : nextHeight D i ∈ remainingHeights D i := by
  apply mem_remaining.mpr
  have := i.isLt
  change i.val < i.val + 1 ∧ i.val + 1 < D.length
  omega

/-- The height indices integrated out after the current step in `lem:lift`. -/
def laterHeights (D : LocalBlock π) (i : Fin (D.length - 1)) :=
  (remainingHeights D i).erase (nextHeight D i)

/-- The next-height section of the marginal of `eq:kernel` in `lem:lift`. -/
def nextDensity (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D)
    (i : Fin (D.length - 1)) (x : HeightState D) (t : ℝ) : ℝ≥0∞ :=
  lmarginal (fun _ => (volume : Measure ℝ)) (laterHeights D i)
    (K f D e) (update x (nextHeight D i) t)

private theorem measurable_assemble_zero :
    Measurable (fun e : Ext D => assemble e 0) := by
  classical
  apply Measurable.of_eval
  intro x
  by_cases hx : ∃ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) = x
  · simpa only [assemble, dite_eq_left hx, Pi.zero_apply] using
      (measurable_const : Measurable (fun _ : Ext D => (0 : ℝ)))
  · have hm : Measurable (fun e : Ext D => e ⟨x, fun i hi => hx ⟨i, hi⟩⟩) :=
      measurable_pi_apply _
    simpa only [assemble, dite_eq_right hx] using hm

/-- The kernel in `eq:kernel` is jointly measurable in the exterior and heights. -/
theorem measurable_kernel (hf : Normalized f) :
    Measurable (fun z : Ext D × HeightState D => K f D z.1 z.2) := by
  simp_rw [height_kernel D hf]
  have h (j : Fin (D.length + 1)) :=
    (measurable_pi_apply j).comp (measurable_snd : Measurable (Prod.snd : Ext D × HeightState D → _))
  refine (Finset.measurable_prod _ fun i _ =>
    hf.1.1.1.ennreal_ofReal.comp ((h i.succ).sub (h i.castSucc))).mul ?_
  apply Finset.measurable_prod
  intro g _
  have hthreshold : Measurable (fun e : Ext D => D.threshold e g) := by
    have hscore (ρ : Rep b hn) : Measurable (score b ρ) :=
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply (ρ.val.scoredSite i)).add_const _
    exact (((hscore π).sub (hscore g.val)).comp measurable_assemble_zero).neg
  exact Measurable.ite (measurableSet_lt (hthreshold.comp measurable_fst)
    ((h (D.right g)).sub (h (D.left g)))) measurable_const measurable_const

private theorem measurable_kernel_fixed (hf : Normalized f) (e : Ext D) :
    Measurable (K f D e) :=
  (measurable_kernel hf).comp measurable_prodMk_left

private theorem measurable_param_marginal {E J : Type*} [MeasurableSpace E] [DecidableEq J]
    {F : E × V J → ℝ≥0∞} (hF : Measurable F) (S : Finset J) (j : J) :
    Measurable (fun z : (E × V J) × ℝ => lmarginal (fun _ => (volume : Measure ℝ)) S
      (fun x => F (z.1.1, x)) (update z.1.2 j z.2)) := by
  have hm : Measurable (fun z : E × V J => lmarginal (fun _ => (volume : Measure ℝ)) S
      (fun x => F (z.1, x)) z.2) :=
    (hF.comp (measurable_fst.fst.prodMk
      (measurable_updateFinset'.comp (measurable_fst.snd.prodMk
        measurable_snd)))).lintegral_prod_right'
  exact hm.comp (measurable_fst.fst.prodMk
    (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)))

/-- The parametric integral defining the section in `eq:kernel` is jointly measurable. -/
theorem measurable_nextDensity (hf : Normalized f) (i : Fin (D.length - 1)) :
    Measurable (fun z : (Ext D × HeightState D) × ℝ =>
      nextDensity f D z.1.1 i z.1.2 z.2) :=
  measurable_param_marginal (measurable_kernel hf) (laterHeights D i) (nextHeight D i)

/-- Each next-height density of `lem:lift` is measurable as a function of the next height. -/
theorem measurable_section (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : HeightState D) :
    Measurable (nextDensity f D e i x) :=
  ((measurable_kernel_fixed hf e).lmarginal (s := laterHeights D i) (fun _ => volume)).comp
    (measurable_update x)

/-- In `lem:lift`, integrating the next-height section gives the prefix mass. -/
theorem prefixMass_eq (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) :
    prefixMass f D e i x = ∫⁻ t, nextDensity f D e i x.val t :=
  lmarginal_erase _ (measurable_kernel_fixed hf e) (next_mem i) x.val

/-- In `lem:lift`, integrating the section to a cut gives the unnormalized CDF. -/
theorem cdfMass_eq (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (a : ℝ) :
    cdfMass f D e i x a = ∫⁻ t in Iic a, nextDensity f D e i x.val t := by
  unfold cdfMass
  rw [lmarginal_erase _ ((measurable_kernel_fixed hf e).ite
      (measurableSet_le (measurable_pi_apply _) measurable_const) measurable_const) (next_mem i),
    ← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr
  intro t
  change (lmarginal (fun _ => (volume : Measure ℝ)) (laterHeights D i)
    (fun h => if h (nextHeight D i) ≤ a then K f D e h else 0)
    (update x.val (nextHeight D i) t)) = _
  have ht (v : V (laterHeights D i)) :
      updateFinset (update x.val (nextHeight D i) t) _ v (nextHeight D i) = t := by
    have hi : nextHeight D i ∉ laterHeights D i := Finset.notMem_erase _ _
    simp [updateFinset_def, hi]
  by_cases hta : t ≤ a
  · simp only [mem_Iic, hta, indicator_of_mem, nextDensity, lmarginal, ht, ite_true]
  · simp only [mem_Iic, hta, not_false_eq_true, indicator_of_notMem, lmarginal, ht,
      ite_false, lintegral_zero]

private theorem measurable_cut_integral {A : Type*} [MeasurableSpace A]
    {p : A × ℝ → ℝ≥0∞} (hp : Measurable p) :
    Measurable (fun z : A × ℝ => ∫⁻ t in Iic z.2, p (z.1, t)) := by
  simp_rw [← lintegral_indicator measurableSet_Iic]
  have h : Measurable (fun w : (A × ℝ) × ℝ => p (w.1.1, w.2)) :=
    hp.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h.indicator (measurableSet_le measurable_snd measurable_fst.snd)).lintegral_prod_right'

/-- The cut mass in `lem:lift` is jointly measurable in the feasible prefix and cut. -/
theorem measurable_cut_mass (hf : Normalized f) (i : Fin (D.length - 1)) :
    Measurable (fun z : PrefixInput f D i × ℝ =>
      cdfMass f D z.1.val.1 i (prefixInput i z.1) z.2) := by
  simp_rw [cdfMass_eq hf]
  exact measurable_cut_integral ((measurable_nextDensity hf i).comp
    (measurable_subtypeVal.prodMap (measurable_id : Measurable (id : ℝ → ℝ))))

private theorem kernel_support (e : Ext D) :
    {h | 0 < K f D e h} =
      (⋂ i : Fin D.length, {h | 0 < f (h i.succ - h i.castSucc)}) ∩
      ⋂ g : ↥D.localExcursions, {h | D.threshold e g.val < h (D.right g.val) - h (D.left g.val)} := by
  classical
  ext h
  simp only [K, mem_ofPred_eq, mem_inter_iff, mem_iInter, pos_iff_ne_zero, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, ENNReal.ofReal_ne_zero_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hg g
    by_contra! hn
    exact hg g.val g.property (ite_eq_right (not_lt.mpr hn))
  · intro hg g hmem
    rw [ite_eq_left (hg ⟨g, hmem⟩)]
    exact one_ne_zero

private theorem open_kernel_support (hf : Normalized f) (e : Ext D) :
    IsOpen {h | 0 < K f D e h} := by
  rw [kernel_support]
  have h (j : Fin (D.length + 1)) : Continuous (fun x : HeightState D => x j) :=
    continuous_apply j
  exact (isOpen_iInter_of_finite fun i : Fin D.length =>
    hf.1.2.preimage ((h i.succ).sub (h i.castSucc))).inter
      (isOpen_iInter_of_finite fun g : ↥D.localExcursions =>
        isOpen_Ioi.preimage ((h (D.right g.val)).sub (h (D.left g.val))))

private theorem convex_kernel_support (hf : Normalized f) (e : Ext D) :
    Convex ℝ {h | 0 < K f D e h} := by
  rw [kernel_support]
  have hs : Convex ℝ {x | 0 < f x} := ((lc_log hf.1.1.2.1).mp (local_site_lc hf.1.1)).1
  let ev (j : Fin (D.length + 1)) : HeightState D →ₗ[ℝ] ℝ := LinearMap.proj j
  exact (convex_iInter fun i : Fin D.length =>
    hs.linear_preimage (ev i.succ - ev i.castSucc)).inter
      (convex_iInter fun g : ↥D.localExcursions =>
        (convex_Ioi (D.threshold e g.val)).linear_preimage (ev (D.right g.val) - ev (D.left g.val)))

private theorem lc_height_kernel (hf : Normalized f) (e : Ext D) : LogConcave₀ (K f D e) := by
  classical
  let q (h : HeightState D) := ∏ i : Fin D.length, ENNReal.ofReal (f (h i.succ - h i.castSucc))
  have hq (S : Finset (Fin D.length)) :
      LogConcave₀ (fun h : HeightState D => ∏ i ∈ S, ENNReal.ofReal (f (h i.succ - h i.castSucc))) := by
    induction S using Finset.induction_on with
    | empty => simp [LogConcave₀]
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      let ev (j : Fin (D.length + 1)) : HeightState D →ₗ[ℝ] ℝ := LinearMap.proj j
      exact lc_mul (lc_pull (local_site_lc hf.1.1) (ev i.succ - ev i.castSucc).toAffineMap) ih
  have heq : {h | 0 < K f D e h}.indicator q = K f D e := by
    funext h
    by_cases hh : 0 < K f D e h
    · have hg : ∀ g ∈ D.localExcursions,
          D.threshold e g < h (D.right g) - h (D.left g) := by
        have hp : h ∈ {h | 0 < K f D e h} := hh
        rw [kernel_support] at hp
        exact fun g hg => mem_iInter.mp hp.2 ⟨g, hg⟩
      have hone : (∏ g ∈ D.localExcursions,
          (if D.threshold e g < h (D.right g) - h (D.left g) then 1 else 0 : ℝ≥0∞)) = 1 :=
        Finset.prod_eq_one fun g hmem => ite_eq_left (hg g hmem)
      rw [indicator_of_mem hh, K, hone, mul_one]
    · rw [indicator_of_notMem hh, nonpos_iff_eq_zero.mp (le_of_not_gt hh)]
  rw [← heq]
  exact lc_indicator (hq Finset.univ) (convex_kernel_support hf e)

private def nextCompletion (x : HeightState D) (i : Fin (D.length - 1)) :
    ℝ × V (laterHeights D i) →ᵃ[ℝ] HeightState D where
  toFun z := updateFinset (update x (nextHeight D i) z.1) _ z.2
  linear := LinearMap.pi fun j =>
    if hj : j ∈ laterHeights D i then (LinearMap.proj ⟨j, hj⟩).comp (LinearMap.snd ℝ _ _)
    else if j = nextHeight D i then LinearMap.fst ℝ _ _ else 0
  map_vadd' p v := by
    ext j
    simp only [vadd_eq_add, updateFinset_def]
    by_cases hj : j ∈ laterHeights D i
    · simp [hj]
    · by_cases hi : j = nextHeight D i
      · subst j
        simp [hj]
      · simp [hj, hi, update_of_ne]

/-- The positive next-height section in `lem:lift` is the nonempty open convex
projection of the positivity set. Its points are exactly `NextSupport`. -/
theorem nextDensity_support (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) :
    (∀ t, 0 < nextDensity f D e i x.val t ↔
      ∃ a : NextSupport f D e i x, a.val = t) ∧
    IsOpen {t | 0 < nextDensity f D e i x.val t} ∧
    Convex ℝ {t | 0 < nextDensity f D e i x.val t} := by
  let F : ℝ × V (laterHeights D i) → ℝ≥0∞ := K f D e ∘ nextCompletion x.val i
  have hF : Measurable F :=
    (measurable_kernel_fixed hf e).comp (nextCompletion x.val i).continuous_of_finiteDimensional.measurable
  have hopen : IsOpen {z | 0 < F z} :=
    (open_kernel_support hf e).preimage (nextCompletion x.val i).continuous_of_finiteDimensional
  have hLC : LogConcave₀ F := lc_pull (lc_height_kernel hf e) (nextCompletion x.val i)
  obtain ⟨hproj, hop, hconv⟩ := marginal_pos hF hLC hopen
  have hmem (j : Fin (D.length + 1)) :
      j ∈ remainingHeights D i ↔ j = nextHeight D i ∨ j ∈ laterHeights D i := by
    rw [← Finset.insert_erase (next_mem i)]
    exact Finset.mem_insert
  refine ⟨?_, hop, hconv⟩
  · intro t
    change t ∈ {t | 0 < ∫⁻ v, F (t, v)} ↔ _
    rw [hproj]
    constructor
    · rintro ⟨⟨r, v⟩, hv, hr⟩
      change r = t at hr
      subst r
      refine ⟨⟨t, nextCompletion x.val i (t, v), hv, ?_, ?_⟩, rfl⟩
      · have hi : nextHeight D i ∉ laterHeights D i := Finset.notMem_erase _ _
        simp [nextCompletion, updateFinset_def, hi]
      · intro j hj
        have hl : j ∉ laterHeights D i := fun h => hj ((hmem j).mpr (Or.inr h))
        have hi : j ≠ nextHeight D i := fun h => hj ((hmem j).mpr (Or.inl h))
        simp [nextCompletion, updateFinset_def, hl, update_of_ne hi]
    · rintro ⟨a, ha⟩
      obtain ⟨h, hh, hnext, hfix⟩ := a.property
      have hnext' : h (nextHeight D i) = t := hnext.trans ha
      refine ⟨(t, fun j => h j), ?_, rfl⟩
      have heq : nextCompletion x.val i (t, fun j => h j) = h := by
        ext j
        by_cases hj : j ∈ laterHeights D i
        · simp [nextCompletion, updateFinset_def, hj]
        · by_cases hi : j = nextHeight D i
          · subst j
            simp [nextCompletion, updateFinset_def, hj, hnext']
          · simpa [nextCompletion, updateFinset_def, hj, update_of_ne hi] using
              (hfix j (fun h => ((hmem j).mp h).elim hi hj)).symm
      change 0 < K f D e (nextCompletion x.val i (t, fun j => h j))
      rw [heq]
      exact hh

private theorem remaining_subset (i : Fin (D.length - 1)) :
    remainingHeights D i ⊆ D.internalHeights := Finset.filter_subset _ _

/-- The normalizing mass of a feasible prefix in `lem:lift` is strictly positive and finite. -/
theorem prefixMass_pos_fin (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) :
    0 < prefixMass f D e i x ∧ prefixMass f D e i x < ⊤ := by
  have hm := measurable_section hf (e := e) (i := i) x.val
  have hp : {t | 0 < nextDensity f D e i x.val t}.Nonempty := by
    obtain ⟨h, hh, hagree⟩ := x.property
    exact ⟨h (nextHeight D i), ((nextDensity_support hf x).1 _).mpr
      ⟨⟨_, h, hh, rfl, hagree⟩, rfl⟩⟩
  refine ⟨?_, (kernel_mtp_marginal D hf e _ (remaining_subset i)).1 x.val⟩
  rw [prefixMass_eq hf x, lintegral_pos_iff_support hm]
  have hS : Function.support (nextDensity f D e i x.val) =
      {t | 0 < nextDensity f D e i x.val t} := by
    ext t
    exact pos_iff_ne_zero.symm
  rw [hS]
  exact ((nextDensity_support hf x).2.1.measure_pos_iff volume).mpr hp

private theorem section_cross_product (hf : Normalized f) (e : Ext D)
    (i : Fin (D.length - 1)) {x y : HeightState D} (hxy : x ≤ y) {a b : ℝ} (hab : a ≤ b) :
    nextDensity f D e i x b * nextDensity f D e i y a ≤
      nextDensity f D e i x a * nextDensity f D e i y b := by
  have hsub : laterHeights D i ⊆ D.internalHeights :=
    (Finset.erase_subset _ _).trans (remaining_subset i)
  have h := (kernel_mtp_marginal D hf e _ hsub).2
    (update x (nextHeight D i) b) (update y (nextHeight D i) a)
  have hmin : update x (nextHeight D i) b ⊓ update y (nextHeight D i) a =
      update x (nextHeight D i) a := by
    funext j
    by_cases hj : j = nextHeight D i
    · subst j
      simp [Pi.inf_apply, min_eq_right hab]
    · simp [Pi.inf_apply, update_of_ne hj, min_eq_left (hxy j)]
  have hmax : update x (nextHeight D i) b ⊔ update y (nextHeight D i) a =
      update y (nextHeight D i) b := by
    funext j
    by_cases hj : j = nextHeight D i
    · subst j
      simp [Pi.sup_apply, max_eq_left hab]
    · simp [Pi.sup_apply, update_of_ne hj, max_eq_right (hxy j)]
  simpa only [hmin, hmax, nextDensity] using h

private theorem div_le_of_cut_cross {A B A' B' : ℝ≥0∞}
    (h : A' * B ≤ A * B') (h₀ : A + B ≠ 0) (ht : A + B ≠ ⊤)
    (h₀' : A' + B' ≠ 0) (ht' : A' + B' ≠ ⊤) :
    A' / (A' + B') ≤ A / (A + B) := by
  have hmul : A' * (A + B) ≤ A * (A' + B') := by
    simpa only [mul_add, mul_comm A' A] using add_le_add_right h (A * A')
  apply (ENNReal.div_le_iff_le_mul (Or.inl h₀') (Or.inl ht')).mpr
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl h₀) (Or.inl ht)).mpr hmul

/-- The normalized CDF is ordered at every cut in the stochastic monotonicity
step of `lem:lift`, even when the two sections have different supports. -/
theorem cdf_order (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    {x y : FeasiblePrefix f D e i} (hxy : x.val ≤ y.val) (c : ℝ) :
    cdfMass f D e i y c / prefixMass f D e i y ≤
      cdfMass f D e i x c / prefixMass f D e i x := by
  let p := nextDensity f D e i x.val
  let q := nextDensity f D e i y.val
  have hp : Measurable p := measurable_section hf x.val
  have hq : Measurable q := measurable_section hf y.val
  have hcut :
      (∫⁻ t in Iic c, q t) * (∫⁻ t in Ioi c, p t) ≤
        (∫⁻ t in Iic c, p t) * (∫⁻ t in Ioi c, q t) := by
    -- Integrate the cross-product across the two sides of the same cut.
    rw [← lintegral_prod_mul hq.aemeasurable hp.aemeasurable,
      ← lintegral_prod_mul hp.aemeasurable hq.aemeasurable]
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
      (measurableSet_Iic.prod measurableSet_Ioi : MeasurableSet (Iic c ×ˢ Ioi c))
    rw [Measure.prod_restrict]
    apply lintegral_mono_ae
    filter_upwards [hmem] with z hz
    exact (mul_comm (q z.1) (p z.2)).le.trans
      (section_cross_product hf e i hxy (hz.1.trans hz.2.le))
  -- Divide only by the positive finite prefix masses.
  have hx := prefixMass_pos_fin hf x
  have hy := prefixMass_pos_fin hf y
  have hsplit (g : ℝ → ℝ≥0∞) :
      (∫⁻ t in Iic c, g t) + (∫⁻ t in Ioi c, g t) = ∫⁻ t, g t := by
    simpa only [compl_Iic] using lintegral_add_compl g (measurableSet_Iic (a := c))
  rw [prefixMass_eq hf x, ← hsplit p] at hx
  rw [prefixMass_eq hf y, ← hsplit q] at hy
  rw [cdfMass_eq hf x, cdfMass_eq hf y, prefixMass_eq hf x, prefixMass_eq hf y,
    ← hsplit p, ← hsplit q]
  exact div_le_of_cut_cross hcut hx.1.ne' hx.2.ne hy.1.ne' hy.2.ne

/-- The unused internal heights after the first `k` updates of `lem:lift`. -/
abbrev pending (D : LocalBlock π) (k : ℕ) : Finset (Fin (D.length + 1)) :=
  D.internalHeights.filter (fun j => k < j.val)

/-- A completed boundary and initial segment admitting an extension in `lem:lift`.
The remaining coordinates of the ambient representative are ignored. -/
abbrev PrefixAt (f : ℝ → ℝ) (D : LocalBlock π) (e : Ext D) (k : ℕ) :=
  {x : HeightState D // ∃ h : HeightState D, 0 < K f D e h ∧
    ∀ j, j ∉ pending D k → h j = x j}

/-- Membership in the successive suffix of internal heights of `lem:lift`. -/
theorem mem_pending {k : ℕ} {j : Fin (D.length + 1)} :
    j ∈ pending D k ↔ k < j.val ∧ j.val < D.length := by
  simp only [pending, LocalBlock.internalHeights, Finset.mem_filter,
    Finset.mem_univ, true_and]
  omega

/-- The integrated suffix after assigning the next height of `lem:lift`. -/
theorem pending_succ (i : Fin (D.length - 1)) :
    pending D (i.val + 1) = laterHeights D i := by
  ext j
  rw [mem_pending, laterHeights, Finset.mem_erase, mem_remaining]
  have heq : j = nextHeight D i ↔ j.val = i.val + 1 := Fin.ext_iff
  rw [ne_eq, heq]
  omega

/-- The last prefix in `lem:lift` has no remaining internal heights. -/
theorem pending_last {k : ℕ} (hk : D.length - 1 ≤ k) : pending D k = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
  have := mem_pending.mp hj
  omega

/-- Feasibility of the previous prefix and its chosen next height gives feasibility
of the extended prefix in `lem:lift`. -/
def extendPrefix {e : Ext D} {i : Fin (D.length - 1)} {x : FeasiblePrefix f D e i}
    (a : NextSupport f D e i x) : PrefixAt f D e (i.val + 1) := by
  refine ⟨update x.val (nextHeight D i) a.val, ?_⟩
  obtain ⟨h, hh, ha, hfix⟩ := a.property
  refine ⟨h, hh, fun j hj => ?_⟩
  by_cases he : j = nextHeight D i
  · subst j
    simpa only [update_self] using ha
  · rw [update_of_ne he]
    apply hfix
    rw [pending_succ, laterHeights, Finset.mem_erase, not_and] at hj
    exact hj he

/-- The two marginal masses used in a cut probability in `lem:lift`
depend only on the fixed prefix and the cut. -/
theorem cut_congr {e : Ext D} {i : Fin (D.length - 1)}
    {x y : FeasiblePrefix f D e i} (hxy : ∀ j ∉ remainingHeights D i, x.val j = y.val j)
    (a : ℝ) :
    cdfMass f D e i x a = cdfMass f D e i y a ∧
      prefixMass f D e i x = prefixMass f D e i y :=
  ⟨lmarginal_congr _ _ hxy, lmarginal_congr _ _ hxy⟩

private theorem translate_marginal {p q : HeightState D → ℝ≥0∞} (hq : Measurable q)
    (S : Finset (Fin (D.length + 1))) (x : HeightState D) (t : ℝ)
    (heq : ∀ h : HeightState D, q (fun j => h j + t) = p h) :
    lmarginal (fun _ => (volume : Measure ℝ)) S q (fun j => x j + t) =
      lmarginal (fun _ => (volume : Measure ℝ)) S p x := by
  unfold lmarginal
  let r (v : V S) := q (updateFinset (fun j => x j + t) S v)
  have hr : Measurable r := hq.comp measurable_updateFinset
  have hp := (measurePreserving_add_right (volume : Measure (V S)) (fun _ => t)).lintegral_comp hr
  change (∫⁻ v : V S, r v) = _
  rw [← hp]
  apply lintegral_congr
  intro v
  have hv : updateFinset (fun j => x j + t) S (v + fun _ => t) =
      fun j => updateFinset x S v j + t := by
    funext j
    by_cases hj : j ∈ S <;> simp [updateFinset_def, hj]
  change q (updateFinset (fun j => x j + t) S (v + fun _ => t)) = _
  rw [hv, heq]

/-- Translating both endpoints and the fixed prefix in `lem:lift` translates
the conditional CDF by the same amount because `eq:kernel` uses differences. -/
theorem cut_translate (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x y : FeasiblePrefix f D e i) (t a : ℝ) (hy : y.val = fun j => x.val j + t) :
    cdfMass f D e i y (a + t) / prefixMass f D e i y =
      cdfMass f D e i x a / prefixMass f D e i x := by
  have hK := measurable_kernel_fixed hf e
  have hshift (h : HeightState D) : K f D e (fun j => h j + t) = K f D e h := by
    simp only [K, add_sub_add_right_eq_sub]
  unfold cdfMass prefixMass
  rw [hy, translate_marginal hK _ _ _ hshift]
  congr 1
  apply translate_marginal
  · exact hK.ite (measurableSet_le (measurable_pi_apply _) measurable_const) measurable_const
  · intro h
    simp only [add_le_add_iff_right, hshift]

variable [Fact (LogConcaveDensity f)]

/-- The recursion of `lem:lift` reads the next height from any representative
of its already fixed prefix and terminal height. -/
theorem chart_next_eq (τ : QuantileChart f D) {e : Ext D}
    (s : EndpointHeights f D e) (u : Quantiles D) (i : Fin (D.length - 1))
    (x : FeasiblePrefix f D e i)
    (hx : ∀ j ∉ remainingHeights D i, (τ.heights e s u) j = x.val j) :
    (τ.inv e i x (u i)).val = τ.heights e s u (nextHeight D i) := by
  let h := τ.heights e s u
  have hp : 0 < K f D e h := τ.heights_feasible e s u
  let y : FeasiblePrefix f D e i := ⟨h, h, hp, fun _ _ => rfl⟩
  let a : NextSupport f D e i y := ⟨h (nextHeight D i), h, hp, rfl, fun _ _ => rfl⟩
  let a' : NextSupport f D e i x := ⟨a.val, h, hp, rfl, hx⟩
  have ha : h (nextHeight D i) ∈ {t | ∃ v : NextSupport f D e i y, v.val = t} :=
    ⟨a, rfl⟩
  have hae : Classical.choose ha = a := Subtype.ext (Classical.choose_spec ha)
  have hstep := τ.heights_step e s u i ha
  change τ.cdf e i y (Classical.choose ha) = u i at hstep
  rw [hae] at hstep
  have heq : τ.cdf e i x a' = τ.cdf e i y a := by
    apply Subtype.ext
    rw [τ.cdf_eq, τ.cdf_eq]
    obtain ⟨hcut, hmass⟩ := cut_congr (x := y) (y := x) hx a.val
    change (cdfMass f D e i x a.val / prefixMass f D e i x).toReal =
      (cdfMass f D e i y a.val / prefixMass f D e i y).toReal
    rw [hcut, hmass]
  rw [← hstep, ← heq, τ.inv_cdf]

private theorem positive_sum_endpoints (hf : Normalized f) (e : Ext D) (s : Sums f D e) :
    ∃ z : EndpointHeights f D e, z.val = (0, s.val) := by
  have h := height_kernel_marginal D hf e 0 s.val
  rw [sub_zero] at h
  have hp : 0 < ∫⁻ v : V (Fin (D.length - 1)), K f D e (blockHeights D 0 s.val v) :=
    h.symm ▸ ENNReal.ofReal_pos.mpr s.property
  obtain ⟨v, hv⟩ : ∃ v, 0 < K f D e (blockHeights D 0 s.val v) := by
    by_contra! hn
    have heq : (fun v => K f D e (blockHeights D 0 s.val v)) = (fun _ => 0) :=
      funext fun v => nonpos_iff_eq_zero.mp (hn v)
    rw [heq, lintegral_zero] at hp
    exact (lt_irrefl _ hp)
  refine ⟨⟨(0, s.val), blockHeights D 0 s.val v, ?_, ?_, hv⟩, rfl⟩
  · simp [blockHeights, completeHeights]
  · unfold blockHeights
    rw [show (Fin.last D.length).cast _ = (Fin.last (D.length - 1)).succ from
      Fin.ext (by simp)]
    simp [completeHeights]

/-- The conditional CDF identities in `lem:lift` determine the successive
heights and both measurable equivalences of the chart. -/
theorem chart_subsingleton (hf : Normalized f) : Subsingleton (QuantileChart f D) := by
  refine ⟨fun τ σ => ?_⟩
  -- The normalized cut formula and the inverse identities determine the first two maps.
  have hcdf : τ.cdf = σ.cdf := by
    funext e i x a
    exact Subtype.ext ((τ.cdf_eq e i x a).trans (σ.cdf_eq e i x a).symm)
  have hinv : τ.inv = σ.inv := by
    funext e i x u
    have h := σ.cdf_inv e i x u
    rw [← hcdf] at h
    exact (congrArg (τ.inv e i x) h).symm.trans (τ.inv_cdf _ _ _ _)
  -- Start with the endpoints and compare each next height at the common prefix.
  have hheights : τ.heights = σ.heights := by
    funext e z u j
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_cases h0 : j = 0
      · subst j
        exact (τ.heights_ends e z u).1.trans (σ.heights_ends e z u).1.symm
      by_cases hlast : j = Fin.last D.length
      · subst j
        exact (τ.heights_ends e z u).2.trans (σ.heights_ends e z u).2.symm
      have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun hz => h0 (Fin.ext hz)
      have hj : j.val < D.length := by
        have h := j.isLt
        have hne : j.val ≠ D.length := fun h => hlast (Fin.ext h)
        omega
      let i : Fin (D.length - 1) := ⟨j.val - 1, by omega⟩
      have hij : nextHeight D i = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      let h := τ.heights e z u
      let x : FeasiblePrefix f D e i := ⟨h, h, τ.heights_feasible e z u, fun _ _ => rfl⟩
      have hagree (r) (hr : r ∉ remainingHeights D i) : σ.heights e z u r = h r := by
        by_cases hrl : r = Fin.last D.length
        · subst r
          exact (σ.heights_ends e z u).2.trans (τ.heights_ends e z u).2.symm
        · have hn : ¬(i.val < r.val ∧ r.val < D.length) := fun hp => hr (mem_pending.mpr hp)
          have hlt : r < j := by
            have hb := r.isLt
            have hne : r.val ≠ D.length := fun he => hrl (Fin.ext he)
            change ¬(j.val - 1 < r.val ∧ r.val < D.length) at hn
            change r.val < j.val
            omega
          exact (ih r hlt).symm
      have hτ := chart_next_eq τ z u i x (fun _ _ => rfl)
      have hσ := chart_next_eq σ z u i x hagree
      rw [← hinv, hτ, hij] at hσ
      exact hσ
  -- Height differences determine the inverse fiber map at every positive sum.
  have hfiber : τ.fiber = σ.fiber := by
    funext e
    have hs : (τ.fiber e).symm = (σ.fiber e).symm := by
      apply MeasurableEquiv.ext
      funext p
      obtain ⟨s, u⟩ := p
      obtain ⟨z, hz⟩ := positive_sum_endpoints hf e s
      apply Subtype.ext
      funext i
      rw [τ.weights_eq e s u z hz, σ.weights_eq e s u z hz, hheights]
    exact congrArg MeasurableEquiv.symm hs
  -- The joint map is determined by the exterior and the same fiber map.
  have hequiv : τ.equiv = σ.equiv := by
    apply MeasurableEquiv.ext
    funext w
    apply Subtype.ext
    refine Prod.ext ((τ.exterior_eq w).trans (σ.exterior_eq w).symm) ?_
    let v : Feasible f D w.val.1 := ⟨w.val.2, w.property⟩
    have ht := τ.fiber_eq w.val.1 v
    have hs := σ.fiber_eq w.val.1 v
    rw [hfiber] at ht
    exact ht.symm.trans hs
  cases τ
  cases σ
  cases hequiv
  cases hfiber
  cases hcdf
  cases hinv
  cases hheights
  rfl

end QuantileChart
end
end VarianceBound.Fluctuation
