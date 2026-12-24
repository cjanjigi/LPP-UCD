module

public import VarianceBound.Core.QuantileChart
public import VarianceBound.Core.LocalKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import VarianceBound.Core.LatticeMarginal

@[expose] public section

open Function MeasureTheory Measure Set
open scoped ENNReal

namespace VarianceBound.Fluctuation.QuantileChart

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
variable {D : LocalBlock π}

private abbrev FeasibleHeights (e : Ext D) := {h : HeightState D // 0 < K f D e h}

private def heightEndpoints {e : Ext D} (h : FeasibleHeights (f := f) e) :
    EndpointHeights f D e :=
  ⟨(h.val 0, h.val (Fin.last D.length)), h.val, rfl, rfl, h.property⟩

private def heightPrefix {e : Ext D} (h : FeasibleHeights (f := f) e)
    (i : Fin (D.length - 1)) : FeasiblePrefix f D e i :=
  ⟨h.val, h.val, h.property, fun _ _ => rfl⟩

private def readQuantiles (hf : Normalized f) {e : Ext D}
    (h : FeasibleHeights (f := f) e) : Quantiles D :=
  fun i => nextCDFEquiv hf (heightPrefix h i)
    ⟨h.val (nextHeight D i), h.val, h.property, rfl, fun _ _ => rfl⟩

/-- Use the successive conditional inverses of `lem:lift` supplied by
`QuantileChart.exists_height_sampler`. -/
def sampledHeights (hf : Normalized f) {e : Ext D} (z : EndpointHeights f D e)
    (u : Quantiles D) : {h : HeightState D // 0 < K f D e h} :=
  ⟨(exists_height_sampler hf).choose e z u,
    ((exists_height_sampler hf).choose_spec.1 e z u).2.2.choose⟩

/-- The sampler preserves the endpoints by `QuantileChart.exists_height_sampler`
in `lem:lift`. -/
theorem sampledHeights_ends (hf : Normalized f) {e : Ext D}
    (z : EndpointHeights f D e) (u : Quantiles D) :
    (sampledHeights hf z u).val 0 = z.val.1 ∧
      (sampledHeights hf z u).val (Fin.last D.length) = z.val.2 :=
  ⟨((exists_height_sampler hf).choose_spec.1 e z u).1,
    ((exists_height_sampler hf).choose_spec.1 e z u).2.1⟩

/-- The common-quantile endpoint order from `QuantileChart.exists_height_sampler`
in `lem:lift`. -/
theorem sampledHeights_mono (hf : Normalized f) {e : Ext D}
    (z z' : EndpointHeights f D e) (hzz' : z.val ≤ z'.val) (u : Quantiles D) :
    (sampledHeights hf z u).val ≤ (sampledHeights hf z' u).val :=
  (exists_height_sampler hf).choose_spec.2.1 e z z' hzz' u

private theorem read_sampledHeights (hf : Normalized f) {e : Ext D}
    (z : EndpointHeights f D e) (u : Quantiles D) :
    readQuantiles hf (sampledHeights hf z u) = u := by
  funext i
  apply Subtype.ext
  exact (nextCDFEquiv_apply hf _ _).trans
    (((exists_height_sampler hf).choose_spec.1 e z u).2.2.choose_spec i)

private theorem nextHeight_eq_of_prefix (hf : Normalized f) {e : Ext D}
    {h : FeasibleHeights (f := f) e} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (hx : ∀ j ∉ pending D i.val, h.val j = x.val j) :
    ((nextCDFEquiv hf x).symm (readQuantiles hf h i)).val = h.val (nextHeight D i) := by
  let a : NextSupport f D e i x := ⟨h.val (nextHeight D i), h.val, h.property, rfl, hx⟩
  have hq : nextCDFEquiv hf x a = readQuantiles hf h i := by
    apply Subtype.ext
    obtain ⟨hc, hm⟩ := cut_congr (x := heightPrefix h i) (y := x) hx a.val
    simp only [readQuantiles, nextCDFEquiv_apply]
    exact congrArg ENNReal.toReal (congrArg₂ (· / ·) hc.symm hm.symm)
  rw [← hq, Equiv.symm_apply_apply]

private theorem heights_agree_before (hf : Normalized f) {e : Ext D}
    {h h' : FeasibleHeights (f := f) e} (hl : h.val 0 = h'.val 0)
    (hr : h.val (Fin.last D.length) = h'.val (Fin.last D.length))
    (k : ℕ) (hq : ∀ i : Fin (D.length - 1), i.val < k →
      readQuantiles hf h i = readQuantiles hf h' i) :
    ∀ j ∉ pending D k, h.val j = h'.val j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hj
    by_cases h₀ : j = 0
    · exact h₀ ▸ hl
    by_cases hlast : j = Fin.last D.length
    · exact hlast ▸ hr
    have hj₀ : j.val ≠ 0 := fun he => h₀ (Fin.ext he)
    have hjlast : j.val ≠ D.length := fun he => hlast (Fin.ext he)
    have hjlt := j.isLt
    have hjle : j.val ≤ k := by
      by_contra! hkj
      exact hj (mem_pending.mpr ⟨hkj, by omega⟩)
    let i : Fin (D.length - 1) := ⟨j.val - 1, by omega⟩
    have hij : nextHeight D i = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have hik : i.val < k := by dsimp [i]; omega
    have hfix (a : Fin (D.length + 1)) (ha : a ∉ pending D i.val) :
        h'.val a = (heightPrefix h i).val a := by
      by_cases halast : a = Fin.last D.length
      · exact halast ▸ hr.symm
      have hal := a.isLt
      have han : a.val ≠ D.length := fun he => halast (Fin.ext he)
      have hale : a.val ≤ i.val := by
        by_contra! hia
        exact ha (mem_pending.mpr ⟨hia, by omega⟩)
      exact (ih a (show a.val < j.val by dsimp [i] at hale; omega)
        (fun hm => (Nat.not_lt_of_ge (hale.trans hik.le)) (mem_pending.mp hm).1)).symm
    rw [← hij, ← nextHeight_eq_of_prefix hf (heightPrefix h i) (fun _ _ => rfl),
      ← nextHeight_eq_of_prefix hf (heightPrefix h i) hfix, hq i hik]

/-- Simultaneous translation of both endpoints translates the sample in
`lem:lift`, by `QuantileChart.cut_translate` and uniqueness at each prefix. -/
theorem sampledHeights_add (hf : Normalized f) {e : Ext D} (z : EndpointHeights f D e)
    (t : ℝ) (u : Quantiles D) (j : Fin (D.length + 1)) :
    (sampledHeights hf (translateEndpoints z t) u).val j = (sampledHeights hf z u).val j + t := by
  let h := sampledHeights hf z u
  let h' : FeasibleHeights (f := f) e :=
    ⟨fun a => h.val a + t, by simpa only [K, add_sub_add_right_eq_sub] using h.property⟩
  let g := sampledHeights hf (translateEndpoints z t) u
  have hq : readQuantiles hf h' = u := by
    rw [← read_sampledHeights hf z u]
    funext i
    apply Subtype.ext
    simp only [readQuantiles, nextCDFEquiv_apply]
    exact congrArg ENNReal.toReal
      (cut_translate hf (heightPrefix h i) (heightPrefix h' i) t (h.val (nextHeight D i)) rfl)
  have he₀ : g.val 0 = h'.val 0 :=
    (sampledHeights_ends hf _ u).1.trans (congrArg (· + t) (sampledHeights_ends hf z u).1).symm
  have he₁ : g.val (Fin.last D.length) = h'.val (Fin.last D.length) :=
    (sampledHeights_ends hf _ u).2.trans (congrArg (· + t) (sampledHeights_ends hf z u).2).symm
  exact heights_agree_before hf he₀ he₁ (D.length - 1)
    (fun i _ => congrFun ((read_sampledHeights hf _ u).trans hq.symm) i) j
    (by rw [pending_last (le_refl _)]; exact Finset.notMem_empty j)

private theorem measurable_readQuantiles (hf : Normalized f) :
    Measurable (fun z : {z : Ext D × HeightState D // 0 < K f D z.1 z.2} =>
      readQuantiles hf (⟨z.val.2, z.property⟩ : FeasibleHeights (f := f) z.val.1)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  let p (z : {z : Ext D × HeightState D // 0 < K f D z.1 z.2}) : PrefixInput f D i :=
    ⟨z.val, heightPrefix ⟨z.val.2, z.property⟩ i, rfl⟩
  have hp : Measurable p := measurable_subtypeVal.subtype_mk
  have ht : Measurable (fun z : {z : Ext D × HeightState D // 0 < K f D z.1 z.2} =>
      z.val.2 (nextHeight D i)) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_subtypeVal)
  have hm := (measurable_cut_mass hf i).comp (hp.prodMk ht)
  have hpMass : Measurable (fun z => prefixMass f D (p z).val.1 i (prefixInput i (p z))) := by
    simp_rw [prefixMass_eq hf]
    exact ((measurable_nextDensity hf i).lintegral_prod_right'
      (ν := (volume : Measure ℝ))).comp measurable_subtypeVal
  convert (hm.div hpMass).ennreal_toReal using 1
  funext z
  exact nextCDFEquiv_apply hf (heightPrefix ⟨z.val.2, z.property⟩ i) _

/-- The mutually inverse height and conditional quantile coordinates of `lem:lift`,
using the measurable sampler from `QuantileChart.exists_height_sampler`. -/
def heightQuantileEquiv (hf : Normalized f) :
    {z : Ext D × HeightState D // 0 < K f D z.1 z.2} ≃ᵐ HeightInput f D where
  toFun z := by
    let p : EndpointHeights f D z.val.1 :=
      ⟨(z.val.2 0, z.val.2 (Fin.last D.length)), z.val.2, rfl, rfl, z.property⟩
    refine ⟨((z.val.1, p.val), fun i => ?_), p, rfl⟩
    exact nextCDFEquiv hf ⟨z.val.2, z.val.2, z.property, fun _ _ => rfl⟩
      ⟨z.val.2 (nextHeight D i), z.val.2, z.property, rfl, fun _ _ => rfl⟩
  invFun z := by
    let p : EndpointHeights f D z.val.1.1 :=
      ⟨z.val.1.2, z.property.choose_spec ▸ z.property.choose.property⟩
    exact ⟨(z.val.1.1, (sampledHeights hf p z.val.2).val), (sampledHeights hf p z.val.2).property⟩
  left_inv z := by
    let h : FeasibleHeights (f := f) z.val.1 := ⟨z.val.2, z.property⟩
    let u := readQuantiles hf h
    obtain ⟨hl, hr⟩ := sampledHeights_ends hf (heightEndpoints h) u
    apply Subtype.ext
    refine Prod.ext rfl (funext fun j => ?_)
    exact heights_agree_before hf hl hr (D.length - 1)
      (fun i _ => congrFun (read_sampledHeights hf (heightEndpoints h) u) i) j
      (by rw [pending_last (le_refl _)]; exact Finset.notMem_empty j)
  right_inv z := by
    let p : EndpointHeights f D z.val.1.1 :=
      ⟨z.val.1.2, z.property.choose_spec ▸ z.property.choose.property⟩
    obtain ⟨hl, hr⟩ := sampledHeights_ends hf p z.val.2
    apply Subtype.ext
    exact Prod.ext (Prod.ext rfl (Prod.ext hl hr)) (read_sampledHeights hf p z.val.2)
  measurable_toFun := by
    apply Measurable.subtype_mk
    have h := measurable_snd.comp (measurable_subtypeVal :
      Measurable (Subtype.val : {z : Ext D × HeightState D // 0 < K f D z.1 z.2} → _))
    exact ((measurable_fst.comp measurable_subtypeVal).prodMk
      (((measurable_pi_apply _).comp h).prodMk ((measurable_pi_apply _).comp h))).prodMk
      (measurable_readQuantiles hf)
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact (measurable_fst.comp (measurable_fst.comp measurable_subtypeVal)).prodMk
      (exists_height_sampler hf).choose_spec.2.2

/-- At its own feasible prefix the sampled height has the specified cut
probability, by `QuantileChart.nextCDFEquiv_apply` in `lem:lift`. -/
theorem sampledHeights_step (hf : Normalized f) {e : Ext D} (z : EndpointHeights f D e)
    (u : Quantiles D) (i : Fin (D.length - 1)) :
    let h := sampledHeights hf z u
    let x : FeasiblePrefix f D e i := ⟨h.val, h.val, h.property, fun _ _ => rfl⟩
    ∀ a : NextSupport f D e i x, a.val = h.val (nextHeight D i) → nextCDFEquiv hf x a = u i := by
  intro h x a ha
  have he : a = ⟨h.val (nextHeight D i), h.val, h.property, rfl, fun _ _ => rfl⟩ :=
    Subtype.ext ha
  rw [he]
  exact congrFun (read_sampledHeights hf z u) i

private def unitVolume : Measure (Ioo (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

private instance : IsFiniteMeasure unitVolume := by
  have h := (MeasurableEmbedding.subtypeVal (s := Ioo (0 : ℝ) 1)
    measurableSet_Ioo).comap_apply (μ := (volume : Measure ℝ)) (s := univ)
  refine ⟨?_⟩
  change (volume.comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)) univ < ⊤
  rw [h, image_univ, Subtype.range_coe, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private def remainingQuantiles (D : LocalBlock π) (k : ℕ) : Finset (Fin (D.length - 1)) :=
  Finset.univ.filter fun i => k ≤ i.val

private theorem quantile_erase (i : Fin (D.length - 1)) :
    (remainingQuantiles D i.val).erase i = remainingQuantiles D (i.val + 1) := by
  ext j
  simp only [remainingQuantiles, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
  omega

private def prefixQuantiles (hf : Normalized f) {e : Ext D} (h : FeasibleHeights (f := f) e)
    (k : ℕ) (u : Quantiles D) : Quantiles D :=
  fun i => if i.val < k then readQuantiles hf h i else u i

private def completePrefix (hf : Normalized f) {e : Ext D} (h : FeasibleHeights (f := f) e)
    (k : ℕ) (u : Quantiles D) : FeasibleHeights (f := f) e :=
  sampledHeights hf (heightEndpoints h) (prefixQuantiles hf h k u)

private theorem measurable_completePrefix (hf : Normalized f) {e : Ext D}
    (h : FeasibleHeights (f := f) e) (k : ℕ) :
    Measurable (fun u => (completePrefix hf h k u).val) := by
  have hq : Measurable (prefixQuantiles hf h k) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i.val < k
    · simpa only [prefixQuantiles, ite_eq_left hi] using
        (measurable_const (a := readQuantiles hf h i) : Measurable (fun _ : Quantiles D => _))
    · simpa only [prefixQuantiles, ite_eq_right hi] using measurable_pi_apply i
  let incl (u : Quantiles D) : HeightInput f D :=
    ⟨((e, (heightEndpoints h).val), prefixQuantiles hf h k u), heightEndpoints h, rfl⟩
  have hi : Measurable incl := (measurable_const.prodMk hq).subtype_mk
  exact (measurable_snd.comp measurable_subtypeVal).comp ((heightQuantileEquiv hf).symm.measurable.comp hi)

private theorem read_completePrefix (hf : Normalized f) {e : Ext D}
    (h : FeasibleHeights (f := f) e) (k : ℕ) (u : Quantiles D) :
    readQuantiles hf (completePrefix hf h k u) = prefixQuantiles hf h k u :=
  read_sampledHeights hf _ _

private theorem completePrefix_agrees (hf : Normalized f) {e : Ext D}
    (h : FeasibleHeights (f := f) e) (k : ℕ) (u : Quantiles D) :
    ∀ j ∉ pending D k, (completePrefix hf h k u).val j = h.val j := by
  obtain ⟨hl, hr⟩ := sampledHeights_ends hf (heightEndpoints h) (prefixQuantiles hf h k u)
  refine heights_agree_before hf hl hr k fun i hi => ?_
  rw [read_sampledHeights]
  simp only [prefixQuantiles, ite_eq_left hi]

private theorem completePrefix_next (hf : Normalized f) {e : Ext D}
    (h : FeasibleHeights (f := f) e) (i : Fin (D.length - 1)) (u : Quantiles D)
    (t : Ioo (0 : ℝ) 1) :
    let g := completePrefix hf h i.val (update u i t)
    (∀ j ∉ pending D (i.val + 1), g.val j =
        update h.val (nextHeight D i) ((nextCDFEquiv hf (heightPrefix h i)).symm t).val j) ∧
      ∀ v : (j : remainingQuantiles D (i.val + 1)) → Ioo (0 : ℝ) 1,
        completePrefix hf h i.val (updateFinset (update u i t) _ v) =
          completePrefix hf g (i.val + 1) (updateFinset (update u i t) _ v) := by
  intro g
  have hfix := completePrefix_agrees hf h i.val (update u i t)
  have hq := read_completePrefix hf h i.val (update u i t)
  constructor
  · intro j hj
    by_cases hjn : j = nextHeight D i
    · subst j
      rw [update_self, ← nextHeight_eq_of_prefix hf (heightPrefix h i) hfix, hq]
      simp only [prefixQuantiles, lt_irrefl, ite_false, update_self]
    · rw [update_of_ne hjn]
      apply hfix j
      intro hm
      apply hj
      have hne : j.val ≠ i.val + 1 := fun he => hjn (Fin.ext he)
      exact mem_pending.mpr ⟨by have := (mem_pending.mp hm).1; omega, (mem_pending.mp hm).2⟩
  · intro v
    have hends : heightEndpoints g = heightEndpoints h := by
      obtain ⟨hl, hr⟩ := sampledHeights_ends hf (heightEndpoints h)
        (prefixQuantiles hf h i.val (update u i t))
      exact Subtype.ext (Prod.ext hl hr)
    unfold completePrefix
    rw [hends]
    congr 1
    funext j
    by_cases hj : j.val < i.val + 1
    · have hv : j ∉ remainingQuantiles D (i.val + 1) := by
        simpa only [remainingQuantiles, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hj
      simp only [prefixQuantiles, ite_eq_left hj, updateFinset_def, dite_eq_right hv]
      exact (congrFun hq j).symm
    · have hn : ¬j.val < i.val := fun hl => hj (hl.trans (Nat.lt_succ_self _))
      simp only [prefixQuantiles, ite_eq_right hj, ite_eq_right hn]

private theorem weighted_marginal_zero {S : Finset (Fin (D.length + 1))}
    {P T : HeightState D → ℝ≥0∞} (hP : Measurable P) (h : HeightState D)
    (hz : lmarginal (fun _ => (volume : Measure ℝ)) S P h = 0) :
    lmarginal (fun _ => (volume : Measure ℝ)) S (P * T) h = 0 := by
  have hm : Measurable (fun v : V S => P (updateFinset h S v)) :=
    hP.comp measurable_updateFinset
  have hzero := (lintegral_eq_zero_iff hm).mp hz
  unfold lmarginal
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hzero] with v hv
  change P (updateFinset h S v) * T (updateFinset h S v) = 0
  rw [show P (updateFinset h S v) = 0 from hv, zero_mul]

private theorem suffix_inverse_integral (hf : Normalized f) {e : Ext D}
    (φ : HeightState D → ℝ≥0∞) (hφ : Measurable φ) (k : ℕ) (hk : k ≤ D.length - 1)
    (h : FeasibleHeights (f := f) e) (u : Quantiles D) :
    lmarginal (fun _ => unitVolume) (remainingQuantiles D k)
      (fun v => φ (completePrefix hf h k v).val) u =
    lmarginal (fun _ => (volume : Measure ℝ)) (pending D k) (K f D e * φ) h.val /
      lmarginal (fun _ => (volume : Measure ℝ)) (pending D k) (K f D e) h.val := by
  let P := K f D e
  have hP : Measurable P := (measurable_kernel hf).comp (measurable_const.prodMk measurable_id)
  by_cases hstep : k < D.length - 1
  · let i : Fin (D.length - 1) := ⟨k, hstep⟩
    let x := heightPrefix h i
    let F (t : Ioo (0 : ℝ) 1) := ((nextCDFEquiv hf x).symm t).val
    let M := lmarginal (fun _ => (volume : Measure ℝ)) (pending D (k + 1)) (P * φ)
    let N := lmarginal (fun _ => (volume : Measure ℝ)) (pending D (k + 1)) P
    let y (t : ℝ) := update h.val (nextHeight D i) t
    let G (t : ℝ) := if 0 < N (y t) then M (y t) / N (y t) else 0
    have hM : Measurable (M ∘ y) :=
      ((hP.mul hφ).lmarginal (fun _ => (volume : Measure ℝ))).comp (measurable_update _)
    have hN : Measurable (N ∘ y) :=
      (hP.lmarginal (fun _ => (volume : Measure ℝ))).comp (measurable_update _)
    have hG : Measurable G :=
      (hM.div hN).ite (measurableSet_lt measurable_const hN) measurable_const
    have hF : Measurable F := (measurable_next_inv hf i).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun t => ((⟨(e, x.val), x, rfl⟩ : PrefixInput f D i), t)))
    have hsection (t : ℝ) : N (y t) = nextDensity f D e i x.val t := by
      change lmarginal (fun _ => (volume : Measure ℝ)) (pending D (i.val + 1)) P (y t) = _
      rw [pending_succ i]
      rfl
    have hfin (t : ℝ) : N (y t) ≠ ⊤ :=
      ((kernel_mtp_marginal D hf e _ (Finset.filter_subset _ _)).1 _).ne
    -- Fix the next uniform coordinate and apply the suffix law at the extended prefix.
    have htail (t : Ioo (0 : ℝ) 1) :
        lmarginal (fun _ => unitVolume) (remainingQuantiles D (k + 1))
          (fun v => φ (completePrefix hf h k v).val) (update u i t) = G (F t) := by
      let g := completePrefix hf h k (update u i t)
      obtain ⟨hfix, hmix⟩ := completePrefix_next hf h i u t
      have hpos : 0 < N (y (F t)) := by
        rw [hsection]
        exact ((nextDensity_support hf x).1 _).mpr ⟨(nextCDFEquiv hf x).symm t, rfl⟩
      calc
        _ = lmarginal (fun _ => unitVolume) (remainingQuantiles D (k + 1))
              (fun v => φ (completePrefix hf g (k + 1) v).val) (update u i t) := by
            apply lintegral_congr
            intro v
            exact congrArg (fun a : FeasibleHeights (f := f) e => φ a.val) (hmix v)
        _ = M g.val / N g.val := suffix_inverse_integral hf φ hφ (k + 1) hstep g (update u i t)
        _ = G (F t) := by
            change M g.val / N g.val = if 0 < N (y (F t)) then _ else _
            rw [ite_eq_left hpos]
            exact congrArg₂ (· / ·) (lmarginal_congr _ (P * φ) hfix) (lmarginal_congr _ P hfix)
    -- Change variables in the first integral using the one-coordinate law.
    have hsplit : (remainingQuantiles D k).erase i = remainingQuantiles D (k + 1) :=
      quantile_erase i
    have hi : i ∈ remainingQuantiles D k := by simp [remainingQuantiles, i]
    rw [lmarginal_erase (fun v => φ (completePrefix hf h k v).val)
      (hφ.comp (measurable_completePrefix hf h k)) hi, hsplit]
    simp_rw [htail]
    rw [← lintegral_map hG hF, show unitVolume.map F =
      volume.withDensity (fun t => nextDensity f D e i x.val t / prefixMass f D e i x)
      from next_inv_law hf x]
    rw [lintegral_withDensity_eq_lintegral_mul _ ((measurable_section hf x.val).div_const _) hG]
    -- The updated marginal cancels on its positive support. Where it vanishes,
    -- the weighted marginal also vanishes.
    have hcancel (t : ℝ) :
        (nextDensity f D e i x.val t / prefixMass f D e i x) * G t =
          M (y t) / prefixMass f D e i x := by
      rw [← hsection]
      by_cases ht : 0 < N (y t)
      · simp only [G, ite_eq_left ht]
        rw [div_eq_mul_inv, mul_right_comm,
          ENNReal.mul_div_cancel ht.ne' (hfin t), div_eq_mul_inv]
      · have hz : N (y t) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt ht)
        have hzero : M (y t) = 0 := weighted_marginal_zero hP _ hz
        simp only [G, ite_eq_right ht, mul_zero, hzero, ENNReal.zero_div]
    change (∫⁻ t, (nextDensity f D e i x.val t / prefixMass f D e i x) * G t) = _
    simp_rw [hcancel, div_eq_mul_inv]
    rw [lintegral_mul_const _ (show Measurable (fun t => M (y t)) from hM)]
    congr 1
    have hsplitH : (remainingHeights D i).erase (nextHeight D i) = pending D (k + 1) :=
      (pending_succ i).symm
    change (∫⁻ t, M (y t)) =
      lmarginal (fun _ => (volume : Measure ℝ)) (remainingHeights D i) (P * φ) h.val
    simpa only [hsplitH, M, y] using ((lmarginal_erase (μ := fun _ => (volume : Measure ℝ))
      (P * φ) (hP.mul hφ) (next_mem i) h.val).symm)
  · have he : k = D.length - 1 := by omega
    have hq : remainingQuantiles D k = ∅ := by
      simp [remainingQuantiles, he, not_le_of_gt (Fin.isLt _)]
    have hs : pending D k = ∅ := pending_last he.ge
    have hfix : completePrefix hf h k u = h :=
      Subtype.ext (funext fun j => completePrefix_agrees hf h k u j
        (hs ▸ Finset.notMem_empty j))
    rw [hq, hs, lmarginal_empty, lmarginal_empty, lmarginal_empty, hfix]
    change φ h.val = P h.val * φ h.val / P h.val
    have htop := ((kernel_mtp_marginal D hf e ∅ (Finset.empty_subset _)).1 h.val)
    rw [lmarginal_empty] at htop
    rw [mul_comm (P h.val)]
    exact (ENNReal.mul_div_cancel_right h.property.ne' htop.ne).symm
termination_by D.length - 1 - k

private def internalIndex (D : LocalBlock π) : Fin (D.length - 1) ≃ pending D 0 :=
  Equiv.ofBijective (fun i => ⟨nextHeight D i, by
    have hi := i.isLt
    exact mem_pending.mpr (show 0 < i.val + 1 ∧ i.val + 1 < D.length by omega)⟩) (by
    constructor
    · intro i j hij
      have h := congrArg (fun a : pending D 0 => a.val.val) hij
      exact Fin.ext (Nat.add_right_cancel (show i.val + 1 = j.val + 1 from h))
    · intro j
      obtain ⟨hj₀, hj₁⟩ := mem_pending.mp j.property
      refine ⟨⟨j.val.val - 1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      change j.val.val - 1 + 1 = j.val.val
      omega)

private theorem initial_marginal (g : HeightState D → ℝ≥0∞) (h : HeightState D) :
    lmarginal (fun _ => (volume : Measure ℝ)) (pending D 0) g h =
      ∫⁻ v : V (Fin (D.length - 1)), g (blockHeights D (h 0) (h (Fin.last D.length)) v) := by
  let I := internalIndex D
  let E := MeasurableEquiv.piCongrLeft (fun _ : pending D 0 => ℝ) I
  have hpres : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft _ I
  unfold lmarginal
  refine (hpres.lintegral_map_equiv (fun v => g (updateFinset h (pending D 0) v)) E).trans ?_
  apply lintegral_congr
  intro v
  congr 1
  funext j
  have hlen : D.length - 1 + 1 = D.length := by have := D.two; omega
  by_cases hj : j ∈ pending D 0
  · let i := I.symm ⟨j, hj⟩
    have hie : I i = ⟨j, hj⟩ := I.apply_symm_apply _
    have hji : j = nextHeight D i := (congrArg Subtype.val hie).symm
    simp only [updateFinset_def, dite_eq_left hj]
    have hEi : E v ⟨j, hj⟩ = v i := by
      rw [← hie]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) I v i
    rw [hEi]
    rw [hji]
    have hcast : (nextHeight D i).cast (congrArg (· + 1) hlen).symm = i.castSucc.succ :=
      Fin.ext rfl
    simp only [blockHeights, hcast, completeHeights, Fin.cons_succ, Fin.lastCases_castSucc]
  · simp only [updateFinset_def, dite_eq_right hj]
    have hj' := j.isLt
    have hbound : j.val = 0 ∨ j.val = D.length := by
      by_contra! h
      exact hj (mem_pending.mpr ⟨by omega, by omega⟩)
    rcases hbound with h₀ | hlast
    · have he : j = 0 := Fin.ext h₀
      subst j
      simp only [blockHeights, Fin.cast_zero, completeHeights, Fin.cons_zero]
    · have he : j = Fin.last D.length := Fin.ext hlast
      subst j
      have hcast : (Fin.last D.length).cast (congrArg (· + 1) hlen).symm =
          (Fin.last (D.length - 1)).succ := Fin.ext hlen.symm
      simp only [blockHeights, hcast, completeHeights, Fin.cons_succ, Fin.lastCases_last]

/-- The successive conditional inverse laws of `QuantileChart.next_inv_law`
give the normalized internal-height law in `lem:lift` and `eq:kernel`.
The formula keeps the feasible endpoint marginal as a factor. -/
theorem sampledHeights_lintegral (hf : Normalized f) {e : Ext D}
    (z : EndpointHeights f D e) (φ : HeightState D → ℝ≥0∞) (hφ : Measurable φ) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ENNReal.ofReal (k f D e (z.val.2 - z.val.1)) *
      (∫⁻ u, φ (sampledHeights hf z u).val ∂uniformCube D) =
      ∫⁻ v : V (Fin (D.length - 1)),
        K f D e (blockHeights D z.val.1 z.val.2 v) * φ (blockHeights D z.val.1 z.val.2 v) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨h, hl, hr, hh⟩ := z.property
  let g : FeasibleHeights (f := f) e := ⟨h, hh⟩
  let i : Fin (D.length - 1) := ⟨0, by have := D.two; omega⟩
  let u : Quantiles D := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
  have hz : heightEndpoints g = z := Subtype.ext (Prod.ext hl hr)
  have huniv : remainingQuantiles D 0 = Finset.univ := by simp [remainingQuantiles]
  have hm := suffix_inverse_integral hf φ hφ 0 (Nat.zero_le _) g u
  have hsam (v : Quantiles D) : completePrefix hf g 0 v = sampledHeights hf z v := by
    unfold completePrefix
    rw [hz, show prefixQuantiles hf g 0 v = v from funext fun j => ite_eq_right (Nat.not_lt_zero _)]
  simp_rw [huniv, lmarginal_univ, hsam, initial_marginal] at hm
  change (∫⁻ v, φ (sampledHeights hf z v).val ∂uniformCube D) = _ at hm
  simp only [g, hl, hr, Pi.mul_apply, height_kernel_marginal D hf] at hm
  have hden : 0 < ENNReal.ofReal (k f D e (z.val.2 - z.val.1)) := by
    have hp := (prefixMass_pos_fin hf (heightPrefix g i)).1
    change 0 < lmarginal (fun _ => (volume : Measure ℝ)) (pending D 0) (K f D e) h at hp
    simpa only [initial_marginal, hl, hr, height_kernel_marginal D hf] using hp
  rw [hm, ENNReal.mul_div_cancel hden.ne' ENNReal.ofReal_ne_top]

end

end VarianceBound.Fluctuation.QuantileChart
