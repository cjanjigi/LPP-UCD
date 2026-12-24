module

public import VarianceBound.Core.QuantileChartAux
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF

@[expose] public section

open Function MeasureTheory Measure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ}
variable {D : LocalBlock π}

namespace QuantileChart

private theorem measurable_prefix_mass (hf : Normalized f) (i : Fin (D.length - 1)) :
    Measurable (fun p : PrefixInput f D i => prefixMass f D p.val.1 i (prefixInput i p)) := by
  have h : Measurable (fun w : Ext D × HeightState D =>
      ∫⁻ t, nextDensity f D w.1 i w.2 t) :=
    (measurable_nextDensity hf i).lintegral_prod_right' (ν := (volume : Measure ℝ))
  simp_rw [prefixMass_eq hf]
  change Measurable ((fun w : Ext D × HeightState D =>
    ∫⁻ t, nextDensity f D w.1 i w.2 t) ∘ (Subtype.val : PrefixInput f D i → _))
  exact h.comp measurable_subtypeVal

private def cutCDF (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (a : ℝ) : ℝ :=
  let den : Height := ⟨prefixMass f D e i x, prefixMass_pos_fin hf x⟩
  (cdfMass f D e i x a / den.val).toReal

private theorem measurable_cutCDF (hf : Normalized f) (i : Fin (D.length - 1)) :
    Measurable (fun z : PrefixInput f D i × ℝ => cutCDF hf (prefixInput i z.1) z.2) :=
  ((measurable_cut_mass hf i).div ((measurable_prefix_mass hf i).comp measurable_fst)).ennreal_toReal

private def nextLaw (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) : Measure ℝ :=
  let den : Height := ⟨prefixMass f D e i x, prefixMass_pos_fin hf x⟩
  volume.withDensity (fun t => nextDensity f D e i x.val t / den.val)

private theorem nextLaw_apply (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) {s : Set ℝ} (hs : MeasurableSet s) :
    nextLaw hf x s = (∫⁻ t in s, nextDensity f D e i x.val t) / prefixMass f D e i x := by
  rw [nextLaw, withDensity_apply _ hs, div_eq_mul_inv]
  exact lintegral_mul_const _ (measurable_section hf x.val)

private theorem nextLaw_probability (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) : IsProbabilityMeasure (nextLaw hf x) := by
  have h := prefixMass_pos_fin hf x
  exact ⟨by rw [nextLaw_apply hf x MeasurableSet.univ, restrict_univ, ← prefixMass_eq hf x,
    ENNReal.div_self h.1.ne' h.2.ne]⟩

private theorem cutCDF_eq (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (a : ℝ) :
    cutCDF hf x a = ProbabilityTheory.cdf (nextLaw hf x) a := by
  let := nextLaw_probability hf x
  rw [cdf_eq_real, measureReal_def, nextLaw_apply hf x measurableSet_Iic, ← cdfMass_eq hf x]
  rfl

private theorem cutCDF_mono (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i) : Monotone (cutCDF hf x) := by
  intro a b hab
  rw [cutCDF_eq hf, cutCDF_eq hf]
  exact monotone_cdf _ hab

private theorem positive_interval (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (ht : 0 < nextDensity f D e i x.val t) :
    0 < nextLaw hf x (Ioc a b) := by
  have hpos : 0 < ∫⁻ y in Ioc a b, nextDensity f D e i x.val y := by
    rw [setLIntegral_pos_iff (measurable_section hf x.val)]
    let S := {y | 0 < nextDensity f D e i x.val y} ∩ Ioo a b
    have hS : IsOpen S := (nextDensity_support hf x).2.1.inter isOpen_Ioo
    exact ((hS.measure_pos_iff volume).mpr ⟨t, ht, hat, htb⟩).trans_le
      (measure_mono fun _ hy => ⟨hy.1.ne', hy.2.1, hy.2.2.le⟩)
  rw [nextLaw_apply hf x measurableSet_Ioc, div_eq_mul_inv]
  exact ENNReal.mul_pos_iff.mpr ⟨hpos, ENNReal.inv_pos.mpr (prefixMass_pos_fin hf x).2.ne⟩

private theorem cutCDF_lt_of_support_between (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (ht : 0 < nextDensity f D e i x.val t) :
    cutCDF hf x a < cutCDF hf x b := by
  let := nextLaw_probability hf x
  have hp := positive_interval hf x hat htb ht
  rw [← measure_cdf (nextLaw hf x), StieltjesFunction.measure_Ioc, ENNReal.ofReal_pos] at hp
  simpa only [cutCDF_eq hf] using sub_pos.mp hp

/-- The atomless conditional law in `lem:lift` has a continuous CDF.
The corresponding `continuous_atomless_cdf` in `Core.Survival` is private. -/
private theorem continuous_cutCDF (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i) : Continuous (cutCDF hf x) := by
  let μ := nextLaw hf x
  let := nextLaw_probability hf x
  have hzero (a : ℝ) : μ {a} = 0 :=
    (withDensity_absolutelyContinuous volume _) (measure_singleton a)
  have hleft (a : ℝ) : Function.leftLim (ProbabilityTheory.cdf μ) a = ProbabilityTheory.cdf μ a := by
    have hjump := (ProbabilityTheory.cdf μ).measure_singleton a
    rw [measure_cdf, hzero] at hjump
    exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hjump.symm))
  have heq : cutCDF hf x = ⇑(ProbabilityTheory.cdf μ) := funext (cutCDF_eq hf x)
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun a =>
    ((ProbabilityTheory.cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim).mpr
      ((hleft a).trans ((ProbabilityTheory.cdf μ).rightLim_eq a).symm)

private theorem cutCDF_mem_Ioo (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i)
    (a : NextSupport f D e i x) : cutCDF hf x a.val ∈ Ioo (0 : ℝ) 1 := by
  let S := {t | 0 < nextDensity f D e i x.val t}
  have ha : a.val ∈ S := ((nextDensity_support hf x).1 _).mpr ⟨a, rfl⟩
  have hN : ∀ᶠ t in 𝓝 a.val, t ∈ S := (nextDensity_support hf x).2.1.mem_nhds ha
  obtain ⟨l, hl, hS⟩ := hN.exists_lt
  obtain ⟨r, hr, hS'⟩ := hN.exists_gt
  exact ⟨(cdf_nonneg _ _).trans_lt
      (by rw [← cutCDF_eq hf]; exact cutCDF_lt_of_support_between hf x (sub_one_lt l) hl hS),
    (cutCDF_lt_of_support_between hf x hr (lt_add_one r) hS').trans_le
      (by rw [cutCDF_eq hf]; exact cdf_le_one _ _)⟩

private theorem nextLaw_has_support (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i) {s : Set ℝ}
    (hs : MeasurableSet s) (h : 0 < nextLaw hf x s) :
    ∃ t ∈ s, 0 < nextDensity f D e i x.val t := by
  rw [nextLaw_apply hf x hs, div_eq_mul_inv, ENNReal.mul_pos_iff,
    setLIntegral_pos_iff (measurable_section hf x.val)] at h
  obtain ⟨t, ht, hts⟩ := nonempty_of_measure_ne_zero h.1.ne'
  exact ⟨t, hts, pos_iff_ne_zero.mpr ht⟩

private theorem cutCDF_surj (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i) (u : Ioo (0 : ℝ) 1) :
    ∃ a : NextSupport f D e i x, cutCDF hf x a.val = u.val := by
  let μ := nextLaw hf x
  let := nextLaw_probability hf x
  -- Continuity and the two limits give a real cut at the required probability.
  obtain ⟨l, hl⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds u.property.1)).exists
  obtain ⟨r, hr⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds u.property.2)).exists
  obtain ⟨a, ha⟩ := mem_range_of_exists_le_of_exists_ge (continuous_cutCDF hf x)
    ⟨l, (cutCDF_eq hf x l).trans_le (mem_Iio.mp hl).le⟩
    ⟨r, (mem_Ioi.mp hr).le.trans_eq (cutCDF_eq hf x r).symm⟩
  have ha' : ProbabilityTheory.cdf μ a = u.val := (cutCDF_eq hf x a).symm.trans ha
  -- The cut is in the convex support since both sides have positive mass.
  have hL : 0 < μ (Iic a) := by rw [← ofReal_cdf, ha', ENNReal.ofReal_pos]; exact u.property.1
  have hR : 0 < μ (Ioi a) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, ha',
      tsub_pos_iff_lt, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact u.property.2
  obtain ⟨l, hl, hp⟩ := nextLaw_has_support hf x measurableSet_Iic hL
  obtain ⟨r, hr, hq⟩ := nextLaw_has_support hf x measurableSet_Ioi hR
  have hs := (nextDensity_support hf x).2.2.ordConnected.out hp hq ⟨hl, hr.le⟩
  obtain ⟨v, hv⟩ := ((nextDensity_support hf x).1 a).mp hs
  exact ⟨v, (congrArg (cutCDF hf x) hv).trans ha⟩

private theorem cutCDF_strictMono (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i) :
    StrictMono (fun a : NextSupport f D e i x => cutCDF hf x a.val) := by
  intro a b hab
  obtain ⟨t, ht, ht'⟩ := exists_between (show a.val < b.val from hab)
  have hs := nextDensity_support hf x
  exact cutCDF_lt_of_support_between hf x ht ht'
    (hs.2.2.ordConnected.out ((hs.1 _).mpr ⟨a, rfl⟩) ((hs.1 _).mpr ⟨b, rfl⟩) ⟨ht.le, ht'.le⟩)

/-- The normalized CDF in `lem:lift` bijects the feasible next heights with the
open unit interval. Its inverse is the conditional quantile used to sample heights. -/
@[no_expose] def nextCDFEquiv (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) : NextSupport f D e i x ≃ Ioo (0 : ℝ) 1 :=
  Equiv.ofBijective (fun a => ⟨cutCDF hf x a.val, cutCDF_mem_Ioo hf x a⟩)
    ⟨fun _ _ h => (cutCDF_strictMono hf x).injective (congrArg Subtype.val h),
      fun u => by
        obtain ⟨a, ha⟩ := cutCDF_surj hf x u
        exact ⟨a, Subtype.ext ha⟩⟩

/-- The forward map of the conditional quantile equivalence in `lem:lift` is the
cut mass divided by the positive finite mass of the feasible prefix. -/
theorem nextCDFEquiv_apply (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (a : NextSupport f D e i x) :
    (nextCDFEquiv hf x a).val = (cdfMass f D e i x a.val / prefixMass f D e i x).toReal := (rfl)

/-- The inverse CDF in `lem:lift` gives a height whose normalized cut mass
equals the prescribed quantile. -/
theorem next_inv_cdf (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) (u : Ioo (0 : ℝ) 1) :
    (cdfMass f D e i x ((nextCDFEquiv hf x).symm u).val / prefixMass f D e i x).toReal = u.val :=
  congrArg Subtype.val ((nextCDFEquiv hf x).apply_symm_apply u)

private theorem inv_le_iff (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} (x : FeasiblePrefix f D e i)
    {v : NextSupport f D e i x} {u : ℝ} (hv : cutCDF hf x v.val = u) (a : ℝ) :
    v.val ≤ a ↔ u ≤ cutCDF hf x a := by
  refine ⟨fun h => hv ▸ cutCDF_mono hf x h, fun h => le_of_not_gt fun hav => ?_⟩
  have hS : v.val ∈ {t | 0 < nextDensity f D e i x.val t} :=
    ((nextDensity_support hf x).1 _).mpr ⟨v, rfl⟩
  have hN : ∀ᶠ t in 𝓝 v.val, t ∈ {t | 0 < nextDensity f D e i x.val t} ∩ Ioi a :=
    ((nextDensity_support hf x).2.1.inter isOpen_Ioi).mem_nhds ⟨hS, hav⟩
  obtain ⟨t, ht, hts⟩ := hN.exists_lt
  exact h.not_gt (by rw [← hv]; exact cutCDF_lt_of_support_between hf x hts.2 ht hts.1)

private theorem measurable_inverse (hf : Normalized f) (i : Fin (D.length - 1))
    (v : (z : PrefixInput f D i × Ioo (0 : ℝ) 1) → NextSupport f D z.1.val.1 i (prefixInput i z.1))
    (hv : ∀ z, cutCDF hf (prefixInput i z.1) (v z).val = z.2.val) :
    Measurable (fun z => (v z).val) := by
  let A := PrefixInput f D i × Ioo (0 : ℝ) 1
  let g (z : A) := (v z).val
  apply measurable_of_Iio
  intro b
  have hcut : g ⁻¹' Iio b = ⋃ q : ℚ, {z : A | (q : ℝ) < b ∧
      z.2.val < cutCDF hf (prefixInput i z.1) q} := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    let x := prefixInput i z.1
    have heq : cutCDF hf x (g z) = z.2.val := hv z
    constructor
    · intro hz
      have hpos := ((nextDensity_support hf x).1 (g z)).mpr ⟨_, rfl⟩
      have hn := ((nextDensity_support hf x).2.1.inter isOpen_Iio).mem_nhds
        (show g z ∈ {t | 0 < nextDensity f D z.1.val.1 i x.val t} ∩ Iio b from ⟨hpos, hz⟩)
      obtain ⟨t, ht, hS⟩ := Filter.Eventually.exists_gt hn
      obtain ⟨q, htq, hqb⟩ := exists_rat_btwn hS.2
      exact ⟨q, hqb, heq ▸ cutCDF_lt_of_support_between hf x ht htq hS.1⟩
    · rintro ⟨q, hqb, hq⟩
      exact (lt_of_not_ge fun hge => hq.not_ge (heq ▸ cutCDF_mono hf x hge)).trans hqb
  change MeasurableSet (g ⁻¹' Iio b)
  rw [hcut]
  apply MeasurableSet.iUnion
  intro q
  let cut (z : A) : PrefixInput f D i × ℝ := (z.1, q)
  have hqmap : Measurable cut := measurable_fst.prodMk measurable_const
  have hm := (measurable_cutCDF hf i).comp hqmap
  have hu : Measurable (fun z : A => z.2.val) := measurable_subtypeVal.comp measurable_snd
  by_cases hq : (q : ℝ) < b
  · simpa only [hq, true_and] using
      (measurableSet_lt hu (show Measurable (fun z : A =>
        cutCDF hf (prefixInput i z.1) q) from hm))
  · simp only [hq, false_and, ofPred_false, MeasurableSet.empty]

private abbrev unitVolume : Measure (Ioo (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Rational cuts make the inverse CDF in `lem:lift` jointly measurable in the
exterior, feasible prefix and quantile on the product domain. -/
theorem measurable_next_inv (hf : Normalized f) (i : Fin (D.length - 1)) :
    Measurable (fun z : PrefixInput f D i × Ioo (0 : ℝ) 1 =>
      ((nextCDFEquiv hf (prefixInput i z.1)).symm z.2).val) :=
  measurable_inverse hf i _ fun z => next_inv_cdf hf (prefixInput i z.1) z.2

private theorem map_unit_of_cuts {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : Ioo (0 : ℝ) 1 → ℝ} (hg : Measurable g)
    (hcut : ∀ u a, g u ≤ a ↔ u.val ≤ ProbabilityTheory.cdf μ a) :
    unitVolume.map g = μ := by
  have hu : unitVolume.map Subtype.val = (volume : Measure ℝ).restrict (Ioo 0 1) :=
    map_comap_subtypeVal measurableSet_Ioo volume
  have hmass : (unitVolume.map Subtype.val) univ = unitVolume univ := by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]
  have : IsFiniteMeasure unitVolume := ⟨by
    rw [← hmass, hu, restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have hpre : g ⁻¹' Iic a = Subtype.val ⁻¹' Iic (ProbabilityTheory.cdf μ a) :=
    Set.ext fun u => hcut u a
  rw [Measure.map_apply hg measurableSet_Iic, hpre,
    ← Measure.map_apply measurable_subtypeVal measurableSet_Iic, hu,
    restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    min_eq_right (cdf_le_one _ _), Real.volume_Ioc, sub_zero, ofReal_cdf]

/-- The inverse CDF in `lem:lift` sends one open-unit Lebesgue coordinate to
the normalized next-height section, the step iterated for `fiber_law`. -/
theorem next_inv_law (hf : Normalized f) {e : Ext D} {i : Fin (D.length - 1)}
    (x : FeasiblePrefix f D e i) :
    ((volume : Measure ℝ).comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)).map
      (fun u => ((nextCDFEquiv hf x).symm u).val) =
      volume.withDensity (fun t => nextDensity f D e i x.val t / prefixMass f D e i x) := by
  let p : PrefixInput f D i := ⟨(e, x.val), x, rfl⟩
  have hp : Measurable (Prod.mk p : Ioo (0 : ℝ) 1 → _) := measurable_prodMk_left
  have hg : Measurable (fun u => ((nextCDFEquiv hf x).symm u).val) := by
    have h := (measurable_next_inv hf i).comp hp
    change Measurable (fun u => ((nextCDFEquiv hf (prefixInput i p)).symm u).val) at h
    have hx : prefixInput i p = x := rfl
    rw [hx] at h
    exact h
  let := nextLaw_probability hf x
  -- Both laws assign the normalized section mass to each lower half-line.
  change unitVolume.map (fun u => ((nextCDFEquiv hf x).symm u).val) = nextLaw hf x
  refine map_unit_of_cuts hg fun u a => ?_
  rw [← cutCDF_eq hf x]
  exact inv_le_iff hf x (next_inv_cdf hf x u) a

private def sample (hf : Normalized f) {e : Ext D} {k : ℕ} (hk : k ≤ D.length - 1)
    (x : PrefixAt f D e k) (u : Quantiles D) :
    {h : HeightState D // 0 < K f D e h ∧ ∀ j ∉ pending D k, h j = x.val j} :=
  if hi : k < D.length - 1 then
    let i : Fin (D.length - 1) := ⟨k, hi⟩
    let a := (nextCDFEquiv hf (e := e) (i := i) x).symm (u i)
    let y := extendPrefix a
    let h := sample hf (k := k + 1) (by omega) y u
    ⟨h.val, h.property.1, fun j hj => by
      have hs : j ∉ pending D (k + 1) :=
        fun hmem => hj (mem_pending.mpr ⟨Nat.lt_of_succ_lt (mem_pending.mp hmem).1,
          (mem_pending.mp hmem).2⟩)
      rw [h.property.2 j hs]
      apply update_of_ne
      intro he
      apply hj
      change j ∈ remainingHeights D i
      rw [he]
      exact next_mem i⟩
  else
    ⟨x.val, by
      obtain ⟨h, hK, hagree⟩ := x.property
      have heq : h = x.val := funext fun j => hagree j (by simp [pending_last (by omega : D.length - 1 ≤ k)])
      exact heq ▸ hK, fun _ _ => rfl⟩
termination_by D.length - 1 - k

private theorem sample_step (hf : Normalized f) {e : Ext D} (i : Fin (D.length - 1))
    (x : FeasiblePrefix f D e i) (u : Quantiles D) :
    (sample hf (k := i.val) i.isLt.le x u).val =
      (sample hf (k := i.val + 1) i.isLt (extendPrefix ((nextCDFEquiv hf x).symm (u i))) u).val := by
  rw [sample.eq_def hf i.isLt.le x u, dite_eq_left i.isLt]

private theorem sample_here (hf : Normalized f) {e : Ext D} (i : Fin (D.length - 1))
    (x : FeasiblePrefix f D e i) (u : Quantiles D) :
    let h := sample hf (k := i.val) i.isLt.le x u
    let p : FeasiblePrefix f D e i := ⟨h.val, h.val, h.property.1, fun _ _ => rfl⟩
    cutCDF hf p (h.val (nextHeight D i)) = (u i).val := by
  let h := sample hf (k := i.val) i.isLt.le x u
  let p : FeasiblePrefix f D e i := ⟨h.val, h.val, h.property.1, fun _ _ => rfl⟩
  let a := (nextCDFEquiv hf x).symm (u i)
  let y := extendPrefix a
  have hfix : h.val (nextHeight D i) = a.val := by
    change (sample hf _ x u).val (nextHeight D i) = _
    rw [sample_step hf i x u]
    have hnot : nextHeight D i ∉ pending D (i.val + 1) :=
      fun hm => (Nat.lt_irrefl _ (mem_pending.mp hm).1)
    exact ((sample hf _ y u).property.2 _ hnot).trans (update_self _ _ _)
  have hh : cutCDF hf p (h.val (nextHeight D i)) = cutCDF hf x (h.val (nextHeight D i)) := by
    obtain ⟨hcut, hmass⟩ := cut_congr (x := p) (y := x) h.property.2 (h.val (nextHeight D i))
    unfold cutCDF
    simp only [hcut, hmass]
  change cutCDF hf p (h.val (nextHeight D i)) = _
  rw [hh, hfix]
  exact next_inv_cdf hf x (u i)

private theorem next_inv_mono (hf : Normalized f) {e : Ext D}
    {i : Fin (D.length - 1)} {x y : FeasiblePrefix f D e i} (hxy : x.val ≤ y.val)
    (u : Ioo (0 : ℝ) 1) :
    ((nextCDFEquiv hf x).symm u).val ≤ ((nextCDFEquiv hf y).symm u).val := by
  let b := (nextCDFEquiv hf y).symm u
  have h₁ : cutCDF hf y b.val = u.val := next_inv_cdf hf y u
  have h₂ : cdfMass f D e i x b.val / prefixMass f D e i x ≤ 1 := by
    calc
      _ ≤ prefixMass f D e i x / prefixMass f D e i x :=
        ENNReal.div_le_div_right
          (lmarginal_mono (s := remainingHeights D i)
            (μ := fun _ => (volume : Measure ℝ)) (fun h => by split <;> simp_all) x.val) _
      _ ≤ _ := ENNReal.div_self_le_one
  have h₃ : cutCDF hf y b.val ≤ cutCDF hf x b.val :=
    ENNReal.toReal_mono (h₂.trans_lt ENNReal.one_lt_top).ne (cdf_order hf hxy b.val)
  exact (inv_le_iff hf x (next_inv_cdf hf x u) b.val).mpr (h₁ ▸ h₃)

private theorem sample_mono (hf : Normalized f) {e : Ext D} {k : ℕ} (hk : k ≤ D.length - 1)
    {x y : PrefixAt f D e k} (hxy : x.val ≤ y.val) (u : Quantiles D) :
    (sample hf hk x u).val ≤ (sample hf hk y u).val := by
  by_cases h : k < D.length - 1
  · let i : Fin (D.length - 1) := ⟨k, h⟩
    rw [sample_step hf i x u, sample_step hf i y u]
    apply sample_mono hf (k := k + 1) i.isLt _ u
    intro j
    by_cases hj : j = nextHeight D i
    · subst j
      simpa only [extendPrefix, update_self] using next_inv_mono hf (i := i) hxy (u i)
    · simpa only [extendPrefix, update_of_ne hj] using hxy j
  · rw [sample.eq_def hf hk x u, sample.eq_def hf hk y u, dite_eq_right h, dite_eq_right h]
    exact hxy
termination_by D.length - 1 - k

private theorem sample_cut (hf : Normalized f) {e : Ext D} {k : ℕ}
    (x : PrefixAt f D e k) (u : Quantiles D) (i : Fin (D.length - 1)) (hki : k ≤ i.val) :
    let h := sample hf (k := k) (hki.trans i.isLt.le) x u
    let p : FeasiblePrefix f D e i := ⟨h.val, h.val, h.property.1, fun _ _ => rfl⟩
    cutCDF hf p (h.val (nextHeight D i)) = (u i).val := by
  let j : Fin (D.length - 1) := ⟨k, hki.trans_lt i.isLt⟩
  let a := (nextCDFEquiv hf (i := j) x).symm (u j)
  let y := extendPrefix a
  let h := sample hf (k := k) (hki.trans i.isLt.le) x u
  let p : FeasiblePrefix f D e i := ⟨h.val, h.val, h.property.1, fun _ _ => rfl⟩
  change cutCDF hf p (h.val (nextHeight D i)) = (u i).val
  have heq : h.val = (sample hf (k := k + 1) j.isLt y u).val := sample_step hf j x u
  by_cases he : k = i.val
  · subst k
    exact sample_here hf i x u
  · have hk : k + 1 ≤ i.val := by omega
    have hs := sample_cut hf y u i hk
    let g := sample hf (k := k + 1) j.isLt y u
    let q : FeasiblePrefix f D e i := ⟨g.val, g.val, g.property.1, fun _ _ => rfl⟩
    have hpq : p = q := Subtype.ext heq
    change cutCDF hf q (q.val (nextHeight D i)) = _ at hs
    change cutCDF hf p (p.val (nextHeight D i)) = _
    rwa [hpq]
termination_by i.val - k

private def initialPrefix {e : Ext D} (z : EndpointHeights f D e) : PrefixAt f D e 0 := by
  refine ⟨fun j => if j = Fin.last D.length then z.val.2 else z.val.1, ?_⟩
  obtain ⟨h, hl, hr, hK⟩ := z.property
  refine ⟨h, hK, fun j hj => ?_⟩
  by_cases hjr : j = Fin.last D.length
  · subst j
    simpa only [ite_true] using hr
  · have hj₀ : j = 0 := by
      have h := j.isLt
      have hne : j.val ≠ D.length := fun he => hjr (Fin.ext he)
      rw [mem_pending] at hj
      apply Fin.ext
      change j.val = 0
      omega
    change h j = if j = Fin.last D.length then z.val.2 else z.val.1
    rw [ite_eq_right hjr, hj₀]
    exact hl

private def sampleHeights (hf : Normalized f) {e : Ext D} (z : EndpointHeights f D e)
    (u : Quantiles D) : HeightState D :=
  (sample hf (k := 0) (Nat.zero_le _) (initialPrefix z) u).val

private theorem sampleHeights_ends (hf : Normalized f) {e : Ext D}
    (z : EndpointHeights f D e) (u : Quantiles D) :
    sampleHeights hf z u 0 = z.val.1 ∧ sampleHeights hf z u (Fin.last D.length) = z.val.2 := by
  have hp := (sample hf (k := 0) (Nat.zero_le _) (initialPrefix z) u).property.2
  have h0 : (0 : Fin (D.length + 1)) ≠ Fin.last D.length := by
    intro he
    have hd := D.two
    have hv := congrArg Fin.val he
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  exact ⟨(hp 0 (fun h => Nat.lt_irrefl _ (mem_pending.mp h).1)).trans (ite_eq_right h0),
    (hp _ (fun h => Nat.lt_irrefl _ (mem_pending.mp h).2)).trans (ite_eq_left rfl)⟩

private def heightEndpoint (z : HeightInput f D) : EndpointHeights f D z.val.1.1 :=
  ⟨z.val.1.2, (Classical.choose_spec z.property) ▸ (Classical.choose z.property).property⟩

private theorem measurable_heights_of_cuts (hf : Normalized f) (H : HeightInput f D → HeightState D)
    (hends : ∀ z, H z 0 = z.val.1.2.1 ∧ H z (Fin.last D.length) = z.val.1.2.2)
    (hK : ∀ z, 0 < K f D z.val.1.1 (H z))
    (hc : ∀ (z : HeightInput f D) i, let x : FeasiblePrefix f D z.val.1.1 i := ⟨H z, H z, hK z, fun _ _ => rfl⟩
      cutCDF hf x (H z (nextHeight D i)) = (z.val.2 i).val) : Measurable H := by
  apply Measurable.of_eval
  have hl : (fun z => H z 0) = fun z => z.val.1.2.1 := funext fun z => (hends z).1
  have hr : (fun z => H z (Fin.last D.length)) = fun z => z.val.1.2.2 := funext fun z => (hends z).2
  have hleft : Measurable (fun z => H z 0) := hl ▸ measurable_subtypeVal.fst.snd.fst
  have hright : Measurable (fun z => H z (Fin.last D.length)) :=
    hr ▸ measurable_subtypeVal.fst.snd.snd
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h₀ : j = 0
    · subst j
      exact hleft
    by_cases hm : j = Fin.last D.length
    · subst j
      exact hright
    -- Rebuild the required prefix from the already measurable height coordinates.
    have hj₀ : 0 < j.val := Nat.pos_of_ne_zero fun hz => h₀ (Fin.ext hz)
    have hjm : j.val < D.length := by
      have := j.isLt
      have hne : j.val ≠ D.length := fun h => hm (Fin.ext h)
      omega
    let i : Fin (D.length - 1) := ⟨j.val - 1, by omega⟩
    have hij : nextHeight D i = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    let w (z : HeightInput f D) (r : Fin (D.length + 1)) : ℝ :=
      if r ∈ remainingHeights D i then 0 else H z r
    have hw : Measurable w := by
      apply Measurable.of_eval
      intro r
      by_cases hri : r ∈ remainingHeights D i
      · simpa only [w, hri, ite_true] using (measurable_const : Measurable (fun _ : HeightInput f D => (0 : ℝ)))
      · have hfixed : r < j ∨ r = Fin.last D.length := by
          have hnot : ¬(i.val < r.val ∧ r.val < D.length) := by
            intro hc
            exact hri (mem_pending.mpr hc)
          have hval := r.isLt
          change ¬(j.val - 1 < r.val ∧ r.val < D.length) at hnot
          refine or_iff_not_imp_left.mpr fun h => Fin.ext ?_
          change ¬r.val < j.val at h
          change r.val = D.length
          omega
        simp only [w, hri, ite_false]
        rcases hfixed with hlt | rfl
        · exact ih r hlt
        · exact hright
    have hagree (z : HeightInput f D) (r) (hr : r ∉ remainingHeights D i) :
        H z r = w z r := (ite_eq_right hr).symm
    let q (z : HeightInput f D) : PrefixInput f D i :=
      ⟨(z.val.1.1, w z), ⟨w z, H z, hK z, hagree z⟩, rfl⟩
    have hq : Measurable q := (measurable_subtypeVal.fst.fst.prodMk hw).subtype_mk
    have hu : Measurable (fun z : HeightInput f D => z.val.2 i) :=
      (measurable_pi_apply i).comp measurable_subtypeVal.snd
    have hinv := (measurable_next_inv hf i).comp (hq.prodMk hu)
    convert hinv using 1
    funext z
    -- Transferring the cut to the padded prefix identifies the next sampled height.
    let x := prefixInput i (q z)
    let a : NextSupport f D z.val.1.1 i x := ⟨H z (nextHeight D i), H z, hK z, rfl, hagree z⟩
    have ha : nextCDFEquiv hf x a = z.val.2 i := by
      apply Subtype.ext
      rw [nextCDFEquiv_apply]
      obtain ⟨hcut, hmass⟩ := cut_congr (x := ⟨H z, H z, hK z, fun _ _ => rfl⟩)
        (y := x) (hagree z) a.val
      rw [← hcut, ← hmass]
      exact hc z i
    exact hij ▸ congrArg Subtype.val ((Equiv.eq_symm_apply _).mpr ha)

/-- The successive inverse CDFs in `lem:lift` give feasible heights with prescribed
endpoints and conditional quantiles, increasing with the endpoints at fixed quantiles.
The same family is jointly measurable on the height input domain. -/
theorem exists_height_sampler (hf : Normalized f) :
    ∃ H : ∀ e, EndpointHeights f D e → Quantiles D → HeightState D,
      (∀ e z u, let h := H e z u
        h 0 = z.val.1 ∧ h (Fin.last D.length) = z.val.2 ∧
          ∃ hh : 0 < K f D e h, ∀ i,
            let x : FeasiblePrefix f D e i := ⟨h, h, hh, fun _ _ => rfl⟩
            (cdfMass f D e i x (h (nextHeight D i)) / prefixMass f D e i x).toReal = (u i).val) ∧
      (∀ e (z z' : EndpointHeights f D e), z.val ≤ z'.val → ∀ u, H e z u ≤ H e z' u) ∧
      Measurable (fun z : HeightInput f D => H z.val.1.1
        ⟨z.val.1.2, (Classical.choose_spec z.property) ▸
          (Classical.choose z.property).property⟩ z.val.2) := by
  have hK {e : Ext D} (z : EndpointHeights f D e) (u : Quantiles D) :
      0 < K f D e (sampleHeights hf z u) := (sample hf (k := 0) (Nat.zero_le _) (initialPrefix z) u).property.1
  refine ⟨fun _ => sampleHeights hf, ?_, ?_, ?_⟩
  · intro e z u
    have he := sampleHeights_ends hf z u
    exact ⟨he.1, he.2, hK z u, fun i => sample_cut hf (initialPrefix z) u i (Nat.zero_le _)⟩
  · intro e z z' hz u
    apply sample_mono hf (Nat.zero_le _) _ u
    intro j
    by_cases hj : j = Fin.last D.length
    · simpa only [initialPrefix, hj, ite_true] using hz.2
    · simpa only [initialPrefix, hj, ite_false] using hz.1
  · exact measurable_heights_of_cuts hf (fun z => sampleHeights hf (heightEndpoint z) z.val.2)
      (fun z => sampleHeights_ends hf (heightEndpoint z) z.val.2) (fun z => hK (heightEndpoint z) z.val.2)
      (fun z i => sample_cut hf (initialPrefix (heightEndpoint z)) z.val.2 i (Nat.zero_le _))

variable [Fact (LogConcaveDensity f)]

/-- The inverse conditional CDF of a chart in `lem:lift` has the law `next_inv_law`,
the pre-chart result iterated for `fiber_law`. -/
theorem conditional_inverse_law (hf : Normalized f) (τ : QuantileChart f D) (e : Ext D)
    (i : Fin (D.length - 1)) (x : FeasiblePrefix f D e i) :
    ((volume : Measure ℝ).comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)).map
      (fun u => (τ.inv e i x u).val) =
      volume.withDensity (fun t => nextDensity f D e i x.val t / prefixMass f D e i x) := by
  -- The chart's inverse and the section inverse give the same cut probability.
  have h (u : Ioo (0 : ℝ) 1) : τ.inv e i x u = (nextCDFEquiv hf x).symm u := by
    apply (nextCDFEquiv hf x).injective
    rw [(nextCDFEquiv hf x).apply_symm_apply]
    exact Subtype.ext ((τ.cdf_eq e i x _).symm.trans (congrArg Subtype.val (τ.cdf_inv _ _ _ _)))
  simp only [h]
  exact next_inv_law hf x

/-- The conditional CDF of `lem:lift` is measurable jointly in the exterior,
feasible prefix and next height on the product subtype. -/
theorem measurable_cdf (hf : Normalized f) (τ : QuantileChart f D) (i : Fin (D.length - 1)) :
    Measurable (fun z : CDFInput f D i =>
      (τ.cdf z.val.1.val.1 i ⟨z.val.1.val.2, (Classical.choose_spec z.val.1.property) ▸
        (Classical.choose z.val.1.property).property⟩ (Classical.choose z.property)).val) := by
  have h := (measurable_cutCDF hf i).comp (measurable_subtypeVal :
    Measurable (Subtype.val : CDFInput f D i → PrefixInput f D i × ℝ))
  convert h using 1
  funext z
  change (τ.cdf z.val.1.val.1 i (prefixInput i z.val.1) (Classical.choose z.property)).val =
    cutCDF hf (prefixInput i z.val.1) z.val.2
  exact (τ.cdf_eq _ _ _ _).trans
    (congrArg (cutCDF hf (prefixInput i z.val.1)) (Classical.choose_spec z.property))

/-- Rational cuts make the inverse conditional CDF of `lem:lift` jointly measurable
on the product of feasible prefixes and open-unit quantiles. -/
theorem measurable_inv (hf : Normalized f) (τ : QuantileChart f D) (i : Fin (D.length - 1)) :
    Measurable (fun z : PrefixInput f D i × Ioo (0 : ℝ) 1 =>
      (τ.inv z.1.val.1 i ⟨z.1.val.2, (Classical.choose_spec z.1.property) ▸
        (Classical.choose z.1.property).property⟩ z.2).val) := by
  apply measurable_inverse hf i (fun z => τ.inv z.1.val.1 i (prefixInput i z.1) z.2)
  intro z
  rw [cutCDF, ← τ.cdf_eq, τ.cdf_inv]

/-- The successive heights in `lem:lift` are jointly measurable on the
subtype of feasible endpoints, exteriors and quantiles. -/
theorem measurable_heights (hf : Normalized f) (τ : QuantileChart f D) :
    Measurable (fun z : HeightInput f D => τ.heights z.val.1.1
      ⟨z.val.1.2, (Classical.choose_spec z.property) ▸
        (Classical.choose z.property).property⟩ z.val.2) := by
  let H (z : HeightInput f D) := τ.heights z.val.1.1 (heightEndpoint z) z.val.2
  have hK (z : HeightInput f D) : 0 < K f D z.val.1.1 (H z) := τ.heights_feasible _ _ _
  refine measurable_heights_of_cuts hf H (fun z => τ.heights_ends _ _ _) hK fun z i => ?_
  let x : FeasiblePrefix f D z.val.1.1 i := ⟨H z, H z, hK z, fun _ _ => rfl⟩
  have ha : ∃ a : NextSupport f D z.val.1.1 i x, a.val = H z (nextHeight D i) :=
    ⟨⟨_, H z, hK z, rfl, fun _ _ => rfl⟩, rfl⟩
  have hstep := τ.heights_step z.val.1.1 (heightEndpoint z) z.val.2 i ha
  exact (congrArg (cutCDF hf x) (Classical.choose_spec ha).symm).trans
    ((τ.cdf_eq _ _ _ _).symm.trans (congrArg Subtype.val hstep))

end QuantileChart
end
end VarianceBound.Fluctuation
