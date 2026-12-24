module

public import VarianceBound.Common.Lattice
public import VarianceBound.Comparison.TranslationRate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import VarianceBound.Core.AffineStrips
import VarianceBound.Core.NearTieAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux
import VarianceBound.Fluctuation.Model.StrictCells

@[expose] public section

open Filter MeasureTheory Measure Set
open scoped BigOperators ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {f : ℝ → ℝ} {b : Reward d n} {hn : 1 ≤ n}

/-- In `sec:condition`, a changed scored site supplies a unit coefficient for `eq:cost`.
This restates the private `excursion_coeff_nonzero` in `VarianceBound.Fluctuation.Model.Excursion`,
which could replace this helper if exported. -/
private theorem gapCoeff_eq_one_at_scoredSite {π : Rep b hn} (g : Exc π) :
    ∃ x : Site d n, GapCoeff g x = 1 := by
  classical
  -- The original weight at any changed level occurs with unit coefficient.
  obtain ⟨D, hD⟩ := g.property
  have hI : I g = D.levels := by
    ext i
    simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hD i
  let i : Fin n := ⟨D.lo, D.nonempty.trans_le D.upper⟩
  have hi : i ∈ D.levels := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, D.nonempty⟩
  have hiI : i ∈ I g := hI.symm ▸ hi
  refine ⟨π.val.scoredSite i, ?_⟩
  unfold GapCoeff
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, ite_eq_right ((mem_excursion_levels g i).mp hiI).symm, sub_zero]
  · intro j _ hji
    have offLevel (ρ : Rep b hn) : ρ.val.scoredSite j ≠ π.val.scoredSite i := by
      intro h
      exact hji (Fin.ext ((scoredSite_level ρ.val j).symm.trans
        ((congrArg (fun x : Site d n => level x.val) h).trans (scoredSite_level π.val i))))
    rw [ite_eq_right (offLevel π), ite_eq_right (offLevel g.val), sub_self]
  · exact fun h => (h hiI).elim

private def gapAffine {π : Rep b hn} (g : Exc π) : W d n →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (W d n) (gap g 0) +
    (∑ x : Site d n, GapCoeff g x • (LinearMap.proj x : W d n →ₗ[ℝ] ℝ)).toAffineMap

private theorem gapAffine_apply {π : Rep b hn} (g : Exc π) (w : W d n) :
    gapAffine g w = gap g w := by
  rw [(excursion_affine g).1 w]
  change gap g 0 + (∑ x : Site d n, GapCoeff g x •
    (LinearMap.proj x : W d n →ₗ[ℝ] ℝ)) w = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem gapAffine_surjective {π : Rep b hn} (g : Exc π) :
    Function.Surjective (gapAffine g) := by
  classical
  obtain ⟨i, hi⟩ := gapCoeff_eq_one_at_scoredSite g
  intro y
  refine ⟨Pi.single i (y - gap g 0), ?_⟩
  rw [gapAffine_apply, (excursion_affine g).1, Finset.sum_eq_single i]
  · rw [hi, Pi.single_eq_same, one_mul, add_sub_cancel]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · simp

private theorem measurable_gap {π : Rep b hn} (g : Exc π) : Measurable (gap g) := by
  rw [← show (gapAffine g : W d n → ℝ) = gap g from funext (gapAffine_apply g)]
  exact (gapAffine g).continuous_of_finiteDimensional.measurable

private theorem measurableSet_nearTie (c : Cell f b hn) (S : Finset (Exc c.val)) (h : ℝ) :
    MeasurableSet (nearTie c S h) := by
  have hset : nearTie c S h = ⋃ g ∈ S, (gap g ∘ incl c) ⁻¹' Ioc 0 h := by
    ext w
    simp only [nearTie, mem_ofPred_eq, mem_iUnion, mem_preimage, Function.comp_apply, incl, mem_Ioc, exists_prop]
  rw [hset]
  exact MeasurableSet.biUnion S.countable_toSet fun g _ =>
    (measurable_gap g |>.comp measurable_subtypeVal) measurableSet_Ioc

private theorem ae_normalized_cap (hf : Normalized f) :
    ∀ᵐ x ∂volume, ENNReal.ofReal (f x) ≤ 1 := by
  have h := ENNReal.ae_le_essSup (μ := (volume : Measure ℝ)) (ENNReal.ofReal ∘ f)
  change ∀ᵐ x ∂volume, ENNReal.ofReal (f x) ≤ densityNorm (ENNReal.ofReal ∘ f) at h
  rwa [hf.2] at h

private theorem incl_cell_le (hf : OpenDensity f) (c : Cell f b hn) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    (Pπ c).map (incl c) ≤ (μ f (Strict f b c.val))⁻¹ • μ f := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  rw [Pπ, incl, Measure.map_smul _ measurable_subtypeVal.aemeasurable,
    map_comap_subtypeVal (cell_law (hb := hb) hf c).1]
  gcongr
  exact Measure.restrict_le_self

/-- The conditioned probability of a single near tie. -/
def gapMass [Fact (LogConcaveDensity f)] (c : Cell f b hn) (g : Exc c.val) (h : ℝ) : ℝ :=
  mass (Pπ c) (nearTie c {g} h)

private theorem gapMass_eq_map [Fact (LogConcaveDensity f)] (c : Cell f b hn)
    (g : Exc c.val) (h : ℝ) :
    gapMass c g h = (((Pπ c).map (gap g ∘ incl c)) (Ioc 0 h)).toReal := by
  have hm : Measurable (incl c) := measurable_subtypeVal
  rw [gapMass, Measure.map_apply ((measurable_gap g).comp hm) measurableSet_Ioc]
  congr 2
  ext w
  simp only [nearTie, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left, mem_preimage,
    Function.comp_apply, incl, mem_Ioc]

/-- The rate in `eq:cost` exists for each excursion. Normalization of the site
law bounds it by the reciprocal of the probability of the strict cell. -/
theorem gap_rate_exists (hf : Normalized f) (c : Cell f b hn) (g : Exc c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ (mass (μ f) (Strict f b c.val))⁻¹ ∧
      Tendsto (rightQuot (gapMass c g)) rightTime (𝓝 a) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  -- Project the normalized, log-concave cell density onto the affine gap.
  obtain ⟨q, hq, hlq, _, hmap⟩ :=
    map_affine_real_pdf (cellPDF hf.1 c) (cell_pdf_lc hf.1 c) (gapAffine g) (gapAffine_surjective g)
  have hIncl : Measurable (incl c) := measurable_subtypeVal
  have hlaw : (Pπ c).map (gap g ∘ incl c) = volume.withDensity q := by
    have hgap : (gapAffine g : W d n → ℝ) = gap g := funext (gapAffine_apply g)
    rw [← Measure.map_map (measurable_gap g) hIncl, (cell_law (hb := hb) hf.1 c).2.1]
    exact hgap ▸ hmap
  have hqmass : LInt q = 1 := by
    have h := congrArg (fun m : Measure ℝ => m univ) hlaw
    rw [Measure.map_apply ((measurable_gap g).comp hIncl) MeasurableSet.univ,
      preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ, restrict_univ] at h
    exact h.symm
  -- Freeze a weight of coefficient one in the product law before conditioning.
  have hsite : μf f ≤ volume := by
    exact (withDensity_mono (ae_normalized_cap hf)).trans_eq withDensity_one
  obtain ⟨i, hi⟩ := gapCoeff_eq_one_at_scoredSite g
  have hbox : (μ f).map (gap g) ≤ volume := by
    unfold μ
    rw [show gap g = _ from funext (excursion_affine g).1]
    exact map_affine_le_volume_of_unit_coeff (μf f) hsite (GapCoeff g) i hi (gap g 0)
  -- Normalizing the strict restriction divides the unconditioned bound by its mass.
  let m := μ f (Strict f b c.val)
  have hmfin : m⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr c.property.ne'
  have hdom : (Pπ c).map (gap g ∘ incl c) ≤ m⁻¹ • volume := by
    rw [← Measure.map_map (measurable_gap g) hIncl]
    refine (Measure.map_mono (incl_cell_le hf.1 c) (measurable_gap g)).trans ?_
    rw [Measure.map_smul _ (measurable_gap g).aemeasurable]
    gcongr
  have hbound (t : PosTime) : rightQuot (gapMass c g) t ≤
      (mass (μ f) (Strict f b c.val))⁻¹ := by
    have h := Measure.le_iff'.mp hdom (Ioc 0 t.val)
    rw [smul_apply, smul_eq_mul, Real.volume_Ioc, sub_zero] at h
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hmfin ENNReal.ofReal_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal t.property.le] at hreal
    rw [rightQuot, gapMass_eq_map, div_le_iff₀ t.property]
    exact hreal
  -- Average the marginal over the short positive intervals and pass the bounds to the limit.
  obtain ⟨a, ha⟩ := exists_tendsto_rightQuot_withDensity_Ioc hq hlq hqmass
  have hlim : Tendsto (rightQuot (gapMass c g)) rightTime (𝓝 a) := by
    refine ha.congr fun t => ?_
    change ((volume.withDensity q) (Ioc 0 t.val)).toReal / t.val = gapMass c g t.val / t.val
    rw [gapMass_eq_map, hlaw]
  exact ⟨a, ge_of_tendsto' hlim fun t => div_nonneg ENNReal.toReal_nonneg t.property.le,
    le_of_tendsto' hlim hbound, hlim⟩

/-- The near-tie rate of an excursion. -/
def ν (hf : Normalized f) (c : Cell f b hn) (g : Exc c.val) : ℝ :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  rightRate (gapMass c g) ((gap_rate_exists hf c g).imp fun _ ha => ha.2.2)

/-- The rate in `eq:cost` satisfies the singleton limit and the
normalized reciprocal-cell-probability bound. -/
theorem gap_rate (hf : Normalized f) (c : Cell f b hn) (g : Exc c.val) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    0 ≤ ν hf c g ∧ ν hf c g ≤ (mass (μ f) (Strict f b c.val))⁻¹ ∧
      Tendsto (rightQuot (gapMass c g)) rightTime (𝓝 (ν hf c g)) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  obtain ⟨a, ha0, haB, ha⟩ := gap_rate_exists hf c g
  simpa only [ν, rightRate, ha.limUnder_eq] using And.intro ha0 (And.intro haB ha)

private theorem nearTie_pair_bound (hf : Normalized f) (c : Cell f b hn)
    (g k : Exc c.val) (hgk : k ≠ g) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ≥ 0,
      mass (Pπ c) (nearTie c {g} h ∩ nearTie c {k} h) ≤ C * h * h := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  -- Clip the density at its essential bound to apply the two-strip provider.
  let p : ℝ → ℝ≥0∞ := fun x => min (ENNReal.ofReal (f x)) 1
  have hp : Measurable p := hf.1.1.1.ennreal_ofReal.min measurable_const
  have hpeq : p =ᵐ[volume] ENNReal.ofReal ∘ f :=
    (ae_normalized_cap hf).mono fun _ hx => min_eq_left hx
  have hlaw : volume.withDensity p = μf f := withDensity_congr_ae hpeq
  have hp1 : LInt p = 1 := by
    have h := congrArg (fun m : Measure ℝ => m univ) hlaw
    rw [withDensity_apply _ MeasurableSet.univ, restrict_univ, measure_univ] at h
    exact h
  -- Distinct excursions give independent normals and two strips of width h.
  obtain ⟨C, hC, hstrips⟩ := two_strips p hp hp1 (fun _ => min_le_right ..)
    (GapCoeff g) (GapCoeff k) ((excursion_affine g).2.2 k hgk)
  let m := μ f (Strict f b c.val)
  refine ⟨m⁻¹.toReal * C, mul_nonneg ENNReal.toReal_nonneg hC.le, fun h hh => ?_⟩
  let strip (j : Exc c.val) : Set (W d n) :=
    (fun w => ∑ i, GapCoeff j i * w i) ⁻¹' Icc (-gap j 0) (-gap j 0 + h)
  let H := strip g ∩ strip k
  have hH : MeasurableSet H := by
    apply MeasurableSet.inter <;> apply measurableSet_Icc.preimage <;> fun_prop
  have hsubset : nearTie c {g} h ∩ nearTie c {k} h ⊆ incl c ⁻¹' H := by
    intro w hw
    simp only [nearTie, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left] at hw
    simp only [H, strip, mem_preimage, incl, mem_inter_iff, mem_Icc]
    rw [(excursion_affine g).1, (excursion_affine k).1] at hw
    exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
      ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hbox : mass (μ f) H ≤ C * h * h := by
    have hH_eq : H = {w |
        (∑ i, GapCoeff g i * w i) ∈ Icc (-gap g 0) (-gap g 0 + h) ∧
        (∑ i, GapCoeff k i * w i) ∈ Icc (-gap k 0) (-gap k 0 + h)} := rfl
    change ((Measure.pi (fun _ : Site d n => μf f)) H).toReal ≤ C * h * h
    rw [hH_eq]
    simpa only [hlaw] using hstrips (-gap g 0) (-gap k 0) h h hh hh
  have hcond := Measure.le_iff'.mp (incl_cell_le hf.1 c) H
  have hIncl : Measurable (incl c) := measurable_subtypeVal
  rw [Measure.map_apply hIncl hH, smul_apply, smul_eq_mul] at hcond
  have hfin : m⁻¹ * μ f H ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr c.property.ne') (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hcond
  rw [ENNReal.toReal_mul] at hreal
  calc
    _ ≤ mass (Pπ c) (incl c ⁻¹' H) := measureReal_mono hsubset
    _ ≤ m⁻¹.toReal * mass (μ f) H := hreal
    _ ≤ (m⁻¹.toReal * C) * h * h := by
      calc
        _ ≤ m⁻¹.toReal * (C * h * h) := mul_le_mul_of_nonneg_left hbox ENNReal.toReal_nonneg
        _ = _ := by ring

/-- The finite Bonferroni step of `eq:cost`. At fixed cell and fixed excursion
family, each distinct pair has vanishing overlap after division by the width. -/
theorem near_tie_union (hf : Normalized f) (c : Cell f b hn) (S : Finset (Exc c.val)) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Tendsto (rightQuot (fun h => mass (Pπ c) (nearTie c S h))) rightTime
      (𝓝 (∑ g ∈ S, ν hf c g)) := by
  classical
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  have ht : Tendsto (fun t : PosTime => t.val) rightTime (𝓝 (0 : ℝ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  -- Each pair contributes O(h²) to the overlap and therefore vanishes after division.
  have hpair (g k : Exc c.val) (hgk : k ≠ g) :
      Tendsto (rightQuot (fun h => mass (Pπ c) (nearTie c {g} h ∩ nearTie c {k} h)))
        rightTime (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := nearTie_pair_bound hf c g k hgk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ht.const_mul C) ?_ ?_
    · intro t
      exact div_nonneg ENNReal.toReal_nonneg t.property.le
    · intro t
      exact (div_le_iff₀ t.property).2 (hC t.val t.property.le)
  -- Add one strip at a time, bounding its overlap with the accumulated union.
  induction S using Finset.induction_on with
  | empty =>
      have he (h : ℝ) : nearTie c ∅ h = ∅ := by
        ext w
        simp [nearTie]
      rw [Finset.sum_empty]
      refine tendsto_const_nhds.congr fun t => ?_
      change 0 = ((Pπ c) (nearTie c ∅ t.val)).toReal / t.val
      rw [he, measure_empty, ENNReal.toReal_zero, zero_div]
  | insert g S hg ih =>
      have hset (h : ℝ) : nearTie c (insert g S) h = nearTie c {g} h ∪ nearTie c S h := by
        ext w
        simp only [nearTie, mem_union, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left,
          Finset.mem_insert, or_and_right, exists_or]
      have hoverlap (h : ℝ) : nearTie c {g} h ∩ nearTie c S h =
          ⋃ k ∈ S, nearTie c {g} h ∩ nearTie c {k} h := by
        ext w
        simp only [nearTie, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, exists_eq_left,
          mem_iUnion]
        constructor
        · rintro ⟨hg', k, hk, hk'⟩
          exact ⟨k, hk, hg', hk'⟩
        · rintro ⟨k, hk, hg', hk'⟩
          exact ⟨hg', k, hk, hk'⟩
      have herror : Tendsto (rightQuot (fun h =>
          mass (Pπ c) (nearTie c {g} h ∩ nearTie c S h))) rightTime (𝓝 0) := by
        have hsum : Tendsto (fun t : PosTime => ∑ k ∈ S, rightQuot
            (fun h => mass (Pπ c) (nearTie c {g} h ∩ nearTie c {k} h)) t)
            rightTime (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using
            tendsto_finsetSum S (fun k hk => hpair g k (fun e => hg (e ▸ hk)))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
        · intro t
          exact div_nonneg ENNReal.toReal_nonneg t.property.le
        · intro t
          simp only [rightQuot, ← Finset.sum_div, hoverlap]
          exact div_le_div_of_nonneg_right (measureReal_biUnion_finset_le _ _) t.property.le
      rw [Finset.sum_insert hg, ← sub_zero (ν hf c g + _)]
      have hlim := ((gap_rate hf c g).2.2.add ih).sub herror
      refine hlim.congr fun t => ?_
      have hBonferroni := measureReal_union_add_inter
        (μ := Pπ c) (s := nearTie c {g} t.val) (t := nearTie c S t.val)
        (measurableSet_nearTie c S t.val)
      simp only [rightQuot, gapMass, hset, ← add_div, ← sub_div]
      exact congrArg (fun x : ℝ => x / t.val) (eq_sub_of_add_eq hBonferroni).symm

end
end VarianceBound.Fluctuation
