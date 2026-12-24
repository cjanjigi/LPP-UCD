module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Lattice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux
import VarianceBound.Fluctuation.Model.Maximizer

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}

/-- The finite-product form of the `lem:notie` off-site avoidance lemma, used in
`sec:condition`. Adapted from `ae_ne_coordinate_of_measurable_off_site_of_no_atoms`. -/
private theorem ae_ne_coordinate_of_measurable_off_site_of_no_atoms
    {J : Type*} [Fintype J] (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (e : J) (F : (J → ℝ) → ℝ)
    (hF : @Measurable (J → ℝ) ℝ
      (⨆ (z : J) (_ : z ≠ e), MeasurableSpace.comap (fun w : J → ℝ => w z) inferInstance)
      inferInstance F) :
    ∀ᵐ w ∂Measure.pi (fun _ : J => ν), w e ≠ F w := by
  let m : J → MeasurableSpace (J → ℝ) :=
    fun z => MeasurableSpace.comap (fun w : J → ℝ => w z) inferInstance
  let law := Measure.pi (fun _ : J => ν)
  have hLe (z : J) : m z ≤ (inferInstance : MeasurableSpace (J → ℝ)) :=
    (measurable_pi_apply z).comap_le
  -- The off-site sigma algebra and the one-site sigma algebra are independent.
  have hCoordinates : iIndepFun (fun z (w : J → ℝ) => w z) law :=
    iIndepFun_pi (X := fun _ (t : ℝ) => t) (fun _ => aemeasurable_id)
  have hDisjoint : Disjoint {z : J | z ≠ e} ({e} : Set J) :=
    Set.disjoint_left.mpr fun _ hz he => hz (Set.mem_singleton_iff.mp he)
  have hSpaces := indep_iSup_of_disjoint hLe hCoordinates.iIndep hDisjoint
  have hSite : Measurable (fun w : J → ℝ => w e) := measurable_pi_apply e
  have hAmbient : Measurable F :=
    hF.mono (iSup_le fun z => iSup_le fun _ => hLe z) le_rfl
  have hIndep : IndepFun F (fun w : J → ℝ => w e) law := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s t hs ht
    have hSiteInSingleton : @Measurable (J → ℝ) ℝ
        (⨆ (z : J) (_ : z ∈ ({e} : Set J)), m z) inferInstance (fun w => w e) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le e
        (le_iSup_of_le (Set.mem_singleton e) le_rfl))
    exact (Indep_iff _ _ _).mp hSpaces _ _ (hF hs) (hSiteInSingleton ht)

  -- With the product joint law, each diagonal section is an atomless singleton.
  have hMarginal : law.map (fun w : J → ℝ => w e) = ν :=
    (measurePreserving_eval (fun _ : J => ν) e).map_eq
  let diagonal : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hDiagonal : MeasurableSet diagonal := measurableSet_eq_fun measurable_fst measurable_snd
  have hNull : ((law.map F).prod ν) diagonal = 0 := by
    apply Measure.measure_prod_null_of_ae_null hDiagonal
    refine Filter.Eventually.of_forall fun t => ?_
    have hSection : Prod.mk t ⁻¹' diagonal = ({t} : Set ℝ) := by
      ext s
      exact eq_comm
    change ν (Prod.mk t ⁻¹' diagonal) = 0
    rw [hSection, measure_singleton]

  -- Pull the null diagonal back to the equality event on the box.
  change ∀ᵐ w ∂law, w e ≠ F w
  rw [ae_iff]
  have hEvent : {w : J → ℝ | ¬w e ≠ F w} =
      (fun w : J → ℝ => (F w, w e)) ⁻¹' diagonal := by
    ext w
    change (¬w e ≠ F w) ↔ F w = w e
    rw [not_ne_iff, eq_comm]
  rw [hEvent, ← Measure.map_apply (hAmbient.prodMk hSite) hDiagonal,
    hIndep.map_prod_eq_prod_map_map hAmbient.aemeasurable hSite.aemeasurable, hMarginal]
  exact hNull

private theorem ae_score_ne (hf : LogConcaveDensity f) {π ρ : Rep b hn} (hne : π ≠ ρ) :
    ∀ᵐ w ∂(μ f : Measure (W d n)), score b π w ≠ score b ρ w := by
  classical
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  let : NullSingletonClass (μf f) :=
    inferInstanceAs (NullSingletonClass (volume.withDensity (ENNReal.ofReal ∘ f)))
  -- Choose a scored site of π that ρ does not visit.
  obtain ⟨i, hi⟩ : ∃ i, π.val.scoredSite i ≠ ρ.val.scoredSite i := by
    by_contra! h
    exact hne (rep_eq_of_scored h)
  let e := π.val.scoredSite i
  have hlevel {τ : Rep b hn} {j : Fin n} (h : τ.val.scoredSite j = e) : j = i := by
    apply Fin.ext
    simpa only [e, scoredSite_level] using congrArg (fun x : Site d n => level x.val) h
  have hπ (j : Fin n) (hj : j ∈ Finset.univ.erase i) : π.val.scoredSite j ≠ e :=
    fun h => (Finset.ne_of_mem_erase hj) (hlevel h)
  have hρ (j : Fin n) : ρ.val.scoredSite j ≠ e := by
    intro h
    obtain rfl := hlevel h
    exact hi h.symm

  -- A tie prescribes the omitted coordinate as a sum of off-site terms.
  let T (w : W d n) :=
    score b ρ w - ((∑ j ∈ Finset.univ.erase i, w (π.val.scoredSite j)) +
      (b π.val.endpoint).unbot π.property.1)
  let m : MeasurableSpace (W d n) :=
    ⨆ (z : Site d n) (_ : z ≠ e), MeasurableSpace.comap (fun w : W d n => w z) inferInstance
  have heval (z : Site d n) (hz : z ≠ e) : @Measurable _ ℝ m _ (fun w => w z) :=
    measurable_iff_comap_le.mpr (le_iSup_of_le z (le_iSup_of_le hz le_rfl))
  have hT : @Measurable _ ℝ m _ T :=
    ((Finset.measurable_sum _ fun j _ => heval _ (hρ j)).add_const _).sub
      ((Finset.measurable_sum _ fun j hj => heval _ (hπ j hj)).add_const _)
  filter_upwards [ae_ne_coordinate_of_measurable_off_site_of_no_atoms (μf f) e T hT] with w hw
  intro htie
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun j => w (π.val.scoredSite j)) (Finset.mem_univ i)
  unfold score at htie
  rw [← hsum] at htie
  apply hw
  dsimp only [T, e, score]
  linarith only [htie]

private theorem ae_open_support (hf : LogConcaveDensity f) :
    ∀ᵐ w ∂(μ f : Measure (W d n)), ∀ x, 0 < f (w x) := by
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  have hone : ∀ᵐ t ∂μf f, 0 < f t :=
    (ae_withDensity_iff hf.1.ennreal_ofReal).2
      (Filter.Eventually.of_forall fun _ h => ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h))
  exact ae_all_iff.mpr fun x =>
    (measurePreserving_eval (fun _ : Site d n => μf f) x).quasiMeasurePreserving.ae hone

/-- In `sec:condition`, almost every box field belongs to exactly one
positive-mass strict winner cell, by `representative_max` and null pairwise ties. -/
theorem strict_partition (hb : ∃ z, b z ≠ ⊥) (hf : OpenDensity f) :
    ∀ᵐ w ∂(μ f : Measure (W d n)), ∃! c : Cell f b hn, w ∈ Strict f b c.val := by
  classical
  -- Discard ties, then discard the finitely many strict events of zero mass.
  have hties : ∀ᵐ w ∂(μ f : Measure (W d n)),
      ∀ π ρ : Rep b hn, π ≠ ρ → score b π w ≠ score b ρ w := by
    simpa only [ae_all_iff] using
      (fun (π ρ : Rep b hn) h => ae_score_ne (f := f) hf.1 (π := π) (ρ := ρ) h)
  have hpositive : ∀ᵐ w ∂(μ f : Measure (W d n)),
      ∀ π : Rep b hn, w ∈ Strict f b π → 0 < μ f (Strict f b π) := by
    rw [ae_all_iff]
    intro π
    by_cases h : 0 < μ f (Strict f b π)
    · exact Filter.Eventually.of_forall fun _ _ => h
    · have hnull : ∀ᵐ w ∂(μ f : Measure (W d n)), w ∉ Strict f b π :=
        compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp (le_of_not_gt h))
      exact hnull.mono fun _ hmem hw => (hmem hw).elim

  -- Attainment and the absence of ties give a strict winner on the open support.
  filter_upwards [ae_open_support (d := d) (n := n) hf.1, hties, hpositive] with w hs ht hp
  obtain ⟨π, _, hmax⟩ := representative_max (b := b) (hn := hn) (hb := hb) w
  have hwin : w ∈ Strict f b π :=
    ⟨hs, fun ρ hρ => (hmax ρ).lt_of_ne (ht ρ π hρ)⟩
  refine ⟨⟨π, hp π hwin⟩, hwin, ?_⟩
  intro c hc
  apply Subtype.ext
  by_contra hne
  exact (lt_asymm (hwin.2 c.val hne)) (hc.2 π (Ne.symm hne))

private theorem strict_eq_inter (π : Rep b hn) :
    Strict f b π =
      (⋂ x : Site d n, {w : W d n | 0 < f (w x)}) ∩
      (⋂ g : Exc π, {w : W d n | 0 < gap g w}) := by
  ext w
  exact (and_congr_right fun _ => excursion_rule π w).trans (by simp only [mem_inter_iff,
    mem_iInter, mem_ofPred_eq])

private theorem measurableSet_strict (hf : OpenDensity f) (π : Rep b hn) :
    MeasurableSet (Strict f b π) := by
  -- Use the finite intersection of support and affine-gap conditions.
  rw [strict_eq_inter]
  refine (MeasurableSet.iInter fun x =>
    (measurable_pi_apply x) hf.2.measurableSet).inter ?_
  refine MeasurableSet.iInter fun g => measurableSet_lt measurable_const ?_
  rw [show gap g = (fun w => gap g 0 + ∑ x, GapCoeff g x * w x) from
    funext (excursion_affine g).1]
  exact measurable_const.add (Finset.measurable_sum _ fun x _ =>
    (measurable_pi_apply x).const_mul _)

private theorem site_density_lc (hf : LogConcaveDensity f) : LogConcave₀ (ENNReal.ofReal ∘ f) := by
  intro x y a s ha hs has
  have hs' : s = 1 - a := by linarith only [has]
  have h := hf.2.2.2.2 x y a ha (by linarith only [hs, has])
  change ENNReal.ofReal (f x) ^ a * ENNReal.ofReal (f y) ^ s ≤
    ENNReal.ofReal (f (a * x + s * y))
  rw [ENNReal.ofReal_rpow_of_nonneg (hf.2.1 x) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (hf.2.1 y) hs.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf.2.1 x) _), hs']
  exact ENNReal.ofReal_le_ofReal h

private theorem convex_strict (hf : OpenDensity f) (π : Rep b hn) :
    Convex ℝ (Strict f b π) := by
  rw [strict_eq_inter]
  refine (convex_iInter fun x => ?_).inter (convex_iInter fun g => ?_)
  · have h := lc_levels (lc_pull (site_density_lc hf.1)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Site d n => ℝ) x).toAffineMap) 0
    simpa only [Function.comp_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply,
      ENNReal.ofReal_pos] using h
  · let L : W d n →ₗ[ℝ] ℝ := ∑ x : Site d n, GapCoeff g x • LinearMap.proj x
    let T := AffineMap.const ℝ (W d n) (gap g 0) + L.toAffineMap
    have hT (w : W d n) : T w = gap g w := by
      rw [(excursion_affine g).1 w]
      simp only [T, add_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap, L,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [show {w | 0 < gap g w} = T ⁻¹' Ioi 0 from Set.ext fun w => by
      change (0 < gap g w) ↔ 0 < T w
      rw [hT]]
    exact (convex_Ioi (0 : ℝ)).affine_preimage T

private def boxDensity (f : ℝ → ℝ) (w : W d n) : ℝ≥0∞ :=
  ∏ x : Site d n, ENNReal.ofReal (f (w x))

private theorem measurable_boxDensity (hf : LogConcaveDensity f) :
    Measurable (boxDensity (d := d) (n := n) f) :=
  Finset.measurable_prod _ fun x _ => hf.1.ennreal_ofReal.comp (measurable_pi_apply x)

private theorem boxDensity_lc (hf : LogConcaveDensity f) :
    LogConcave₀ (boxDensity (d := d) (n := n) f) := by
  classical
  -- Multiply the log-concave one-site densities pulled back along evaluations.
  have hprod (s : Finset (Site d n)) :
      LogConcave₀ (fun w : W d n => ∏ x ∈ s, ENNReal.ofReal (f (w x))) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, LogConcave₀, ENNReal.one_rpow, mul_one, le_refl,
        implies_true]
    | insert x s hx ih =>
      simp only [Finset.prod_insert hx]
      exact lc_mul (lc_pull (site_density_lc hf)
        (LinearMap.proj (R := ℝ) (φ := fun _ : Site d n => ℝ) x).toAffineMap) ih
  exact hprod Finset.univ

private theorem box_law_density (hf : LogConcaveDensity f) :
    (μ f : Measure (W d n)) = volume.withDensity (boxDensity f) := by
  let : Fact (LogConcaveDensity f) := ⟨hf⟩
  -- The finite product law and the product density agree on measurable rectangles.
  unfold μ
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ w : W d n, boxDensity f w
      ∂((Measure.pi fun _ : Site d n => (volume : Measure ℝ)).restrict (univ.pi s))) = _
  rw [Measure.restrict_pi_pi]
  have hInt : Integrable (fun w : W d n => ∏ x : Site d n, f (w x))
      (Measure.pi fun x => volume.restrict (s x)) :=
    Integrable.fintype_prod (fun _ => hf.2.2.1.restrict)
  simp only [boxDensity, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hf.2.1 _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => hf.2.1 _),
    integral_fintype_prod_eq_prod (fun _ : Site d n => f),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg fun _ => hf.2.1 _)]
  exact Finset.prod_congr rfl fun x _ => by
    rw [μf, withDensity_apply _ (hs x),
      ofReal_integral_eq_lintegral_ofReal hf.2.2.1.restrict
        (Filter.Eventually.of_forall hf.2.1)]
    rfl

private theorem map_cell_law (hf : OpenDensity f) (c : Cell f b hn) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    (Pπ c).map (incl c) = volume.withDensity (pπ c) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  have hS := measurableSet_strict hf c.val
  -- Inclusion carries the subtype measure to the normalized box restriction.
  rw [Pπ, incl, Measure.map_smul _ measurable_subtypeVal.aemeasurable, map_comap_subtypeVal hS]
  have hrestrict := congrArg (fun ν : Measure (W d n) => ν.restrict (Strict f b c.val))
    (box_law_density hf.1)
  rw [hrestrict]
  -- Restrict the product density and multiply by the reciprocal mass.
  rw [restrict_withDensity hS, ← withDensity_indicator hS,
    ← withDensity_smul _ (measurable_boxDensity hf.1 |>.indicator hS)]
  congr 1
  funext w
  rw [pπ, Pi.smul_apply, smul_eq_mul, mul_comm, ← indicator_mul_const]
  simp only [boxDensity, div_eq_mul_inv]

/-- The conditioned law in `sec:condition` has the restricted, normalized
product density. This density is log-concave. The maximum on the cell
equals the representative's score by `representative_max`. -/
theorem cell_law {hb : ∃ z, b z ≠ ⊥} (hf : OpenDensity f) (c : Cell f b hn) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    MeasurableSet (Strict f b c.val) ∧
    (Pπ c).map (incl c) = volume.withDensity (pπ c) ∧ LogConcave₀ (pπ c) ∧
    (∀ w : Ωπ c, Fbox b hb w.val = score b c.val w.val) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  refine ⟨measurableSet_strict hf c.val, map_cell_law hf c, ?_, ?_⟩
  · -- The normalized product is log-concave on the convex strict event.
    have hfinite : (μ f (Strict f b c.val))⁻¹ < ⊤ :=
      lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr c.property.ne')
    have hlc := lc_indicator (lc_scale (boxDensity_lc (d := d) (n := n) hf.1) _ hfinite)
      (convex_strict hf c.val)
    simpa only [pπ, boxDensity, div_eq_mul_inv, mul_comm] using hlc
  · -- The cell representative must be the one attaining the maximum.
    intro w
    obtain ⟨π, hπ, hmax⟩ := representative_max (b := b) (hn := hn) (hb := hb) w.val
    have heq : π = c.val := by
      by_contra hne
      exact (not_lt_of_ge (hmax c.val)) (w.property.2 π hne)
    exact hπ.symm.trans (congrArg (fun ρ => score b ρ w.val) heq)

/-- The normalized density in `sec:condition` is measurable and has unit mass,
as follows from the inclusion law of the positive-mass cell. -/
theorem cell_density_mass (hf : OpenDensity f) (c : Cell f b hn) :
    letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
    Measurable (pπ c) ∧ LInt (pπ c) = 1 := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  refine ⟨((measurable_boxDensity hf.1).div_const _).indicator (measurableSet_strict hf c.val), ?_⟩
  -- The pushforward of a cell probability has mass one on the whole box.
  have h := congrArg (fun ν : Measure (W d n) => ν univ) (map_cell_law hf c)
  rw [incl, map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, restrict_univ] at h
  exact h.symm

/-- The conditional density of `sec:condition`, packaged with its unit mass. -/
def cellPDF (hf : OpenDensity f) (c : Cell f b hn) : PDF (W d n) :=
  letI : Fact (LogConcaveDensity f) := ⟨hf.1⟩
  ⟨pπ c, (cell_density_mass hf c).1, (cell_density_mass hf c).2⟩

/-- The packaged density of `sec:condition` is log-concave and
`cell_law`. -/
theorem cell_pdf_lc (hf : OpenDensity f) (c : Cell f b hn) : LogConcave₀ (cellPDF hf c) := by
  have hb : ∃ z, b z ≠ ⊥ := ⟨c.val.val.endpoint, c.val.property.1⟩
  exact (cell_law (hb := hb) hf c).2.2.1

end
end VarianceBound.Fluctuation
