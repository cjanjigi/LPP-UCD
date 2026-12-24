module

public import VarianceBound.Comparison.TranslationRate
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Analysis.AffineMarginal
import VarianceBound.Analysis.MarginalFinite

@[expose] public section

open Filter MeasureTheory Measure Set
open scoped BigOperators ENNReal NNReal Topology

namespace VarianceBound

noncomputable section

section Affine

variable {J : Type*} [Fintype J]

/-- A volume-preserving change of variables supplies the marginal used in `eq:cost`. Identify the
one-coordinate product target with the real line, preserving Lebesgue measure. -/
theorem map_affine_real_pdf (p : PDF (V J)) (hp : LogConcave₀ p)
    (T : V J →ᵃ[ℝ] ℝ) (hT : Function.Surjective T) :
    ∃ q : ℝ → ℝ≥0∞, Measurable q ∧ LogConcave₀ q ∧
      (∀ x, q x < ⊤) ∧ p.law.map T = volume.withDensity q := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let L := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hL : (L : ℝ → V (Fin 1)) = e.symm := rfl
  let A := L.toLinearMap.toAffineMap.comp T
  obtain ⟨q, hq, hlq, hfin, hmap⟩ := map_affine_pdf p p.measurable_density hp p.unit_mass A
    (L.surjective.comp hT)
  have hTmeas : Measurable T := T.continuous_of_finiteDimensional.measurable
  have hA : (A : V J → V (Fin 1)) = e.symm ∘ T := by
    dsimp only [A, AffineMap.comp_apply]
    rfl
  refine ⟨q ∘ e.symm, hq.comp e.symm.measurable, hL ▸ lc_pull hlq L.toLinearMap.toAffineMap,
    fun x => hfin _, ?_⟩
  have hcompose : (e : V (Fin 1) → ℝ) ∘ A = T := by
    rw [hA, ← Function.comp_assoc]
    exact congrArg (· ∘ T) (funext e.apply_symm_apply)
  have hAmeas : Measurable A := hA ▸ e.symm.measurable.comp hTmeas
  rw [← hcompose, ← Measure.map_map e.measurable hAmeas, PDF.law, hmap]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← (volume_preserving_funUnique (Fin 1) ℝ).map_eq,
    setLIntegral_map hs (hq.comp e.symm.measurable) e.measurable]
  exact lintegral_congr fun x => congrArg q (e.symm_apply_apply x).symm

/-- The one-weight integration in `eq:cost`. With a unit coefficient,
freezing the other coordinates gives a translated copy of the one-site law. -/
theorem map_affine_le_volume_of_unit_coeff (m : Measure ℝ) [IsProbabilityMeasure m]
    (hm : m ≤ volume) (a : V J) (i : J) (hi : a i = 1) (r : ℝ) :
    (Measure.pi (fun _ : J => m)).map (fun w => r + ∑ j, a j * w j) ≤ volume := by
  classical
  let P := {j : J // j = i}
  let E := {j : J // j ≠ i}
  let : Unique P :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.property⟩
  let : Fintype P := Subtype.fintype (· = i)
  let : Fintype E := Subtype.fintype (· ≠ i)
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => ℝ) (· = i)
  let coords := split.trans ((MeasurableEquiv.funUnique P ℝ).prodCongr (.refl (V E)))
  let mE := Measure.pi (fun _ : E => m)
  have hcoords : MeasurePreserving coords (Measure.pi fun _ : J => m) (m.prod mE) :=
    ((measurePreserving_eval (fun _ : P => m) (default : P)).prod (MeasurePreserving.id mE)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : J => m) (· = i))
  let offset : V E → ℝ := fun y => r + ∑ j : E, a j.val * y j
  let value : ℝ × V E → ℝ := fun z => z.1 + offset z.2
  have hvalue : Measurable value := by
    dsimp only [value, offset]
    fun_prop
  have hformula : value ∘ coords = fun w => r + ∑ j, a j * w j := by
    funext w
    have hsum : (∑ j : P, a j.val * w j) + (∑ j : E, a j.val * w j) = ∑ j, a j * w j :=
      Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => a j * w j)
    rw [← hsum, Fintype.sum_unique]
    change w i + (r + ∑ j : E, a j.val * w j) =
      r + (a i * w i + ∑ j : E, a j.val * w j)
    rw [hi, one_mul, add_left_comm]
  rw [← hformula, ← Measure.map_map hvalue hcoords.measurable, hcoords.map_eq]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hvalue hs, Measure.prod_apply_symm (hvalue hs)]
  -- Each section is a translate of the tested set.
  calc
    _ ≤ ∫⁻ _ : V E, volume s ∂mE := by
      apply lintegral_mono
      intro y
      refine (Measure.le_iff'.mp hm _).trans_eq ?_
      let t : ℝ → ℝ := (· + offset y)
      change volume (t ⁻¹' s) = volume s
      rw [← Measure.map_apply (show Measurable t from measurable_id.add_const _) hs, map_add_right_eq_self]
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end Affine

private theorem exists_right_limit_of_bounded_lc {q : ℝ → ℝ≥0∞} (hq : LogConcave₀ q)
    {B : ℝ≥0} (hB : ∀ x, q x ≤ B) :
    ∃ a : ℝ, Tendsto (fun x => (q x).toReal) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  let g : ℝ → ℝ := fun x => (q x).toReal
  have hfin (x : ℝ) : q x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hB x)
  have hu (x : ℝ) : g x ≤ B := ENNReal.toReal_mono ENNReal.coe_ne_top (hB x)
  -- Convex strict superlevels give the one-dimensional monotonicity near zero.
  have hmid {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
      min (g x) (g z) ≤ g y := by
    by_contra! h
    have hx : q y < q x := (ENNReal.toReal_lt_toReal (hfin y) (hfin x)).mp
      (h.trans_le (min_le_left ..))
    have hz : q y < q z := (ENNReal.toReal_lt_toReal (hfin y) (hfin z)).mp
      (h.trans_le (min_le_right ..))
    have hy := (convex_iff_ordConnected.mp (lc_levels hq (q y))).out hx hz ⟨hxy, hyz⟩
    exact lt_irrefl (q y) (show q y < q y from hy)
  by_cases hincrease : ∃ x y : ℝ, 0 < x ∧ x < y ∧ g x < g y
  · obtain ⟨x, y, hx, hxy, hgl⟩ := hincrease
    have hmono : MonotoneOn g (Ioo 0 x) := by
      intro u _ v hv huv
      have hvx : g v ≤ g x := by
        have h := hmid hv.2.le hxy.le
        by_contra! h'
        exact (not_lt_of_ge h) (lt_min h' hgl)
      have h := hmid huv (hv.2.trans hxy).le
      by_contra! h'
      exact (not_lt_of_ge h) (lt_min h' (hvx.trans_lt hgl))
    exact ⟨_, hmono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hx)
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩⟩
  · have hanti : AntitoneOn g (Ioi 0) := by
      intro x hx y _ hxy
      rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      · exact le_of_not_gt fun h => hincrease ⟨x, y, hx, hxy, h⟩
    exact ⟨_, hanti.tendsto_nhdsGT ⟨B, by rintro _ ⟨z, _, rfl⟩; exact hu z⟩⟩

/-- The averaging step in `eq:cost`. A bounded log-concave marginal has a
right limit, and its averages over the positive intervals converge to that limit. -/
theorem exists_tendsto_rightQuot_withDensity_Ioc {q : ℝ → ℝ≥0∞} (hm : Measurable q)
    (hq : LogConcave₀ q) (hmass : LInt q = 1) :
    ∃ a : ℝ, Tendsto (rightQuot (fun h => ((volume.withDensity q) (Ioc 0 h)).toReal))
      rightTime (𝓝 a) := by
  -- Use the finite global bound for a one-dimensional log-concave density.
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let L := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hm' : Measurable (q ∘ e) := hm.comp e.measurable
  have hmass' : LInt (q ∘ e) = 1 := by
    exact ((volume_preserving_funUnique (Fin 1) ℝ).lintegral_comp hm).trans hmass
  have hl' : LogConcave₀ (q ∘ e) := lc_pull hq L.toLinearMap.toAffineMap
  obtain ⟨B, hB⟩ := lc_bounded _ hm' hl' (hmass'.symm ▸ zero_lt_one)
    (hmass'.symm ▸ ENNReal.one_lt_top)
  have hBq (x : ℝ) : q x ≤ B := by simpa only [Function.comp_apply, e.apply_symm_apply] using hB (e.symm x)
  obtain ⟨a, ha⟩ := exists_right_limit_of_bounded_lc hq hBq
  have hfin (x : ℝ) : q x < ⊤ := (hBq x).trans_lt ENNReal.coe_lt_top
  have hfi : Integrable (fun x => (q x).toReal) volume := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).mp
    simpa only [ENNReal.ofReal_toReal (hfin _).ne, hmass] using ENNReal.one_ne_top
  have havg (t : PosTime) :
      rightQuot (fun h => ((volume.withDensity q) (Ioc 0 h)).toReal) t =
        (∫ x in Ioc 0 (t : ℝ), (q x).toReal) / t.val := by
    rw [rightQuot, withDensity_apply _ measurableSet_Ioc,
      integral_toReal hm.aemeasurable (Eventually.of_forall hfin)]
  have hconst (k : ℝ) (t : PosTime) : (∫ _ in Ioc 0 (t : ℝ), k) = t.val * k := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal t.property.le]
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ t : PosTime in rightTime, t.val < δ :=
    (tendsto_comap.mono_right nhdsWithin_le_nhds).eventually_lt_const hδ
  -- Bound the average between constants on a short interval.
  refine ⟨a, tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩⟩
  · have hmid : (l + a) / 2 < a := by linarith
    obtain ⟨δ, hδ, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((tendsto_order.1 ha).1 _ hmid)
    filter_upwards [hsmall δ hδ] with t ht
    have hle := setIntegral_mono_on (integrableOn_const (by simp : volume (Ioc 0 (t : ℝ)) ≠ ⊤))
      hfi.integrableOn measurableSet_Ioc
      (fun x hx => (he ⟨hx.1, hx.2.trans ht.le⟩).le)
    rw [hconst] at hle
    rw [havg, lt_div_iff₀ t.property]
    linarith only [hle, mul_lt_mul_of_pos_left (show l < (l + a) / 2 by linarith) t.property]
  · have hmid : a < (a + u) / 2 := by linarith
    obtain ⟨δ, hδ, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((tendsto_order.1 ha).2 _ hmid)
    filter_upwards [hsmall δ hδ] with t ht
    have hle := setIntegral_mono_on hfi.integrableOn
      (integrableOn_const (by simp : volume (Ioc 0 (t : ℝ)) ≠ ⊤)) measurableSet_Ioc
      (fun x hx => (he ⟨hx.1, hx.2.trans ht.le⟩).le)
    rw [hconst] at hle
    rw [havg, div_lt_iff₀ t.property]
    linarith only [hle, mul_lt_mul_of_pos_left (show (a + u) / 2 < u by linarith) t.property]

end
end VarianceBound
