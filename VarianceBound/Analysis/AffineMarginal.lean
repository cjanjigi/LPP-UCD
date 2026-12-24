module

public import VarianceBound.Analysis.LogConcavity
public import VarianceBound.Common.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.Finiteness.Prod
import VarianceBound.Analysis.MarginalFinite
import VarianceBound.Analysis.Prekopa

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace VarianceBound

local notation "LC" => LogConcave₀

/-- Projecting a product-space
density onto its first coordinate integrates out the second coordinate. -/
theorem map_marginal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p : X × Y → ℝ≥0∞) (hm : Measurable p) :
    ((μ.prod ν).withDensity p).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, p (x, y) ∂ν) := by
  -- Test on a measurable set and express its preimage by an indicator.
  refine Measure.ext fun s hs => ?_
  have hpre : MeasurableSet (Prod.fst ⁻¹' s : Set (X × Y)) := measurable_fst hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ hpre, withDensity_apply _ hs,
    ← lintegral_indicator hpre, ← lintegral_indicator hs]
  -- Tonelli leaves the indicator constant in the inner integral.
  rw [lintegral_prod _ (hm.indicator hpre).aemeasurable]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem, hx]
  · simp [Set.indicator_of_notMem, hx]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- A right inverse to
the linear part supplies the first coordinates, and a kernel basis supplies
the remaining coordinates. -/
private theorem exists_affine_fiber_chart (T : V I →ᵃ[ℝ] V J) (hT : Function.Surjective T) :
    ∃ (k : ℕ) (E : V J × V (Fin k) ≃ᵃ[ℝ] V I), ∀ w, T (E w) = w.1 := by
  classical
  let A := T.linear
  let b := T 0
  have hdecomp (z : V I) : T z = A z + b := congrFun T.decomp z
  -- The linear part is onto, since the affine offset can be added to any target.
  have hA : Function.Surjective A := by
    intro x
    obtain ⟨z, hz⟩ := hT (x + b)
    rw [hdecomp] at hz
    exact ⟨z, add_right_cancel hz⟩
  obtain ⟨S, hS⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  have hAS (x : V J) : A (S x) = x := LinearMap.congr_fun hS x
  let K := Fin (Module.finrank ℝ (LinearMap.ker A))
  let B : V K ≃ₗ[ℝ] LinearMap.ker A := (Module.finBasis ℝ (LinearMap.ker A)).equivFun.symm
  have hB (y : V K) : A (B y : V I) = 0 := (B y).property
  -- The inverse extracts Az and expands the residual z - S(Az) in the kernel basis.
  let residual (z : V I) : LinearMap.ker A :=
    ⟨z - S (A z), by rw [LinearMap.mem_ker, map_sub, hAS, sub_self]⟩
  let F : V J × V K →ₗ[ℝ] V I := S.coprod ((LinearMap.ker A).subtype.comp B.toLinearMap)
  have hF (w : V J × V K) : F w = S w.1 + (B w.2 : V I) := rfl
  have hAF (w : V J × V K) : A (F w) = w.1 := by
    rw [hF, map_add, hAS, hB, add_zero]
  let E₀ : (V J × V K) ≃ₗ[ℝ] V I :=
    { toEquiv :=
        { toFun := F
          invFun := fun z => (A z, B.symm (residual z))
          left_inv := by
            intro w
            refine Prod.ext (hAF w) (B.injective ?_)
            rw [LinearEquiv.apply_symm_apply]
            apply Subtype.ext
            change F w - S (A (F w)) = (B w.2 : V I)
            rw [hAF, hF, add_sub_cancel_left]
          right_inv := by
            intro z
            rw [hF, LinearEquiv.apply_symm_apply]
            change S (A z) + (z - S (A z)) = z
            exact add_sub_cancel _ _ }
      map_add' := F.map_add
      map_smul' := F.map_smul }
  -- Shift the chart by the lift of the negative affine offset.
  let E := E₀.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (-S b))
  refine ⟨_, E, fun w => ?_⟩
  have hE : E w = F w - S b := by
    change F w + -S b = F w - S b
    rw [sub_eq_add_neg]
  rw [hdecomp, hE, map_sub, hAF, hAS, sub_add_cancel]

/-- The inverse
affine chart maps Lebesgue measure to the product volume scaled by the
absolute determinant of the chart's linear part in product coordinates. -/
private theorem map_affine_fiber_volume {K : Type*} [Fintype K]
    (E : V J × V K ≃ᵃ[ℝ] V I) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧
      Measure.map E.symm volume = c • (volume : Measure (V J × V K)) := by
  classical
  -- Reindex the product coordinates as a single field without changing volume.
  have hcard : Fintype.card I = Fintype.card (J ⊕ K) := by
    have h := E.linear.finrank_eq
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_pi] at h
    rw [Fintype.card_sum]
    exact h.symm
  let e : I ≃ J ⊕ K := Fintype.equivOfCardEq hcard
  let F : V I ≃ₗ[ℝ] (V J × V K) :=
    (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e).trans
      (LinearEquiv.sumPiEquivProdPi ℝ J K (fun _ => ℝ))
  have hFvol : MeasurePreserving F volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ K => ℝ)).comp
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e)
  -- Express the inverse chart as a translation, the inverse linear map, and reindexing.
  let U : V I ≃ₗ[ℝ] V I := F.trans E.linear
  let c := ENNReal.ofReal |LinearMap.det U.toLinearMap|
  have hdet : LinearMap.det U.toLinearMap ≠ 0 := U.isUnit_det'.ne_zero
  have hU : Measure.map U.symm (volume : Measure (V I)) = c • volume := by
    change Measure.map (U.symm.toLinearMap : V I → V I) volume = c • volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi U.symm.isUnit_det'.ne_zero,
      LinearEquiv.det_coe_symm, inv_inv]
  let shift : V I → V I := fun z => z + -E 0
  have hshift : MeasurePreserving shift volume volume :=
    measurePreserving_add_right volume (-E 0)
  have hinv : (E.symm : V I → V J × V K) = F ∘ U.symm ∘ shift := by
    funext z
    apply E.injective
    rw [AffineEquiv.apply_symm_apply]
    have hlinear : E.linear (F (U.symm (shift z))) = shift z := U.apply_symm_apply _
    change z = E.toAffineMap (F (U.symm (shift z)))
    rw [congrFun E.toAffineMap.decomp _, Pi.add_apply]
    change z = E.linear (F (U.symm (shift z))) + E 0
    rw [hlinear]
    simp [shift]
  -- The inverse determinant and the direction of pushforward cancel the reciprocal.
  refine ⟨c, ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet), ENNReal.ofReal_lt_top, ?_⟩
  have hmU : Measurable U.symm := U.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [hinv, ← Measure.map_map hFvol.measurable (hmU.comp hshift.measurable),
    ← Measure.map_map hmU hshift.measurable, hshift.map_eq, hU,
    Measure.map_smul _ hFvol.measurable.aemeasurable, hFvol.map_eq]

/-- The pushforward of a unit-mass measurable
log-concave density by a surjective affine map has an everywhere finite
measurable log-concave density. -/
theorem map_affine_pdf (p : V I → ℝ≥0∞) (hm : Measurable p) (hl : LC p)
    (hmass : LInt p = 1) (T : V I →ᵃ[ℝ] V J) (hT : Function.Surjective T) :
    ∃ q : V J → ℝ≥0∞, Measurable q ∧ LC q ∧ (∀ x, q x < ⊤) ∧
      (volume.withDensity p).map T = volume.withDensity q := by
  obtain ⟨k, E, hE⟩ := exists_affine_fiber_chart T hT
  obtain ⟨c, _, hcfin, hvol⟩ := map_affine_fiber_volume E
  have hmE : Measurable E := E.continuous_of_finiteDimensional.measurable
  have hmInv : Measurable E.symm := E.symm.continuous_of_finiteDimensional.measurable
  -- Pull back the joint density and multiply by the Jacobian.
  let r : V J × V (Fin k) → ℝ≥0∞ := fun w => c * p (E w)
  have hmp : Measurable (p ∘ E) := hm.comp hmE
  have hmr : Measurable r := measurable_const.mul hmp
  have hlr : LC r := lc_scale (lc_pull hl E.toAffineMap) c hcfin
  have hlaw : (volume.withDensity p).map E.symm = volume.withDensity r := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmInv hs, withDensity_apply _ (hmInv hs), withDensity_apply _ hs]
    calc
      (∫⁻ z in E.symm ⁻¹' s, p z) = ∫⁻ w in s, (p ∘ E) w ∂Measure.map E.symm volume := by
        rw [setLIntegral_map hs hmp hmInv]
        simp only [Function.comp_apply, AffineEquiv.apply_symm_apply]
      _ = c * ∫⁻ w in s, (p ∘ E) w := by
        rw [hvol, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
      _ = ∫⁻ w in s, r w := (lintegral_const_mul _ hmp).symm
  -- The chart law preserves mass, and projection integrates the free coordinates.
  have hrmass : LInt r = 1 := by
    have huniv := congrArg (fun μ => μ Set.univ) hlaw
    rw [Measure.map_apply hmInv MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, Measure.restrict_univ] at huniv
    exact huniv.symm.trans hmass
  let q : V J → ℝ≥0∞ := fun x => ∫⁻ y, r (x, y)
  have hqLaw : (volume.withDensity p).map T = volume.withDensity q := by
    have hcompose : Prod.fst ∘ E.symm = (T : V I → V J) := by
      funext z
      rw [Function.comp_apply, ← hE (E.symm z), AffineEquiv.apply_symm_apply]
    rw [← hcompose, ← Measure.map_map measurable_fst hmInv, hlaw]
    exact map_marginal volume volume r hmr
  -- Theorems A and C apply to the same pointwise marginal.
  obtain ⟨C, hC⟩ := marginal_bounded hmr hlr (hrmass.symm ▸ zero_lt_one) (hrmass.symm ▸ ENNReal.one_lt_top)
  have hqfin (x : V J) : q x < ⊤ := (hC x).trans_lt ENNReal.coe_lt_top
  -- Lemma 21 identifies the real marginal on every fiber.
  obtain ⟨P, hP⟩ := lc_bounded p hm hl (hmass.symm ▸ zero_lt_one) (hmass.symm ▸ ENNReal.one_lt_top)
  let rReal := fun w => (r w).toReal
  have hLift : ENNReal.ofReal ∘ rReal = r := by
    funext w
    exact ENNReal.ofReal_toReal
      (ENNReal.mul_lt_top hcfin ((hP (E w)).trans_lt ENNReal.coe_lt_top)).ne
  have hmSection (x : V J) : Measurable (fun y => rReal (x, y)) :=
    hmr.ennreal_toReal.comp measurable_prodMk_left
  have hNonneg (x : V J) : 0 ≤ᵐ[volume] (fun y => rReal (x, y)) :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have hSectionLift (x : V J) (y : V (Fin k)) : ENNReal.ofReal (rReal (x, y)) = r (x, y) :=
    congrFun hLift (x, y)
  have hInt (x : V J) : Integrable (fun y => rReal (x, y)) volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable (hmSection x).aestronglyMeasurable (hNonneg x)).mp ?_
    simpa only [hSectionLift] using (hqfin x).ne
  obtain ⟨hqReal, _, hlqReal⟩ :=
    prekopa_real hmr.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) (hLift.symm ▸ hlr) hInt
  have hqLift : (fun x => ENNReal.ofReal (∫ y, rReal (x, y))) = q := by
    funext x
    rw [ofReal_integral_eq_lintegral_ofReal (hInt x) (hNonneg x)]
    exact lintegral_congr (hSectionLift x)
  exact ⟨q, hqLift ▸ hqReal.ennreal_ofReal, hqLift ▸ hlqReal, hqfin, hqLaw⟩

/-- Replacing the real coordinate by its sum
with an affine function of the retained coordinates translates each fiber
and gives the displayed joint density. -/
theorem map_sum_coordinate (p : ℝ × V I → ℝ≥0∞) (hm : Measurable p)
    (c : V I →ᵃ[ℝ] ℝ) :
    (volume.withDensity p).map (fun x => (x.1 + c x.2, x.2)) =
      volume.withDensity (fun x => p (x.1 - c x.2, x.2)) := by
  let S : ℝ × V I → ℝ × V I := fun x => (x.1 + c x.2, x.2)
  let R : ℝ × V I → ℝ × V I := fun x => (x.1 - c x.2, x.2)
  have hc : Measurable c := c.continuous_of_finiteDimensional.measurable
  have hS : Measurable S := (measurable_fst.add (hc.comp measurable_snd)).prodMk measurable_snd
  have hR : Measurable R := (measurable_fst.sub (hc.comp measurable_snd)).prodMk measurable_snd
  -- Equality of integrals for measurable nonnegative tests gives equality of measures.
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  rw [lintegral_map hΦ hS]
  change (∫⁻ w, (Φ ∘ S) w ∂volume.withDensity p) = ∫⁻ w, Φ w ∂volume.withDensity (p ∘ R)
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (hΦ.comp hS),
    lintegral_withDensity_eq_lintegral_mul _ (hm.comp hR) hΦ]
  -- Tonelli allows the translation to be performed with the retained coordinate fixed.
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (hm.mul (hΦ.comp hS)).aemeasurable,
    lintegral_prod_symm _ ((hm.comp hR).mul hΦ).aemeasurable]
  refine lintegral_congr fun v => ?_
  have htranslate := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun s => p (R (s, v)) * Φ (s, v)) (c v)
  simpa only [Pi.mul_apply, Function.comp_apply, S, R, add_sub_cancel_right] using htranslate

end VarianceBound
