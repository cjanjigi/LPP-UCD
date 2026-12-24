module

public import VarianceBound.GrowthRoughness.Frozen.Results.IsMomentConstant
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsDensityConstant
public import VarianceBound.GrowthRoughness.Frozen.Stationary.ExpectedWidthSq
public import VarianceBound.GrowthRoughness.Frozen.Stationary.SaturationWidth
import VarianceBound.GrowthRoughness.Proof.StationaryWidth
import VarianceBound.GrowthRoughness.Frozen.Setting.HeightMeasurable
import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAtEqMap
import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLawIid
import VarianceBound.GrowthRoughness.Frozen.Stationary.ProfileWidthSqCenter
import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity
import Mathlib.Probability.Independence.InfinitePi
import VarianceBound.GrowthRoughness.Frozen.Setting.WidthAtMeasurable

@[expose] public section

open VarianceBound.Fluctuation MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace VarianceBound.GrowthRoughness

universe u

/-- The saturation lower bound in `thm:stat(c)` uses the supplied moment constant
from `cor:moments` and assumes `stationary_width_provider` (`thm:stat(b)`) for finiteness of the stationary squared width. -/
theorem stationary_lower_bound_provider_of_deps
    (h_stationary_width_provider : ∀ (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
      (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ),
      ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
        ∀ g : Sites D (.torus L) → ℝ,
          ∃ hfin_t : ∀ t : ℕ, Integrable (deterministicWidthSq (D := D) (L := L) g t)
              (noiseLaw D (.torus L) f hf).val,
            Tendsto (fun t => expectedWidthSq (D := D) (L := L) f hf g t (hfin_t t))
              atTop (𝓝 (saturationWidth μ hμ hfin ^ 2)))
    (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (_hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (_hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
        saturationWidth μ hμ hfin := by
  obtain ⟨hfin, _⟩ := h_stationary_width_provider D L f hf μ hμ
  refine ⟨hfin, ?_⟩
  -- Sample the representative vanishing at zero and the canonical noise independently.
  let e : ULift.{u} (CenteredProfile D L) ≃ᵐ CenteredProfile D L := MeasurableEquiv.ulift
  let ν := noiseLaw D (.torus L) f hf
  let Ω := ULift.{u} (CenteredProfile D L) × (ℕ × Sites D (.torus L) → ℝ)
  let P : Measure Ω := (μ.map e.symm : Measure _).prod (ν : Measure _)
  let : IsProbabilityMeasure P := by
    dsimp only [P]
    infer_instance
  let η (i : ℕ × Sites D (.torus L)) (ω : Ω) := ω.2 i
  let h₀ (ω : Ω) : Sites D (.torus L) → ℝ := (e ω.1).val
  have h₀_indep : IsIndependentInitial (D := D) (S := .torus L) P η h₀ := by
    have hm : Measurable (fun a => (e a).val) := measurable_subtypeVal.comp e.measurable
    exact ⟨hm.comp measurable_fst, indepFun_prod hm measurable_id⟩
  have hsnd : MeasurePreserving (Prod.snd : Ω → _) P (ν : Measure _) := measurePreserving_snd
  have hcanonical := noiseLaw_iid D (.torus L) f hf
  have hη : IIDNoise (D := D) (S := .torus L) P f hf η := by
    have hcoord i := (hcanonical.2 i).comp hsnd
    refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hcoord i).measurable)).2 ?_,
      hcoord⟩
    have hν := hcanonical.1.map_fun_eq_infinitePi_map (fun i => (hcanonical.2 i).measurable)
    change ν.toMeasure.map id = _ at hν
    rw [Measure.map_id] at hν
    change P.map Prod.snd = Measure.infinitePi (fun i => P.map (η i))
    rw [hsnd.map_eq, hν]
    exact congrArg Measure.infinitePi
      (funext fun i => (hcanonical.2 i).map_eq.trans (hcoord i).map_eq.symm)
  -- The representative starts with law μ and every kernel iterate preserves μ.
  have hinit : P.toProbabilityMeasure.map (centerProfile (D := D) (L := L) ∘ h₀) = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    have hcenter : centerProfile (D := D) (L := L) ∘ h₀ = e ∘ Prod.fst := by
      funext ω
      apply Subtype.ext
      funext x
      change (e ω.1).val x - (e ω.1).val 0 = (e ω.1).val x
      rw [(e ω.1).property, sub_zero]
    have hfst : MeasurePreserving (Prod.fst : Ω → _) P (μ.map e.symm : Measure _) :=
      measurePreserving_fst
    change P.map (centerProfile (D := D) (L := L) ∘ h₀) = μ.val
    rw [hcenter, ← Measure.map_map e.measurable measurable_fst, hfst.map_eq]
    exact e.map_map_symm
  have hiter : ∀ t, lawAt f hf μ t = μ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        apply ProbabilityMeasure.toMeasure_injective
        change (lawAt f hf μ t).val.bind (transitionKernel D L f hf) = μ.val
        rw [ih]
        exact congrArg Subtype.val hμ
  let H := centerProfile (D := D) (L := L) ∘ height (D := D) (S := .torus L) η h₀ L.val
  have hH : MeasurePreserving H P μ.val := by
    refine ⟨measurable_centerProfile.comp (height_measurable (fun i => (hη.2 i).measurable)
      h₀_indep.1 L.val), ?_⟩
    have hlaw := lawAt_eq_map hη h₀_indep L.val
    rw [hinit, hiter L.val] at hlaw
    exact hlaw.symm
  -- Centering preserves squared width, so the stationary finiteness applies at time L.
  let W := widthAt (D := D) (L := L) η h₀ L.val
  have hsq : profileWidthSq (D := D) (L := L) ∘ H = fun ω => (W ω) ^ 2 :=
    funext fun ω => profileWidthSq_center (height (D := D) (S := .torus L) η h₀ L.val ω)
  have hW_sq : Integrable (fun ω => (W ω) ^ 2) P := by
    rw [← hsq]
    exact hH.integrable_comp_of_integrable hfin
  have hW_meas : Measurable W :=
    widthAt_measurable (fun i => (hη.2 i).measurable) h₀_indep.1 L.val
  have hW : MemLp W 2 P :=
    (memLp_two_iff_integrable_sq hW_meas.aestronglyMeasurable).2 hW_sq
  have hRms : rmsWidth P W hW = saturationWidth μ hμ hfin := by
    unfold rmsWidth saturationWidth
    apply congrArg Real.sqrt
    rw [← hsq]
    have hmeas : AEStronglyMeasurable (profileWidthSq (D := D) (L := L)) (P.map H) :=
      hH.map_eq.symm ▸ hfin.aestronglyMeasurable
    change (∫ ω, profileWidthSq (H ω) ∂P) = _
    rw [← integral_map hH.measurable.aemeasurable hmeas, hH.map_eq]
    rfl
  -- Apply the root mean square clause of the supplied moment bound at t = L.
  have hb := (_hMoment f hf L hL L.val (by omega) Ω P η hη h₀ h₀_indep).2.2 hW
  change widthLowerBound c hc D cD hcD f hf (min L.val L.val) _ ≤ rmsWidth P W hW at hb
  simpa only [widthLowerBound, min_self, hRms] using hb

/-- The `thm:stat(c)` lower bound on W̃_sat(L), with the c_D of `cor:moments`. -/
theorem stationary_lower_bound_provider (c : ℝ) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hDensity : ∀ D : ℕ+, ∃ C : ℝ≥0, IsDensityConstant.{u} c hc D C) (D : ℕ+)
    (cD : ℝ) (hcD : 0 < cD) (hMoment : IsMomentConstant.{u} c hc D cD hcD)
    (L : TorusSize) (hL : 32 ≤ L.val) (f : ℝ → ℝ) (hf : LogConcaveDensity f)
    (μ : ProbabilityMeasure (CenteredProfile D L)) (hμ : IsStationary f hf μ) :
    ∃ hfin : Integrable (profileWidthSq (D := D) (L := L)) μ.val,
      widthLowerBound c hc D cD hcD f hf L.val (by omega) ≤
        saturationWidth μ hμ hfin :=
  stationary_lower_bound_provider_of_deps stationary_width_provider c hc hDensity D cD hcD
    hMoment L hL f hf μ hμ

end VarianceBound.GrowthRoughness
