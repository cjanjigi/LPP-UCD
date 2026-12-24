module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.IsIndependentInitial
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LawAt
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LayerLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
public import VarianceBound.GrowthRoughness.Proofs.Setting.HeightMeasurable
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenteredUpdateMeasurable
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenteredUpdateEq
public import VarianceBound.GrowthRoughness.Proofs.Stationary.TransitionKernelApply

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

private theorem height_factors_through_past {Ω : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω → ℝ) (h₀ : Ω → Sites D S → ℝ) (t : ℕ) :
    ∃ F : (Sites D S → ℝ) × ({i : ℕ × Sites D S // i.1 < t} → ℝ) → Sites D S → ℝ,
      Measurable F ∧
        ∀ ω, F (h₀ ω, fun i => η i.val ω) = height (D := D) (S := S) η h₀ t ω := by
  induction t with
  | zero => exact ⟨Prod.fst, measurable_fst, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨F, hF, hrec⟩ := ih
    let restrict (z : {i : ℕ × Sites D S // i.1 < t + 1} → ℝ)
        (i : {i : ℕ × Sites D S // i.1 < t}) := z ⟨i.val, Nat.lt_succ_of_lt i.property⟩
    let fresh (z : {i : ℕ × Sites D S // i.1 < t + 1} → ℝ) (x : Sites D S) :=
      z ⟨(t, x), Nat.lt_succ_self t⟩
    refine ⟨fun p => update (D := D) (S := S) (F (p.1, restrict p.2)) (fresh p.2), ?_, ?_⟩
    · -- Taking the first t layers and selecting layer t are measurable coordinate maps.
      have hmRestrict : Measurable restrict := Measurable.of_eval fun i => measurable_pi_apply _
      have hmFresh : Measurable fresh := Measurable.of_eval fun x =>
        measurable_pi_apply (⟨(t, x), Nat.lt_succ_self t⟩ : {i : ℕ × Sites D S // i.1 < t + 1})
      exact height_measurable_provider (D := D) (S := S) (η := fun i p => fresh p.2 i.2)
        (fun i => ((measurable_pi_apply i.2).comp hmFresh).comp measurable_snd)
        (hF.comp (measurable_fst.prodMk (hmRestrict.comp measurable_snd))) 1
    · -- The prefix recursion agrees with the original recursion after one more layer.
      intro ω
      change update (D := D) (S := S) (F (h₀ ω, fun i => η i.val ω)) (fun x => η (t, x) ω) = _
      rw [hrec]
      rfl

private theorem height_indep_fresh {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {L : TorusSize} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {hf : LogConcaveDensity f} {η : ℕ × Sites D (.torus L) → Ω → ℝ}
    (hη : IIDNoise (D := D) (S := .torus L) P f hf η)
    {h₀ : Ω → Sites D (.torus L) → ℝ}
    (hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀) (t : ℕ) :
    IndepFun (height (D := D) (S := .torus L) η h₀ t) (fun ω x => η (t, x) ω) P := by
  classical
  let past : Set (ℕ × Sites D (.torus L)) := {i | i.1 < t}
  let now : Set (ℕ × Sites D (.torus L)) := {i | i.1 = t}
  let Y (ω : Ω) (i : past) := η i.val ω
  let Z (ω : Ω) (x : Sites D (.torus L)) := η (t, x) ω
  have hmη i := (hη.2 i).measurable
  have hmY : Measurable Y := Measurable.of_eval fun i => hmη i.val
  have hmZ : Measurable Z := Measurable.of_eval fun x => hmη (t, x)
  -- The scored past and the fresh layer use disjoint noise indices.
  have hdisjoint : Disjoint past now := Set.disjoint_left.mpr fun i hi hj =>
    (Nat.ne_of_lt hi) hj
  have hprestrict : Measurable (fun z : ℕ × Sites D (.torus L) → ℝ => fun i : past => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hnowrestrict : Measurable (fun z : now → ℝ => fun x : Sites D (.torus L) => z ⟨(t, x), rfl⟩) :=
    Measurable.of_eval fun x => measurable_pi_apply (⟨(t, x), rfl⟩ : now)
  have hindYZ : IndepFun Y Z P := (hη.1.indepFun_set past now hdisjoint hmη).comp
    measurable_id hnowrestrict
  have hind0 : IndepFun h₀ (fun ω => (Y ω, Z ω)) P := hh₀.2.comp measurable_id
    (hprestrict.prodMk (Measurable.of_eval fun x => measurable_pi_apply (t, x)))
  -- Reassociate the three independent factors so the initial profile joins the past.
  have hindPair : IndepFun (fun ω => (h₀ ω, Y ω)) Z P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hh₀.1.prodMk hmY).aemeasurable hmZ.aemeasurable).2
    let assoc : ((Sites D (.torus L) → ℝ) × (past → ℝ)) × (Sites D (.torus L) → ℝ) ≃ᵐ
        (Sites D (.torus L) → ℝ) × (past → ℝ) × (Sites D (.torus L) → ℝ) :=
      MeasurableEquiv.prodAssoc
    have hmap := hind0.map_prod_eq_prod_map_map hh₀.1.aemeasurable (hmY.prodMk hmZ).aemeasurable
    rw [hindYZ.map_prod_eq_prod_map_map hmY.aemeasurable hmZ.aemeasurable] at hmap
    have h01 := (hh₀.2.comp measurable_id hprestrict).map_prod_eq_prod_map_map
      hh₀.1.aemeasurable hmY.aemeasurable
    let _ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
    rw [h01]
    apply assoc.measurableEmbedding.map_injective
    rw [Measure.map_map assoc.measurable ((hh₀.1.prodMk hmY).prodMk hmZ),
      Measure.prodAssoc_prod]
    exact hmap
  -- The height is a measurable function of the initial profile and past layers.
  obtain ⟨F, hF, hrec⟩ := height_factors_through_past (D := D) (S := .torus L) η h₀ t
  have hfactor : F ∘ (fun ω => (h₀ ω, Y ω)) = height (D := D) (S := .torus L) η h₀ t :=
    funext hrec
  rw [← hfactor]
  exact hindPair.comp hF measurable_id

/-- The law νPᵗ in `thm:stat(a)` is the law of h_t modulo constants from `rec`
on every realization with an independent initial profile. -/
theorem lawAt_eq_map_provider {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {L : TorusSize}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {hf : LogConcaveDensity f}
    {η : ℕ × Sites D (.torus L) → Ω → ℝ} (hη : IIDNoise (D := D) (S := .torus L) P f hf η)
    {h₀ : Ω → Sites D (.torus L) → ℝ}
    (hh₀ : IsIndependentInitial (D := D) (S := .torus L) P η h₀) (t : ℕ) :
    (lawAt f hf (P.toProbabilityMeasure.map (centerProfile (D := D) (L := L) ∘ h₀)) t).val =
      P.map (centerProfile (D := D) (L := L) ∘ height (D := D) (S := .torus L) η h₀ t) := by
  let _ : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  let H := height (D := D) (S := .torus L) η h₀
  let center := centerProfile (D := D) (L := L)
  let U (p : CenteredProfile D L × (Sites D (.torus L) → ℝ)) :=
    center (update (D := D) (S := .torus L) p.1.val p.2)
  let ν := P.toProbabilityMeasure.map (center ∘ h₀)
  change (lawAt f hf ν t).val = P.map (center ∘ H t)
  induction t with
  | zero => rfl
  | succ t ih =>
    let Z (ω : Ω) (x : Sites D (.torus L)) := η (t, x) ω
    have hmη i := (hη.2 i).measurable
    have hmZ : Measurable Z := Measurable.of_eval fun x => hmη (t, x)
    have hmC : Measurable (center ∘ H t) :=
      measurable_centerProfile.comp (height_measurable_provider (D := D) (S := .torus L) hmη hh₀.1 t)
    have hmU : Measurable U := measurable_centeredUpdate
    have hZ : P.map Z = (layerLaw D L f hf).val := by
      have hinj : Function.Injective (fun x : Sites D (.torus L) => (t, x)) := fun _ _ h =>
        congrArg Prod.snd h
      rw [(hη.1.precomp hinj).map_fun_eq_pi_map (fun x => (hmη (t, x)).aemeasurable)]
      exact congrArg Measure.pi (funext fun x => (hη.2 (t, x)).map_eq)
    have hpair := ((height_indep_fresh hη hh₀ t).comp measurable_centerProfile measurable_id)
      |>.map_prod_eq_prod_map_map hmC.aemeasurable hmZ.aemeasurable
    -- Updating the centered state gives the class of the updated original state.
    have hstep : center ∘ H (t + 1) = U ∘ (fun ω => ((center ∘ H t) ω, Z ω)) := by
      funext ω
      exact centeredUpdate_eq_provider ⟨H t ω 0, fun x => (sub_add_cancel (H t ω x) (H t ω 0)).symm⟩ (Z ω)
    change (lawAt f hf ν t).val.bind (transitionKernel D L f hf) = P.map (center ∘ H (t + 1))
    rw [hstep, ← Measure.map_map hmU (hmC.prodMk hmZ), hpair, hZ, ← ih]
    have hLayers : SFinite (layerLaw D L f hf : Measure (Sites D (.torus L) → ℝ)) :=
      inferInstance
    -- For a Borel event, integrating the fresh-layer probability gives the kernel bind.
    ext B hB
    rw [Measure.map_apply hmU hB]
    let μ : Measure (CenteredProfile D L) := lawAt f hf ν t
    let layer : Measure (Sites D (.torus L) → ℝ) := layerLaw D L f hf
    calc
      _ = ∫⁻ h, transitionKernel D L f hf h B ∂μ :=
        Measure.bind_apply hB (transitionKernel D L f hf).measurable.aemeasurable
      _ = ∫⁻ h, layer (Prod.mk h ⁻¹' (U ⁻¹' B)) ∂μ :=
        lintegral_congr fun h => transitionKernel_apply_provider hf h hB
      _ = _ := (Measure.prod_apply (μ := μ) (ν := layer) (hν := hLayers) (hmU hB)).symm

end VarianceBound.GrowthRoughness
