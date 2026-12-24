module

public import VarianceBound.Common.PlanDefs2
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Order.Separable
import Mathlib.Topology.UniformSpace.Uniformizable
import VarianceBound.Core.QuantileChartLaw
import VarianceBound.Core.StoppedTransportAux
import VarianceBound.Fluctuation.Model.Excursion
import VarianceBound.Fluctuation.Model.ExcursionAux

@[expose] public section

open MeasureTheory Measure Set Filter
open scoped BigOperators Classical ENNReal Topology

namespace VarianceBound.Fluctuation

noncomputable section

variable {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
  {f : ℝ → ℝ}

private theorem pi_withDensity {J : Type*} [Fintype J] {X : J → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, Nonempty (X j)] (m : ∀ j, Measure (X j)) [∀ j, SigmaFinite (m j)]
    (g : ∀ j, X j → ℝ≥0∞) (hg : ∀ j, Measurable (g j)) (hfin : ∀ j x, g j x ≠ ⊤) :
    Measure.pi (fun j => (m j).withDensity (g j)) =
      (Measure.pi m).withDensity (fun x : (j : J) → X j => ∏ j, g j (x j)) := by
  have hm : Measurable (fun x : (j : J) → X j => ∏ j, g j (x j)) :=
    Finset.measurable_prod _ fun j _ => (hg j).comp (measurable_pi_apply j)
  have hfold (ν : ∀ j, Measure (X j)) [∀ j, SigmaFinite (ν j)] (A : Finset J)
      (x : ∀ j, X j) :
      lmarginal ν A (fun y => ∏ j, g j (y j)) x =
        ∏ j, if j ∈ A then ∫⁻ y, g j y ∂ν j else g j (x j) := by
    induction A using Finset.induction_on generalizing x with
    | empty => simp only [lmarginal_empty, Finset.notMem_empty, ite_false]
    | @insert j A hA ih =>
      rw [lmarginal_insert _ hm hA]
      simp_rw [ih, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [hA, ite_false, Function.update_self, Finset.mem_insert, true_or, ite_true]
      have hrest (y : X j) :
          (∏ k ∈ Finset.univ.erase j,
            if k ∈ A then ∫⁻ z, g k z ∂ν k else g k (Function.update x j y k)) =
          ∏ k ∈ Finset.univ.erase j,
            if k = j ∨ k ∈ A then ∫⁻ z, g k z ∂ν k else g k (x k) := by
        apply Finset.prod_congr rfl
        intro k hk
        simp only [(Finset.mem_erase.mp hk).1, false_or, Function.update_of_ne (Finset.mem_erase.mp hk).1]
      simp_rw [hrest, lintegral_mul_const _ (hg j)]

  let (j : J) : SigmaFinite ((m j).withDensity (g j)) := SigmaFinite.withDensity_of_ne_top' (hfin j)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [lintegral_eq_lmarginal_univ (μ := fun j => (m j).restrict (s j))
    (fun j => Classical.choice (inferInstance : Nonempty (X j))), hfold]
  exact Finset.prod_congr rfl fun j _ => by rw [ite_eq_left (Finset.mem_univ j), withDensity_apply _ (hs j)]
private theorem continuous_gap (g : Exc π) : Continuous (gap g) := by
  rw [show gap g = fun w => gap g 0 + ∑ i ∈ I g,
    (w (π.val.scoredSite i) - w (g.val.val.scoredSite i)) from funext (excursion_gap_sum g)]
  exact continuous_const.add (continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).sub (continuous_apply _))
private theorem assemble_local (D : LocalBlock π) (w : W d n) :
    assemble (exterior D w) (localWeights D w) = w := by
  funext x
  by_cases h : ∃ i, π.val.scoredSite (D.toBlock.index i) = x
  · simp only [assemble, dite_eq_left h, localWeights, h.choose_spec]
  · simp only [assemble, dite_eq_right h, exterior]
private theorem measurable_local (hf : Normalized f) (D : LocalBlock π) :
    MeasurableSet {z : Ext D × V (Fin D.length) | z.2 ∈ Feasible f D z.1} := by
  have ha : Measurable (fun z : Ext D × V (Fin D.length) => assemble z.1 z.2) := by
    refine measurable_pi_iff.mpr fun x => ?_
    by_cases h : ∃ i, π.val.scoredSite (D.toBlock.index i) = x
    · have he (z : Ext D × V (Fin D.length)) : assemble z.1 z.2 x = z.2 h.choose :=
        dite_eq_left h
      simp only [he]
      exact (measurable_pi_apply h.choose).comp measurable_snd
    · let y : {x : Site d n // ∀ i : Fin D.length, π.val.scoredSite (D.toBlock.index i) ≠ x} :=
        ⟨x, fun i hi => h ⟨i, hi⟩⟩
      have he (z : Ext D × V (Fin D.length)) : assemble z.1 z.2 x = z.1 y :=
        dite_eq_right h
      simp only [he]
      exact (measurable_pi_apply y).comp measurable_fst
  have he :
      {z : Ext D × V (Fin D.length) | z.2 ∈ Feasible f D z.1} =
        (⋂ i : Fin D.length, {z | 0 < f (z.2 i)}) ∩
          ⋂ g : ↥D.localExcursions, {z | 0 < gap g.val (assemble z.1 z.2)} := by
    ext z
    simp [Feasible]
  rw [he]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const
    (hf.1.1.1.comp ((measurable_pi_apply i).comp measurable_snd))).inter
    (MeasurableSet.iInter fun g => measurableSet_lt measurable_const
      ((continuous_gap g.val).measurable.comp ha))
private theorem measurable_localDomain {Jx : Type*} (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) :
    MeasurableSet {w : W d n | ∀ j,
      localWeights (M.block j) w ∈ Feasible f (M.block j) (exterior (M.block j) w)} := by
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j : Jx => ?_
  change MeasurableSet ((fun w : W d n => (exterior (M.block j) w, localWeights (M.block j) w)) ⁻¹'
    {z | z.2 ∈ Feasible f (M.block j) z.1})
  exact (measurable_local hf (M.block j)).preimage
    ((measurable_pi_iff.mpr fun x => measurable_pi_apply x.val).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply (M.site ⟨j, i⟩)))

private instance uniformCube_sigmaFinite (D : LocalBlock π) : SigmaFinite (uniformCube D) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ : Fin (D.length - 1) => (volume : Measure ℝ).comap
    (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)))

private theorem measurable_k_eval {X : Type*} [MeasurableSpace X]
    (hf : Normalized f) [Fact (LogConcaveDensity f)] (D : LocalBlock π)
    {e : X → Ext D} {s : X → ℝ} (he : Measurable e) (hs : Measurable s) :
    Measurable (fun x => k f D (e x) (s x)) := by
  let m : X → Ext D × ℝ := fun x => (e x, s x)
  have hm : Measurable m := he.prodMk hs
  have h := (local_kernel D hf).1.comp hm
  exact h

private theorem local_chart_measure (hf : Normalized f) (D : LocalBlock π)
    (e : Ext D) [Fact (LogConcaveDensity f)] (Q : QuantileChart f D) :
      (localMeasure f D e).map (fun w => ((Q.fiber e w).1.val, (Q.fiber e w).2)) =
        ((volume : Measure ℝ).prod (uniformCube D)).withDensity
          (fun z => ENNReal.ofReal (k f D e z.1)) := by
  let g := fun s : ℝ => ENNReal.ofReal (k f D e s)
  have hk : Measurable (k f D e) :=
    measurable_k_eval hf D (e := fun _ : ℝ => e) (s := id) measurable_const measurable_id
  have hg : Measurable g := hk.ennreal_ofReal
  let S := {s : ℝ | 0 < k f D e s}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hk
  have hR : ((volume : Measure ℝ).withDensity g).restrict S = volume.withDensity g := by
    rw [restrict_withDensity hs, ← withDensity_indicator hs]
    congr 1
    funext s
    by_cases h : s ∈ S
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, show g s = 0 from ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)]
  have hsum : (sumMeasure f D e).map (Subtype.val : S → ℝ) =
      (volume : Measure ℝ).withDensity g := by
    ext A hA
    have hpre : MeasurableSet ((Subtype.val : S → ℝ) ⁻¹' A) := measurable_subtypeVal hA
    rw [map_apply measurable_subtypeVal hA, sumMeasure, withDensity_apply _ hpre, sumVolume]
    change (∫⁻ s in (Subtype.val : S → ℝ) ⁻¹' A, g s.val ∂volume.comap Subtype.val) = _
    rw [setLIntegral_subtype hs, image_preimage_eq_inter_range, Subtype.range_val,
      ← withDensity_apply _ (hA.inter hs), ← Measure.restrict_apply hA, hR]
  have hi : Measurable (Prod.map (Subtype.val : Sums f D e → ℝ) (id : Quantiles D → Quantiles D)) :=
    measurable_subtypeVal.prodMap measurable_id
  change (localMeasure f D e).map (Prod.map Subtype.val id ∘ Q.fiber e) = _
  rw [← Measure.map_map hi (Q.fiber e).measurable, Q.fiber_law,
    ← Measure.map_prod_map _ _ measurable_subtypeVal measurable_id]
  change ((sumMeasure f D e).map (Subtype.val : S → ℝ)).prod _ = _
  rw [hsum, Measure.map_id, prod_withDensity_left hg]

namespace MoveFamily

variable {Jx : Type*} (hf : Normalized f) [Fintype Jx] (M : MoveFamily π Jx)

private abbrev base [Fintype M.Inactive] : Measure M.Coordinates :=
  (Measure.pi fun _ : M.Inactive => μf f).prod
    (Measure.pi fun j => (volume : Measure ℝ).prod (uniformCube (M.block j)))
variable [Fact (LogConcaveDensity f)]

private def density (z : M.Coordinates) : ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal (k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1)

private theorem measurable_density (hf : Normalized f) : Measurable (M.density (f := f)) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  exact (measurable_k_eval hf (M.block j)
    ((M.commonExterior_measurable j).comp measurable_fst)
    ((measurable_pi_apply j).comp measurable_snd).fst).ennreal_ofReal

private theorem measurable_positive (hf : Normalized f) :
    MeasurableSet {z : M.Coordinates | ∀ j,
      0 < k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1} := by
  have hm (j : Jx) : Measurable (fun z : M.Coordinates =>
      k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1) :=
    measurable_k_eval hf (M.block j) ((M.commonExterior_measurable j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd).fst
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j : Jx => measurableSet_lt measurable_const (hm j)

private theorem chart_image (hf : Normalized f) (Q : ∀ j, QuantileChart f (M.block j))
    [Fintype M.Inactive] (A : Set (M.PositiveCoordinates f)) (hA : MeasurableSet A) :
    μ f (Subtype.val '' ((M.productChart Q).symm '' A)) =
      ((M.base (f := f)).withDensity (M.density (f := f))) (Subtype.val '' A) := by
  let B := M.splitWeights '' (Subtype.val '' ((M.productChart Q).symm '' A))
  let C := Subtype.val '' A
  have hB : MeasurableSet B := M.splitWeights.measurableSet_image.2
    ((MeasurableEmbedding.subtypeVal (measurable_localDomain hf M)).measurableSet_image.2
      ((M.productChart Q).symm.measurableSet_image.2 hA))
  have hC : MeasurableSet C :=
    (MeasurableEmbedding.subtypeVal (M.measurable_positive hf)).measurableSet_image.2 hA
  -- Disintegrate over the common exterior using the original product law.
  have hμ : μ f (Subtype.val '' ((M.productChart Q).symm '' A)) =
      ((Measure.pi fun _ : M.Inactive => μf f).prod
        (Measure.pi fun j => Measure.pi fun _ : Fin (M.block j).length => μf f)) B := by
    calc
      _ = ((μ f).map M.splitWeights) B := by
        rw [Measure.map_apply M.splitWeights.measurable hB]
        exact congrArg (μ f) (M.splitWeights.preimage_image _).symm
      _ = _ := congrArg (fun m => m B) (M.splitWeights_preserving (f := f)).map_eq
  rw [hμ]
  rw [Measure.prod_apply hB, withDensity_apply _ hC, ← lintegral_indicator hC,
    lintegral_prod _ ((M.measurable_density hf).indicator hC).aemeasurable]
  refine lintegral_congr fun e => ?_
  let De := fun j => M.commonExterior e j
  let L := fun j => Feasible f (M.block j) (De j)
  let V₀ := fun (v : ∀ j, L j) j => (v j).val
  let Z₀ := fun (v : ∀ j, L j) j =>
    (((Q j).fiber (De j) (v j)).1.val, ((Q j).fiber (De j) (v j)).2)
  let Bₑ := Prod.mk e ⁻¹' B
  let Cₑ := Prod.mk e ⁻¹' C
  have hL (j : Jx) : MeasurableSet (L j) :=
    (measurable_local hf (M.block j)).preimage (measurable_const.prodMk measurable_id)
  have hV : Measurable V₀ :=
    measurable_pi_iff.mpr fun j => measurable_subtypeVal.comp (measurable_pi_apply j)
  have hZ : Measurable Z₀ := measurable_pi_iff.mpr fun j =>
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd).comp
      ((Q j).fiber (De j)).measurable |>.comp (measurable_pi_apply j)
  have hBₑ : MeasurableSet Bₑ := (measurable_const.prodMk measurable_id) hB
  have hCₑ : MeasurableSet Cₑ := (measurable_const.prodMk measurable_id) hC
  have hmapV : (Measure.pi fun j => localMeasure f (M.block j) (De j)).map V₀ =
      (Measure.pi fun j => Measure.pi fun _ : Fin (M.block j).length => μf f).restrict
        (univ.pi L) := by
    have hm (j : Jx) := map_comap_subtypeVal (hL j)
      (Measure.pi fun _ : Fin (M.block j).length => μf f)
    let (j : Jx) : SigmaFinite ((localMeasure f (M.block j) (De j)).map Subtype.val) :=
      (hm j).symm ▸ inferInstance
    rw [Measure.pi_map_pi (fun _ => measurable_subtypeVal.aemeasurable), Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext hm)
  have hsub : Bₑ ⊆ univ.pi L := by
    rintro v ⟨w, ⟨u, ⟨z, _, rfl⟩, rfl⟩, hwu⟩ j _
    have he : (M.splitWeights ((M.productChart Q).symm z).val).1 = e := congrArg Prod.fst hwu
    have hv : (M.splitWeights ((M.productChart Q).symm z).val).2 j = v j :=
      congrArg (fun x => x.2 j) hwu
    change v j ∈ Feasible f (M.block j) (De j)
    rw [← hv, show De j = M.commonExterior (M.splitWeights ((M.productChart Q).symm z).val).1 j
      from congrArg (fun e => M.commonExterior e j) he.symm, M.common_feasible]
    exact ((M.productChart Q).symm z).property j
  -- Read the product of the forward fiber coordinates on each fixed exterior.
  have hpre : V₀ ⁻¹' Bₑ = Z₀ ⁻¹' Cₑ := by
    ext v
    let w := M.splitWeights.symm (e, V₀ v)
    have hw : M.splitWeights w = (e, V₀ v) := M.splitWeights.apply_symm_apply _
    have hW (j : Jx) : localWeights (M.block j) w ∈
        Feasible f (M.block j) (exterior (M.block j) w) := by
      rw [← M.common_feasible w j]
      change (M.splitWeights w).2 j ∈ Feasible f (M.block j)
        (M.commonExterior (M.splitWeights w).1 j)
      rw [hw]
      exact (v j).property
    let W₀ : M.LocalDomain f := ⟨w, hW⟩
    have hloc (j : Jx) : M.localInput W₀ j = ⟨(De j, (v j).val), (v j).property⟩ :=
      Subtype.ext (congrArg (fun x => (M.commonExterior x.1 j, x.2 j)) hw)
    let Z := M.productChart Q W₀
    have hZval : Z.val = (e, Z₀ v) := by
      refine Prod.ext ?_ (funext fun j => ?_)
      · change (M.splitWeights w).1 = e
        exact congrArg Prod.fst hw
      · change ((Q j).equiv (M.localInput W₀ j)).val.2 = _
        rw [hloc]
        exact ((Q j).fiber_eq (De j) (v j)).symm
    change (e, V₀ v) ∈ B ↔ (e, Z₀ v) ∈ C
    rw [← hw, ← hZval]
    change M.splitWeights W₀.val ∈ B ↔ Z.val ∈ C
    simp only [B, M.splitWeights.injective.mem_set_image, Subtype.val_injective.mem_set_image,
      MeasurableEquiv.image_symm, mem_preimage, Z, C]
  change (Measure.pi fun j => Measure.pi fun _ : Fin (M.block j).length => μf f) Bₑ = _
  rw [← inter_eq_left.mpr hsub, ← Measure.restrict_apply hBₑ,
    ← hmapV, Measure.map_apply hV hBₑ, hpre, ← Measure.map_apply hZ hCₑ]
  let F := fun j (v : L j) => (((Q j).fiber (De j) v).1.val, ((Q j).fiber (De j) v).2)
  have hF (j : Jx) : Measurable (F j) :=
    ((measurable_subtypeVal.comp measurable_fst).prodMk measurable_snd).comp ((Q j).fiber (De j)).measurable
  have hD (j : Jx) := local_chart_measure hf (M.block j) (De j) (Q j)
  let (j : Jx) : SigmaFinite ((localMeasure f (M.block j) (De j)).map (F j)) :=
    (hD j).symm ▸ inferInstance
  have hmap := Measure.pi_map_pi (μ := fun j => localMeasure f (M.block j) (De j))
    (f := F) (fun j => (hF j).aemeasurable)
  change ((Measure.pi fun j => localMeasure f (M.block j) (De j)).map
    (fun v j => F j (v j))) Cₑ = _
  rw [hmap, show (fun j => (localMeasure f (M.block j) (De j)).map (F j)) = _ from funext hD]
  let (j : Jx) : Nonempty (ℝ × Quantiles (M.block j)) := ⟨0, fun _ => ⟨1 / 2, by norm_num⟩⟩
  rw [pi_withDensity _ _ (fun j => (measurable_k_eval hf (M.block j)
      (e := fun _ => De j) measurable_const measurable_fst).ennreal_ofReal)
    (fun _ _ => ENNReal.ofReal_ne_top), withDensity_apply _ hCₑ, ← lintegral_indicator hCₑ]
  rfl

omit [Fintype Jx] in
private theorem window_iff (w : W d n) :
    M.Window hf w ↔
      (∀ j, localWeights (M.block j) w ∈ Feasible f (M.block j) (exterior (M.block j) w)) ∧
      ∀ j, 0 < k f (M.block j) (exterior (M.block j) w) (blockSum (M.block j) w + M.shift j) := by
  refine ⟨fun h => ⟨h.1, fun j => by simpa only [one_mul] using h.2 1 (by simp) j⟩, ?_⟩
  rintro ⟨h₀, h₁⟩
  refine ⟨h₀, fun u hu j => ?_⟩
  let D := M.block j
  let e := exterior D w
  have hk := (local_kernel D hf).2 e
  have hconv := ((lc_log fun s => (hk.2.1 s).1).mp hk.1).1
  have hstart : blockSum D w ∈ {s | 0 < k f D e s} := local_sum_pos hf D e ⟨_, h₀ j⟩
  have hend : blockSum D w + M.shift j ∈ {s | 0 < k f D e s} := h₁ j
  have h := hconv hstart hend (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  change 0 < k f D e ((1 - u) * blockSum D w + u * (blockSum D w + M.shift j)) at h
  convert h using 2; ring

private theorem measurable_window : MeasurableSet {w | M.Window hf w} := by
  simp_rw [M.window_iff hf, ofPred_and]
  apply (measurable_localDomain hf M).inter
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j : Jx => ?_
  have he : Measurable (exterior (M.block j)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.val
  have hs : Measurable (blockSum (M.block j)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply (M.site ⟨j, i⟩)
  exact measurableSet_lt measurable_const
    (measurable_k_eval hf (M.block j) he (hs.add_const (M.shift j)))

private def translation (u : ℝ) : M.Coordinates ≃ᵐ M.Coordinates :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piCongrRight fun j =>
    (MeasurableEquiv.addRight (u * M.shift j)).prodCongr (MeasurableEquiv.refl _))

private theorem translation_preserving [Fintype M.Inactive] (u : ℝ) :
    MeasurePreserving (M.translation u) (M.base (f := f)) (M.base (f := f)) :=
  (MeasurePreserving.id _).prod (measurePreserving_pi _ _ fun j =>
    (measurePreserving_add_right volume (u * M.shift j)).prod (MeasurePreserving.id _))
end MoveFamily
private theorem embedding_subtype {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {s : Y → Prop} (p : X → Subtype s) (hp : MeasurableEmbedding (Subtype.val ∘ p)) :
    MeasurableEmbedding p where
  injective _ _ h := hp.injective (congrArg Subtype.val h)
  measurable := hp.measurable.subtype_mk
  measurableSet_image' A hA := by
    rw [← Subtype.val_injective.preimage_image (p '' A), ← image_comp]
    exact measurable_subtypeVal (hp.measurableSet_image.2 hA)

/-- A simultaneous move has the product image law of `eq:jac`, with the common exterior
held fixed. `quantile_chart` supplies the local charts of `lem:lift`. -/
theorem product_transport_of_deps
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn} {f : ℝ → ℝ} {Jx : Type*}
    (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) (_hH : MeasurableSet H) :
    Nonempty (ProductTransport hf M H) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let : Fintype M.Inactive := Fintype.ofFinite _
  let Q := fun j => Classical.choice (h_quantile_chart hf (M.block j)).1
  let C := M.productChart Q
  let S := M.source hf H
  have hS : MeasurableSet {w | w ∈ H ∧ M.Window hf w} := _hH.inter (M.measurable_window hf)
  let p (w : S) : M.LocalDomain f := ⟨w.val, w.property.2.1⟩
  have hp : MeasurableEmbedding p :=
    @embedding_subtype S (W d n) _ _ _ p (MeasurableEmbedding.subtypeVal hS)
  let a := C ∘ p
  let i := Subtype.val ∘ a
  have hi : MeasurableEmbedding i := (MeasurableEmbedding.subtypeVal (M.measurable_positive hf)).comp
    (C.measurableEmbedding.comp hp)
  -- Translate the sum coordinates in one joint chart and then reconstruct the field.
  let L := M.translation 1
  have hout (w : S) := M.productChart_at Q h_quantile_chart hf ⟨w.val, w.property.2⟩ 1 (by simp)
  choose hz hmove using hout
  let o (w : S) : M.PositiveCoordinates f := C ⟨M.output hf w, hz w⟩
  have ho (w : S) : (o w).val = L (i w) := hmove w
  have hoemb : MeasurableEmbedding o := embedding_subtype
    (s := fun z : M.Coordinates => ∀ j, 0 < k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1) o
    ((funext ho : Subtype.val ∘ o = L ∘ i) ▸ L.measurableEmbedding.comp hi)
  have hemb : MeasurableEmbedding (M.output hf (H := H)) := by
    have he : Subtype.val ∘ C.symm ∘ o = M.output hf (H := H) :=
      funext fun w => congrArg Subtype.val (C.symm_apply_apply ⟨M.output hf w, hz w⟩)
    rw [← he]
    exact (MeasurableEmbedding.subtypeVal (measurable_localDomain hf M)).comp
      (C.symm.measurableEmbedding.comp hoemb)
  let ρ (z : M.Coordinates) :=
    ∏ j, ENNReal.ofReal (k f (M.block j) (M.commonExterior z.1 j) ((z.2 j).1 + M.shift j) /
      k f (M.block j) (M.commonExterior z.1 j) (z.2 j).1)
  have hρ : Measurable ρ := by
    refine Finset.measurable_prod _ fun j _ => ?_
    have hk := (local_kernel (M.block j) hf).1
    have he : Measurable (fun z : M.Coordinates => M.commonExterior z.1 j) :=
      (M.commonExterior_measurable j).comp measurable_fst
    have hs : Measurable (fun z : M.Coordinates => (z.2 j).1) :=
      ((measurable_pi_apply j).comp measurable_snd).fst
    exact ((hk.comp (he.prodMk (hs.add_const _))).div (hk.comp (he.prodMk hs))).ennreal_ofReal
  have hratio (w : S) : M.ratio hf ⟨w.val, w.property.2⟩ = ρ (i w) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := (M.productChart_block Q (p w) j).1
    change ((i w).2 j).1 = _ at hj
    simp only [show blockSum (M.block j) (p w).val = blockSum (M.block j) w.val from rfl, hj, show (i w).1 = (M.splitWeights w.val).1 from rfl,
      M.common_sum_density hf]
  refine ⟨hemb.equivRange, fun w => congrArg Subtype.val (hemb.equivRange_apply w), hS,
    hemb.measurableSet_range, (funext hratio).symm ▸ hρ.comp hi.measurable, ?_⟩
  intro A hA
  -- Transport the restricted input law to chart coordinates before translating it.
  have hchart {B : Set S} (hB : MeasurableSet B) :
      μ f (Subtype.val '' B) = ((M.base (f := f)).withDensity (M.density (f := f))) (i '' B) := by
    have hh := M.chart_image hf Q (a '' B)
      ((C.measurableEmbedding.comp hp).measurableSet_image.2 hB)
    have he : Subtype.val ∘ C.symm ∘ a = (Subtype.val : S → W d n) :=
      funext fun w => congrArg Subtype.val (C.symm_apply_apply (p w))
    rw [← image_comp, ← image_comp, Function.comp_assoc, he, ← image_comp] at hh
    exact hh
  have hmap : ((M.sourceMeasure hf H).restrict A).map i =
      ((M.base (f := f)).withDensity (M.density (f := f))).restrict (i '' A) := by
    ext B hB
    rw [Measure.map_apply hi.measurable hB, Measure.restrict_apply (hi.measurable hB),
      Measure.restrict_apply hB, ← Set.image_preimage_inter]
    exact ((MeasurableEmbedding.subtypeVal hS).comap_apply (μ f) (i ⁻¹' B ∩ A)).trans
      (hchart ((hi.measurable hB).inter hA))
  have hcoord : Subtype.val '' (o '' A) = L '' (i '' A) := by
    rw [← image_comp, (funext ho : Subtype.val ∘ o = L ∘ i), image_comp]
  have houtlaw := M.chart_image hf Q (o '' A) (hoemb.measurableSet_image.2 hA)
  -- Each positive input density cancels against the denominator of its ratio.
  have hprod (w : S) : M.density (f := f) (L (i w)) = M.density (f := f) (i w) * ρ (i w) := by
    rw [MoveFamily.density, MoveFamily.density, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    let e := M.commonExterior (i w).1 j
    let k₀ := k f (M.block j) e ((i w).2 j).1
    let k₁ := k f (M.block j) e (((i w).2 j).1 + M.shift j)
    have hj : 0 < k₀ := (a w).property j
    have he : (L (i w)).1 = (i w).1 := rfl
    have hs : ((L (i w)).2 j).1 = ((i w).2 j).1 + M.shift j :=
      congrArg (((i w).2 j).1 + ·) (one_mul (M.shift j))
    rw [he, hs]
    change ENNReal.ofReal k₁ = ENNReal.ofReal k₀ * ENNReal.ofReal (k₁ / k₀)
    rw [← ENNReal.ofReal_mul hj.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hj.ne']
  -- Translation preserves reference measure. Replacing its translated density
  -- by the pointwise ratio gives the formula on the original input subtype.
  let T : S ≃ᵐ M.target hf H := hemb.equivRange
  have himage : Subtype.val '' (T '' A) = Subtype.val '' (C.symm '' (o '' A)) := by
    rw [← image_comp, ← image_comp, ← image_comp]
    apply congrArg (fun g : S → W d n => g '' A)
    funext w
    exact (congrArg Subtype.val (hemb.equivRange_apply w)).trans
      (congrArg Subtype.val (C.symm_apply_apply ⟨M.output hf w, hz w⟩)).symm
  change μ f (Subtype.val '' (T '' A)) = _
  rw [himage, houtlaw, hcoord,
    withDensity_apply _ (L.measurableSet_image.2 (hi.measurableSet_image.2 hA))]
  rw [← (M.translation_preserving (f := f) 1).setLIntegral_comp_emb
    L.measurableEmbedding (M.density (f := f)) (i '' A)]
  rw [show (fun w : S => M.ratio hf ⟨w.val, w.property.2⟩) = (fun w => ρ (i w)) from funext hratio]
  have hpush := hi.lintegral_map (μ := (M.sourceMeasure hf H).restrict A) ρ
  have hiA := hi.measurableSet_image.2 hA
  rw [hmap, restrict_withDensity hiA,
    lintegral_withDensity_eq_lintegral_mul _ (M.measurable_density hf) hρ] at hpush
  exact (setLIntegral_congr_fun hiA fun _ ⟨w, _, h⟩ => h ▸ hprod w).trans hpush

variable {Jx : Type*} in
/-- The simultaneous move on a measurable input set admits the product image law of `eq:jac`. -/
theorem product_transport (hf : Normalized f) [Fintype Jx]
    (M : MoveFamily π Jx) (H : Set (W d n)) (_hH : MeasurableSet H) :
    Nonempty (ProductTransport hf M H) :=
  product_transport_of_deps quantile_chart hf M H _hH

/-- The successful endpoint agrees with every stopped transport in `eq:jac`. -/
theorem successOutput_eq {hf : Normalized f} {c : Cell f b hn} {G : PairGeometry n}
    (τ : Transport hf c G) (t : ℝ) (w : U_success hf c G t) :
    successOutput hf c G t w = (τ.T t w).val :=
  Subtype.ext (τ.apply_T t w).symm

section Stopped

variable (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
      {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
    letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
    Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
variable (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n)
local notation "M₀" => pairMove c.val G 0
private theorem strict_local (t : ℝ) (w : Ωπ c) (j : Fin 2) :
    localWeights ((pairMove c.val G t).block j) w.val ∈
      Feasible f ((pairMove c.val G t).block j) (exterior ((pairMove c.val G t).block j) w.val) := by
  refine ⟨fun i => w.property.1 _, fun g _ => ?_⟩
  rw [assemble_local]
  exact (excursion_rule c.val w.val).mp w.property.2 g

variable [Fact (LogConcaveDensity f)]

private def pairChart : (M₀).LocalDomain f ≃ᵐ (M₀).PositiveCoordinates f :=
  (M₀).productChart fun j => Classical.choice (h_quantile_chart hf ((M₀).block j)).1

private abbrev pairCoord (w : Ωπ c) : (M₀).PositiveCoordinates f :=
  pairChart h_quantile_chart hf c G ⟨w.val, strict_local c G 0 w⟩

private abbrev pairTranslate (r : ℝ) : (M₀).Coordinates ≃ᵐ (M₀).Coordinates :=
  (pairMove c.val G r).translation 1

private theorem translate_at (t : ℝ) (w : Ωπ c) (hw : (pairMove c.val G t).Window hf w.val)
    (u : Icc (0 : ℝ) 1) :
    ∃ hz : ∀ j, localWeights ((M₀).block j) ((pairMove c.val G t).at hf ⟨w.val, hw⟩ u.val u.property) ∈
        Feasible f ((M₀).block j)
          (exterior ((M₀).block j) ((pairMove c.val G t).at hf ⟨w.val, hw⟩ u.val u.property)),
      (pairChart h_quantile_chart hf c G
        ⟨(pairMove c.val G t).at hf ⟨w.val, hw⟩ u.val u.property, hz⟩).val =
          pairTranslate c G (u.val * t) (pairCoord h_quantile_chart hf c G w).val := by
  obtain ⟨hz, he⟩ := (pairMove c.val G t).productChart_at
    (fun j => Classical.choice (h_quantile_chart hf ((M₀).block j)).1)
    h_quantile_chart hf ⟨w.val, hw⟩ u.val u.property
  refine ⟨hz, he.trans (Prod.ext rfl (funext fun j => Prod.ext ?_ rfl))⟩
  let s := ((pairCoord h_quantile_chart hf c G w).val.2 j).1
  change s + u.val * (if j = 0 then -t else t) = s + 1 * (if j = 0 then -(u.val*t) else u.val*t)
  split <;> ring

include h_quantile_chart in
private theorem measurable_success (t : ℝ) : MeasurableSet (U_success hf c G t) := by
  let M := pairMove c.val G t
  let S := {w : Ωπ c | M.Window hf w.val}
  let V₀ := Icc (0 : ℝ) 1
  let A (w : S) (u : V₀) := M.at hf ⟨w.val.val, w.property⟩ u.val u.property
  -- At a fixed time the trajectory is a measurable translation in the pair chart.
  have hA (u : V₀) : Measurable (fun w => A w u) := by
    let C := pairChart h_quantile_chart hf c G
    choose hloc hC using fun w : S => translate_at h_quantile_chart hf c G t w.val w.property u
    let z (w : S) : (M₀).PositiveCoordinates f := C ⟨A w u, hloc w⟩
    have hin : Measurable (fun w : S => (pairCoord h_quantile_chart hf c G w.val).val) :=
      (measurable_subtypeVal.comp C.measurable).comp
        (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
    have hz : Measurable z := by
      have h : Measurable (fun w => (z w).val) :=
        (funext hC).symm ▸ (pairTranslate c G (u.val*t)).measurable.comp hin
      exact h.subtype_mk
    have he : Subtype.val ∘ C.symm ∘ z = fun w => A w u :=
      funext fun w => congrArg Subtype.val (C.symm_apply_apply ⟨A w u, hloc w⟩)
    exact he ▸ measurable_subtypeVal.comp (C.symm.measurable.comp hz)
  have hcont (w : S) := move_continuous h_quantile_chart hf M ⟨w.val.val, w.property⟩
  have hS : MeasurableSet S := (M.measurable_window hf).preimage measurable_subtypeVal
  obtain ⟨mesh, hmesh, hdense⟩ := TopologicalSpace.exists_countable_dense V₀
  let : Countable mesh := hmesh.to_subtype
  -- Compactness gives a positive minimum, and continuity transfers the mesh bound back.
  have hmesh_iff (w : S) (g : Exc c.val) :
      (∀ u, 0 < gap g (A w u)) ↔
        ∃ k : ℕ, ∀ u : mesh, 1 / ((k : ℝ) + 1) ≤ gap g (A w u.val) := by
    have hc := (continuous_gap g).comp (hcont w)
    constructor
    · intro h
      have hne : (univ : Set V₀).Nonempty := ⟨⟨0, by simp [V₀]⟩, trivial⟩
      obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn hne hc.continuousOn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (h u)
      exact ⟨k, fun v => hk.le.trans (hu (mem_univ v.val))⟩
    · rintro ⟨k, hk⟩ u
      have hm : closure mesh ⊆ {u : V₀ | 1 / ((k : ℝ) + 1) ≤ gap g (A w u)} :=
        closure_minimal (fun v hv => hk ⟨v, hv⟩) (isClosed_le continuous_const hc)
      exact (by positivity : 0 < (1 : ℝ) / ((k : ℝ) + 1)).trans_le
        (hm (by rw [hdense.closure_eq]; trivial))
  let B := ⋂ g : Exc c.val, ⋃ k : ℕ, ⋂ u : mesh,
    {w : S | 1 / ((k : ℝ) + 1) ≤ gap g (A w u.val)}
  have hB : MeasurableSet B := MeasurableSet.iInter fun g => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iInter fun u =>
      measurableSet_le measurable_const ((continuous_gap g).measurable.comp (hA u.val))
  convert (MeasurableEmbedding.subtypeVal hS).measurableSet_image.2 hB using 1
  ext w
  constructor
  · rintro ⟨hw, hs⟩
    exact ⟨⟨w, hw⟩, mem_iInter.mpr fun g => by
      obtain ⟨k, hk⟩ := (hmesh_iff ⟨w, hw⟩ g).mp fun u =>
        (excursion_rule c.val _).mp (hs u.val u.property).2 g
      exact mem_iUnion.mpr ⟨k, mem_iInter.mpr hk⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.property, fun u hu => ⟨?_, (excursion_rule c.val _).mpr fun g => ?_⟩⟩
    · intro x
      by_cases hx : ∃ j, ∃ i : Fin (M.block j).length, M.site ⟨j, i⟩ = x
      · obtain ⟨j, i, hi⟩ := hx
        have hloc := (translate_at h_quantile_chart hf c G t v.val v.property ⟨u, hu⟩).choose j
        exact hi ▸ hloc.1 i
      · rw [move_at_inactive hf M _ u hu x hx]
        exact v.val.property.1 x
    · exact (hmesh_iff v g).mpr (by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hv g)
        exact ⟨k, mem_iInter.mp hk⟩) ⟨u, hu⟩

local notation "𝒞" => pairCoord h_quantile_chart hf c G
local notation "ℒ" => pairTranslate c G

private theorem pair_coord_injective : Function.Injective (fun w => (𝒞 w).val) := by
  intro w z h
  have he := (pairChart h_quantile_chart hf c G).injective (Subtype.ext h)
  exact Subtype.ext (congrArg (fun a : (M₀).LocalDomain f => a.val) he)

omit [Fact (LogConcaveDensity f)] in
private theorem translate_add (s t : ℝ) (z : (M₀).Coordinates) :
    ℒ t (ℒ s z) = ℒ (s + t) z := by
  refine Prod.ext rfl (funext fun j => Prod.ext ?_ rfl)
  change (z.2 j).1 + 1 * (if j = 0 then -s else s) + 1 * (if j = 0 then -t else t) =
    (z.2 j).1 + 1 * (if j = 0 then -(s + t) else s + t)
  split <;> ring

omit [Fact (LogConcaveDensity f)] in
private theorem translate_zero (z : (M₀).Coordinates) : ℒ 0 z = z := by
  refine Prod.ext rfl (funext fun j => Prod.ext ?_ rfl)
  change (z.2 j).1 + 1 * (if j = 0 then -(0 : ℝ) else 0) = _
  simp

private theorem endpoint_coord (t : ℝ) (w : U_success hf c G t) :
    (𝒞 (successOutput hf c G t w)).val = ℒ t (𝒞 w.val).val := by
  obtain ⟨_, h⟩ := translate_at h_quantile_chart hf c G t w.val w.property.choose
    ⟨1, by simp⟩
  change (𝒞 (successOutput hf c G t w)).val = ℒ (1 * t) (𝒞 w.val).val at h
  rwa [one_mul] at h

private theorem success_iff_segment (t : ℝ) (w : Ωπ c) :
    w ∈ U_success hf c G t ↔
      ∀ r ∈ uIcc 0 t, ℒ r (𝒞 w).val ∈ range (fun z => (𝒞 z).val) := by
  -- The chart reads the entire signed time segment.
  have hparam : (fun u : ℝ => u * t) '' Icc 0 1 = uIcc 0 t := by
    rw [← segment_eq_uIcc, segment_eq_image']
    simp only [sub_zero, zero_add, smul_eq_mul]
  rw [← hparam]
  constructor
  · rintro ⟨hw, hstrict⟩ _ ⟨u, hu, rfl⟩
    obtain ⟨_, h⟩ := translate_at h_quantile_chart hf c G t w hw ⟨u, hu⟩
    exact ⟨⟨_, hstrict u hu⟩, h⟩
  · intro h
    -- Strictness at the terminal point supplies positive endpoint sums.
    obtain ⟨v, hv⟩ := h t ⟨1, by simp, one_mul t⟩
    let M := pairMove c.val G t
    let Q := fun j => Classical.choice (h_quantile_chart hf ((M₀).block j)).1
    have hw : M.Window hf w.val := (M.window_iff hf w.val).2 ⟨strict_local c G t w, fun j => by
      have he := congrArg Prod.fst hv
      change (𝒞 v).val.1 = (M.splitWeights w.val).1 at he
      have hs : ((𝒞 v).val.2 j).1 = blockSum (M.block j) w.val + M.shift j := by
        have hs := congrArg (fun z : (M₀).Coordinates => (z.2 j).1) hv
        change ((𝒞 v).val.2 j).1 = ((𝒞 w).val.2 j).1 + 1 * M.shift j at hs
        have hsum := ((M₀).productChart_block Q ⟨w.val, strict_local c G 0 w⟩ j).1
        change ((𝒞 w).val.2 j).1 = blockSum (M.block j) w.val at hsum
        rw [hs, one_mul, hsum]
      have hk := (𝒞 v).property j
      change 0 < k f (M.block j) (M.commonExterior (𝒞 v).val.1 j) ((𝒞 v).val.2 j).1 at hk
      rw [he, hs, M.common_sum_density hf w.val j] at hk
      exact hk⟩
    -- Uniqueness of the inverse chart identifies the strict field at every time.
    refine ⟨hw, fun u hu => ?_⟩
    obtain ⟨z, hz⟩ := h (u * t) ⟨u, hu, rfl⟩
    obtain ⟨hloc, hmove⟩ := translate_at h_quantile_chart hf c G t w hw ⟨u, hu⟩
    have he := (pairChart h_quantile_chart hf c G).injective (Subtype.ext (hmove.trans hz.symm))
    have he' : M.at hf ⟨w.val, hw⟩ u hu = z.val :=
      congrArg (fun a : (M₀).LocalDomain f => a.val) he
    rw [he']
    exact z.property

include h_quantile_chart in
private theorem success_reverse (t : ℝ) (w : U_success hf c G t) :
    successOutput hf c G t w ∈ U_success hf c G (-t) := by
  -- Running the same segment backwards preserves all its strict inequalities.
  apply (success_iff_segment h_quantile_chart hf c G (-t) _).2
  intro r hr
  rw [endpoint_coord h_quantile_chart hf c G, translate_add]
  apply (success_iff_segment h_quantile_chart hf c G t w.val).1 w.property
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_ge (neg_nonpos.mpr ht)] at hr
    rw [uIcc_of_le ht]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [uIcc_of_le (neg_nonneg.mpr ht)] at hr
    rw [uIcc_of_ge ht]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

include h_quantile_chart in
private theorem measurable_endpoint (t : ℝ) : Measurable (successOutput hf c G t) := by
  -- Apply the measurable chart, translate the ambient coordinates, and invert the chart.
  let C := pairChart h_quantile_chart hf c G
  have hC : Measurable (fun w : Ωπ c => (𝒞 w).val) :=
    measurable_subtypeVal.comp (C.measurable.comp measurable_subtypeVal.subtype_mk)
  have hshift : Measurable (fun w : U_success hf c G t => ℒ t (𝒞 w.val).val) :=
    (ℒ t).measurable.comp (hC.comp measurable_subtypeVal)
  have hEnd : Measurable (fun w : U_success hf c G t => 𝒞 (successOutput hf c G t w)) :=
    ((funext (endpoint_coord h_quantile_chart hf c G t)).symm ▸ hshift).subtype_mk
  have hOut : Measurable (fun w => (successOutput hf c G t w).val) := by
    have he (w : U_success hf c G t) :
        (C.symm (𝒞 (successOutput hf c G t w))).val = (successOutput hf c G t w).val :=
      congrArg Subtype.val (C.symm_apply_apply ⟨_, strict_local c G 0 (successOutput hf c G t w)⟩)
    exact (funext he) ▸ measurable_subtypeVal.comp (C.symm.measurable.comp hEnd)
  exact hOut.subtype_mk

include h_quantile_chart in
private def stoppedMap (t : ℝ) :
    U_success hf c G t ≃ᵐ U_success hf c G (-t) := by
  let forward (w : U_success hf c G t) : U_success hf c G (-t) :=
    ⟨successOutput hf c G t w, success_reverse h_quantile_chart hf c G t w⟩
  let backward (z : U_success hf c G (-t)) : U_success hf c G t :=
    ⟨successOutput hf c G (-t) z, by
      simpa only [neg_neg] using success_reverse h_quantile_chart hf c G (-t) z⟩
  -- Both round trips have zero total translation, so the inverse chart recovers the input.
  have hleft : Function.LeftInverse backward forward := by
    intro w
    apply Subtype.ext
    apply pair_coord_injective h_quantile_chart hf c G
    dsimp only [forward, backward]
    rw [endpoint_coord h_quantile_chart hf c G, endpoint_coord h_quantile_chart hf c G,
      translate_add, add_neg_cancel, translate_zero]
  have hright : Function.RightInverse backward forward := by
    intro z
    apply Subtype.ext
    apply pair_coord_injective h_quantile_chart hf c G
    dsimp only [forward, backward]
    rw [endpoint_coord h_quantile_chart hf c G, endpoint_coord h_quantile_chart hf c G,
      translate_add, neg_add_cancel, translate_zero]
  exact {
    toFun := forward
    invFun := backward
    left_inv := hleft
    right_inv := hright
    measurable_toFun := (measurable_endpoint h_quantile_chart hf c G t).subtype_mk
    measurable_invFun := (measurable_endpoint h_quantile_chart hf c G (-t)).subtype_mk }

private theorem stopped_compose_U (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    U_success hf c G (s + t) =
      {w | ∃ hw : w ∈ U_success hf c G s,
        (stoppedMap h_quantile_chart hf c G s ⟨w, hw⟩).val ∈ U_success hf c G t} := by
  -- Split the interval at the intermediate endpoint, including a zero-length leg.
  ext w
  rw [success_iff_segment h_quantile_chart hf c G, uIcc_of_le (add_nonneg hs ht)]
  constructor
  · intro h
    have hw : w ∈ U_success hf c G s := by
      rw [success_iff_segment h_quantile_chart hf c G, uIcc_of_le hs]
      exact fun r hr => h r ⟨hr.1, hr.2.trans (le_add_of_nonneg_right ht)⟩
    refine ⟨hw, ?_⟩
    change successOutput hf c G s ⟨w, hw⟩ ∈ U_success hf c G t
    rw [success_iff_segment h_quantile_chart hf c G, uIcc_of_le ht]
    intro r hr
    rw [endpoint_coord h_quantile_chart hf c G, translate_add]
    exact h (s + r) ⟨add_nonneg hs hr.1, add_le_add_right hr.2 s⟩
  · rintro ⟨hw, hv⟩ r hr
    change successOutput hf c G s ⟨w, hw⟩ ∈ U_success hf c G t at hv
    by_cases h : r ≤ s
    · rw [success_iff_segment h_quantile_chart hf c G, uIcc_of_le hs] at hw
      exact hw r ⟨hr.1, h⟩
    · rw [success_iff_segment h_quantile_chart hf c G, uIcc_of_le ht] at hv
      have h' := hv (r - s) ⟨sub_nonneg.mpr (le_of_not_ge h), sub_le_iff_le_add'.mpr hr.2⟩
      rwa [endpoint_coord h_quantile_chart hf c G, translate_add, add_sub_cancel] at h'

include h_quantile_chart in
private theorem stopped_compose_T (s t : ℝ) (w : U_success hf c G (s + t))
    (hw : w.val ∈ U_success hf c G s)
    (hv : successOutput hf c G s ⟨w.val, hw⟩ ∈ U_success hf c G t) :
    successOutput hf c G (s + t) w =
      successOutput hf c G t ⟨successOutput hf c G s ⟨w.val, hw⟩, hv⟩ := by
  apply pair_coord_injective h_quantile_chart hf c G
  dsimp only
  rw [endpoint_coord h_quantile_chart hf c G, endpoint_coord h_quantile_chart hf c G,
    endpoint_coord h_quantile_chart hf c G, translate_add]

include h_quantile_chart in
private theorem output_ratio_record (t : ℝ) :
    ∃ r : PairRecord c.val G.D.toBlock G.E.toBlock G.disjoint → ℝ≥0∞,
      Measurable r ∧ ∀ w : U_success hf c G t, R hf c G t w =
        r (pairRecord c.val G.D.toBlock G.E.toBlock G.disjoint (successOutput hf c G t w).val) := by
  let M := pairMove c.val G t
  let Y := PairRecord c.val G.D.toBlock G.E.toBlock G.disjoint
  obtain ⟨e, he, hrecord⟩ := pairRecord_coordinates c.val G t
  -- The output sums determine the input sums by subtracting the signed shifts.
  let r (y : Y) := ∏ j, ENNReal.ofReal
    (k f (M.block j) (M.commonExterior (e y) j) (y (.inl j)) /
      k f (M.block j) (M.commonExterior (e y) j) (y (.inl j) - M.shift j))
  have hr : Measurable r := by
    refine Finset.measurable_prod _ fun j _ => ?_
    have hj := (M.commonExterior_measurable j).comp he
    have hs : Measurable (fun y : Y => y (.inl j)) := measurable_pi_apply _
    exact ((measurable_k_eval hf (M.block j) hj hs).div
      (measurable_k_eval hf (M.block j) hj (hs.sub_const _))).ennreal_ofReal
  refine ⟨r, hr, fun w => ?_⟩
  let z := successOutput hf c G t w
  let Q := fun j => Classical.choice (h_quantile_chart hf ((M₀).block j)).1
  have hchart := endpoint_coord h_quantile_chart hf c G t w
  have hext := congrArg Prod.fst hchart
  change (M.splitWeights z.val).1 = (M.splitWeights w.val.val).1 at hext
  -- On successful inputs the recovered denominators are positive by the time-zero window.
  unfold R MoveFamily.ratio
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsum (v : Ωπ c) : ((𝒞 v).val.2 j).1 = blockSum (M.block j) v.val :=
    ((M₀).productChart_block Q ⟨v.val, strict_local c G 0 v⟩ j).1
  have hs := congrArg (fun a : (M₀).Coordinates => (a.2 j).1) hchart
  change ((𝒞 z).val.2 j).1 = ((𝒞 w.val).val.2 j).1 + 1 * M.shift j at hs
  rw [hsum, hsum, one_mul] at hs
  dsimp only [r]
  rw [(hrecord z.val).1, (hrecord z.val).2 j, hext, M.common_sum_density hf,
    hs, add_sub_cancel_right]

private theorem stopped_image_law (t : ℝ) (A : Set (U_success hf c G t))
    (hA : MeasurableSet A) :
    Pπ c (Subtype.val '' (stoppedMap h_quantile_chart hf c G t '' A)) =
      ∫⁻ w in A, R hf c G t w ∂successMeasure c _ (measurable_success h_quantile_chart hf c G t) := by
  let M := pairMove c.val G t
  let U := U_success hf c G t
  let hU := measurable_success h_quantile_chart hf c G t
  let embΩ := MeasurableEmbedding.subtypeVal
    (cell_law (hb := ⟨c.val.val.endpoint, c.val.property.1⟩) hf.1 c).1
  let embU := MeasurableEmbedding.subtypeVal hU
  let p (w : U) : W d n := w.val.val
  have hp : MeasurableEmbedding p := embΩ.comp embU
  let H := range p
  let S := M.source hf H
  let P := Classical.choice (product_transport_of_deps h_quantile_chart hf M H hp.measurableSet_range)
  let i (w : U) : S := ⟨p w, mem_range_self w, w.property.choose⟩
  have hi : MeasurableEmbedding i := embedding_subtype i hp
  have hsurj : Function.Surjective i := by
    intro v
    obtain ⟨w, hw⟩ := v.property.1
    exact ⟨w, Subtype.ext hw⟩
  let a := (μ f (Strict f b c.val))⁻¹
  have hnorm (B : Set (Ωπ c)) : Pπ c B = a • μ f (Subtype.val '' B) := by
    rw [Pπ, smul_apply, embΩ.comap_apply]
  -- The successful input subtype carries the product measure times the same cell factor.
  have hμ : successMeasure c U hU = a • (M.sourceMeasure hf H).comap i := by
    ext B hB
    have hBU : Subtype.val '' B ⊆ U := by
      rintro _ ⟨w, _, rfl⟩
      exact w.property
    have hS : MeasurableEmbedding (Subtype.val : S → W d n) :=
      MeasurableEmbedding.subtypeVal P.measurable_source
    rw [successMeasure, embU.comap_apply, Measure.restrict_apply' hU, inter_eq_left.mpr hBU,
      hnorm, smul_apply, hi.comap_apply, MoveFamily.sourceMeasure,
      hS.comap_apply, ← image_comp, ← image_comp]
    rfl
  have hpres : MeasurePreserving i (successMeasure c U hU) (a • M.sourceMeasure hf H) := by
    refine ⟨hi.measurable, ?_⟩
    rw [hμ, Measure.map_smul _ hi.measurable.aemeasurable, hi.map_comap,
      range_eq_univ.mpr hsurj, Measure.restrict_univ]
  -- Both endpoint maps are the same move on these inputs, so the product law applies.
  have himage : Subtype.val '' (Subtype.val '' (stoppedMap h_quantile_chart hf c G t '' A)) =
      Subtype.val '' (P.equiv '' (i '' A)) := by
    simp only [← image_comp]
    exact congrArg (fun F : U → W d n => F '' A) (funext fun w => (P.map_eq (i w)).symm)
  rw [hnorm, himage, P.image_law _ (hi.measurableSet_image.2 hA),
    ← setLIntegral_smul_measure]
  exact (hpres.setLIntegral_comp_emb hi _ A).symm
end Stopped

/-- The strict success domain in `eq:jac` is measurable. `quantile_chart`
and the time bounds of `lem:lift` give the continuous trajectories. -/
theorem measurable_U_success
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (t : ℝ) :
    MeasurableSet (U_success hf c G t) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  exact measurable_success h_quantile_chart hf c G t

/-- The prescribed endpoints of `eq:jac` determine a stopped transport uniquely. -/
theorem stopped_transport_subsingleton (hf : Normalized f)
    (c : Cell f b hn) (G : PairGeometry n) : Subsingleton (Transport hf c G) := by
  refine ⟨fun τ σ => ?_⟩
  have hT : τ.T = σ.T := by
    funext t
    apply MeasurableEquiv.ext
    funext w
    apply Subtype.ext (Subtype.ext ?_)
    exact (τ.apply_T t w).trans (σ.apply_T t w).symm
  cases τ
  cases σ
  cases hT
  rfl

/-- The product density ratio in `eq:jac` is measurable on the success domain. -/
theorem R_measurable (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) (t : ℝ) :
    Measurable (R hf c G t) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  let M := pairMove c.val G t
  have hw : Measurable (fun w : U_success hf c G t => w.val.val) :=
    measurable_subtypeVal.comp measurable_subtypeVal
  unfold R MoveFamily.ratio
  refine Finset.measurable_prod _ fun j _ => ?_
  have he : Measurable (exterior (M.block j)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply x.val
  have hsum : Measurable (blockSum (M.block j)) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply (M.site ⟨j, i⟩)
  have hs := hsum.comp hw
  exact ((measurable_k_eval hf (M.block j) (he.comp hw) (hs.add_const (M.shift j))).div
    (measurable_k_eval hf (M.block j) (he.comp hw) hs)).ennreal_ofReal

/-- The strict-cell transport of `eq:jac` and its composition in `eq:law`.
`quantile_chart` supplies the canonical local charts of `lem:lift`. -/
theorem stopped_transport_of_deps
    (h_quantile_chart : ∀ {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {π : Rep b hn}
        {f : ℝ → ℝ} (hf : Normalized f) (D : LocalBlock π),
      letI : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
      Nonempty (QuantileChart f D) ∧ Subsingleton (QuantileChart f D))
    {d n : ℕ} {b : Reward d n} {hn : 1 ≤ n} {f : ℝ → ℝ}
    (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) :
    Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G) := by
  let : Fact (LogConcaveDensity f) := ⟨hf.1.1⟩
  refine ⟨⟨{
    measurable_U := measurable_success h_quantile_chart hf c G
    T := stoppedMap h_quantile_chart hf c G
    apply_T := fun _ _ => rfl
    ratio_record := output_ratio_record h_quantile_chart hf c G
    image_law := stopped_image_law h_quantile_chart hf c G
    compose_U := stopped_compose_U h_quantile_chart hf c G
    compose_T := ?_ }⟩, stopped_transport_subsingleton hf c G⟩
  intro s t hs ht w
  exact stopped_compose_T h_quantile_chart hf c G s t w _ _

/-- The unique stopped transport on the strict success domains satisfies the image law
of `eq:jac` and composes as used in the proof of `eq:law`. -/
theorem stopped_transport (hf : Normalized f) (c : Cell f b hn) (G : PairGeometry n) :
    Nonempty (Transport hf c G) ∧ Subsingleton (Transport hf c G) :=
  stopped_transport_of_deps quantile_chart hf c G

end
end VarianceBound.Fluctuation
