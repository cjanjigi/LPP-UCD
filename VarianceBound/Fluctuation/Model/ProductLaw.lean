module

public import VarianceBound.Common.Lattice
public import VarianceBound.Fluctuation.Frozen.Setting.IIDWeights
public import Mathlib.Probability.HasLaw
public import VarianceBound.Fluctuation.Frozen.Setting.F

@[expose] public section

open MeasureTheory Measure ProbabilityTheory

namespace VarianceBound.Fluctuation

noncomputable section

variable {d m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ}
  {hf : LogConcaveDensity f} {ω : Vertex d → Ω → ℝ}
  {b : Reward d n} {hb : ∃ z, b z ≠ ⊥}

/-- The finite field has its product law and represents the passage time, as in
`sec:condition` and `F-reward`. -/
theorem box_law (hω : IIDWeights P f hf ω) :
    HasLaw (field (n := n) ω) (μ f) P ∧ F ω b hb = Fbox b hb ∘ field ω := by
  -- Restrict the independent field to the finite scored coordinates.
  have hm (x : Site d n) : AEMeasurable (ω x.val) P := (hω.2 x.val).measurable.aemeasurable
  have hi : iIndepFun (fun x : Site d n => ω x.val) P :=
    hω.1.precomp Subtype.val_injective
  constructor
  · refine ⟨AEMeasurable.of_eval hm, ?_⟩
    rw [show field ω = fun a x => ω x.val a from rfl]
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm).1 hi]
    simp only [μ, μf, (hω.2 _).map_eq]
  · -- Each scored sum is the original path weight.
    funext a
    simp only [F, Fbox, Function.comp_apply, pathWeight, field, Path.scoredSite]

/-- The early and late coordinates have the product law in `sec:condition`. -/
theorem cut_law (hm : m ≤ n) :
    (μ f).map (Cut m n hm) = (μ f : Measure (W d m)).prod (tailLaw f hm) := by
  classical
  have : SigmaFinite (μf f) := MeasureTheory.SigmaFinite.withDensity_ofReal f
  let head : {x : Site d n // level x.val < m} ≃ Site d m :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.trans_le hm⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let tail : {x : Site d n // ¬ level x.val < m} ≃
      {x : Site d n // m ≤ level x.val} := Equiv.subtypeEquivRight fun _ => not_lt
  -- First split the finite product, then reindex both coordinate families.
  have hs := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Site d n => μf f) (fun x => level x.val < m)
  have hh := measurePreserving_piCongrLeft (fun _ : Site d m => μf f) head
  have ht := measurePreserving_piCongrLeft
    (fun _ : {x : Site d n // m ≤ level x.val} => μf f) tail
  exact ((hh.prod ht).comp hs).map_eq

end
end VarianceBound.Fluctuation
