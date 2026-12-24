module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.IIDNoise
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight
public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseMarginal
public import VarianceBound.GrowthRoughness.Proofs.Setting.HeightMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

private theorem noiseLaw_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {S : Substrate} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {hf : LogConcaveDensity f} {η : ℕ × Sites D S → Ω → ℝ}
    (hη : IIDNoise (D := D) (S := S) P f hf η) :
    MeasurePreserving (fun ω i => η i ω) P (noiseLaw D S f hf).val := by
  have hmeas i := (hη.2 i).measurable
  refine ⟨Measurable.of_eval hmeas, ?_⟩
  -- Independence determines the law of the entire field from its marginals.
  rw [hη.1.map_fun_eq_infinitePi_map hmeas]
  exact congrArg Measure.infinitePi (funext fun i => (hη.2 i).map_eq)

private theorem height_comp {Ω Ω' : Type*} {D : ℕ+} {S : Substrate}
    (η : ℕ × Sites D S → Ω' → ℝ) (h₀ : Ω' → Sites D S → ℝ) (F : Ω → Ω') (t : ℕ) :
    height (D := D) (S := S) η h₀ t ∘ F =
      height (D := D) (S := S) (fun i => η i ∘ F) (h₀ ∘ F) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext ω
    change update (D := D) (S := S) ((height (D := D) (S := S) η h₀ t ∘ F) ω) _ = _
    rw [ih]
    rfl

/-- The deterministic-start heights in `rec` have the same law for every realization
of the i.i.d. field, including the product realization used in `wt`. -/
theorem deterministicHeight_identDistrib_provider {Ω : Type*} [MeasurableSpace Ω]
    {D : ℕ+} {S : Substrate} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {hf : LogConcaveDensity f} {η : ℕ × Sites D S → Ω → ℝ}
    (hη : IIDNoise (D := D) (S := S) P f hf η) (g : Sites D S → ℝ) (t : ℕ) :
    IdentDistrib (height (D := D) (S := S) η (fun _ => g) t)
      (deterministicHeight (D := D) (S := S) g t) P (noiseLaw D S f hf).val := by
  have hfield := noiseLaw_measurePreserving hη
  have hheight : Measurable (deterministicHeight (D := D) (S := S) g t) :=
    height_measurable_provider (D := D) (S := S) (fun i => measurable_pi_apply i) measurable_const t
  -- Apply the same measurable recursion to the two fields with the same law.
  have hcomp : deterministicHeight (D := D) (S := S) g t ∘ (fun ω i => η i ω) =
      height (D := D) (S := S) η (fun _ => g) t :=
    height_comp (D := D) (S := S) (fun i (z : ℕ × Sites D S → ℝ) => z i)
      (fun _ => g) (fun ω i => η i ω) t
  refine ⟨hcomp ▸ (hheight.comp hfield.measurable).aemeasurable, hheight.aemeasurable, ?_⟩
  rw [← hcomp, ← Measure.map_map hheight hfield.measurable, hfield.map_eq]

end VarianceBound.GrowthRoughness
