module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height
public import VarianceBound.GrowthRoughness.Proofs.Setting.AplusNonempty

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The profile h_t in `rec` is measurable under the standing measurability assumptions
on the noise coordinates and initial profile. -/
theorem height_measurable_provider {Ω : Type*} [MeasurableSpace Ω] {D : ℕ+} {S : Substrate}
    {η : ℕ × Sites D S → Ω → ℝ} (hη : ∀ i, Measurable (η i))
    {h₀ : Ω → Sites D S → ℝ} (hh₀ : Measurable h₀) (t : ℕ) :
    Measurable (height (D := D) (S := S) η h₀ t) := by
  induction t with
  | zero => exact hh₀
  | succ t ih =>
    -- At each site the recursion adds measurable noise to a finite maximum.
    apply Measurable.of_eval
    intro x
    change Measurable (fun ω => η (t, x) ω + (Aplus D S).sup' (Aplus_nonempty_provider D S)
      (fun a => height (D := D) (S := S) η h₀ t ω (x + a)))
    apply (hη (t, x)).add
    have hmax := Finset.measurable_sup' (s := Aplus D S) (Aplus_nonempty_provider D S)
      (f := fun a ω => height (D := D) (S := S) η h₀ t ω (x + a))
      (fun a _ => (measurable_pi_apply (x + a)).comp ih)
    convert hmax using 1
    funext ω
    exact (Finset.sup'_apply (Aplus_nonempty_provider D S)
      (fun a (v : Ω) => height (D := D) (S := S) η h₀ t v (x + a)) ω).symm

end VarianceBound.GrowthRoughness
