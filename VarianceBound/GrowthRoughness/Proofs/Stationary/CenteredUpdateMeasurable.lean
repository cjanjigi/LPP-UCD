module

public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Proofs.Setting.AplusNonempty
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenterProfileRegularity

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The centered one-layer update in `thm:stat(a)` is measurable. -/
theorem measurable_centeredUpdate {D : ℕ+} {L : TorusSize} :
    Measurable (fun p : CenteredProfile D L × (Sites D (.torus L) → ℝ) =>
      centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) p.1.val p.2)) := by
  apply measurable_centerProfile.comp
  apply Measurable.of_eval
  intro x
  unfold update
  apply (measurable_pi_apply x).comp measurable_snd |>.add
  have hmax := Finset.measurable_sup' (s := Aplus D (.torus L))
    (Aplus_nonempty_provider D (.torus L))
    (f := fun a (p : CenteredProfile D L × (Sites D (.torus L) → ℝ)) => p.1.val (x + a))
    (fun a _ => (measurable_pi_apply (x + a)).comp (measurable_subtypeVal.comp measurable_fst))
  convert hmax using 1
  funext p
  exact (Finset.sup'_apply (Aplus_nonempty_provider D (.torus L))
    (fun a (q : CenteredProfile D L × (Sites D (.torus L) → ℝ)) => q.1.val (x + a)) p).symm

end VarianceBound.GrowthRoughness
