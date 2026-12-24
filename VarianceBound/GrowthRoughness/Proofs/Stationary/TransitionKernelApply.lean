module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LayerLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Proofs.Stationary.CenteredUpdateMeasurable
import all VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- On a Borel event, P in `thm:stat(a)` assigns the probability that the one-layer
update of h lands in that event modulo constants. -/
theorem transitionKernel_apply_provider {D : ℕ+} {L : TorusSize} {f : ℝ → ℝ} (hf : LogConcaveDensity f)
    (h : CenteredProfile D L) {B : Set (CenteredProfile D L)} (hB : MeasurableSet B) :
    transitionKernel D L f hf h B = (layerLaw D L f hf : Measure _)
      {z | centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) h.val z) ∈ B} := by
  rw [transitionKernel, Kernel.map_apply' _ measurable_centeredUpdate _ hB,
    Kernel.id_prod_apply' _ _ (measurable_centeredUpdate hB), Kernel.const_apply]
  rfl

end VarianceBound.GrowthRoughness
