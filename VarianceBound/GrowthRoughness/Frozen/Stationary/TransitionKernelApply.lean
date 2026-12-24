module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.TransitionKernel
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LayerLaw
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
import VarianceBound.GrowthRoughness.Proofs.Stationary.TransitionKernelApply

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- On a Borel event, P in `thm:stat(a)` assigns the probability that the one-layer
update of h lands in that event modulo constants. -/
theorem transitionKernel_apply {D : ℕ+} {L : TorusSize} {f : ℝ → ℝ} (hf : LogConcaveDensity f)
    (h : CenteredProfile D L) {B : Set (CenteredProfile D L)} (hB : MeasurableSet B) :
    transitionKernel D L f hf h B = (layerLaw D L f hf : Measure _)
      {z | centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) h.val z) ∈ B} :=
by exact VarianceBound.GrowthRoughness.transitionKernel_apply_provider hf h hB

end VarianceBound.GrowthRoughness
