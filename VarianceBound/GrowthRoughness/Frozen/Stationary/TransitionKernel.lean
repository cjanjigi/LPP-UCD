module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Update
public import VarianceBound.GrowthRoughness.Frozen.Stationary.CenterProfile
public import VarianceBound.GrowthRoughness.Frozen.Stationary.LayerLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The transition kernel P in `thm:stat(a)`, by updating with one fresh layer and
subtracting the updated height at the origin. -/
@[no_expose] noncomputable def transitionKernel (D : ℕ+) (L : TorusSize)
    (f : ℝ → ℝ) (hf : LogConcaveDensity f) : Kernel (CenteredProfile D L) (CenteredProfile D L) :=
  (Kernel.id ×ₖ Kernel.const (CenteredProfile D L) (layerLaw D L f hf : Measure _)).map
    (fun p => centerProfile (D := D) (L := L) (update (D := D) (S := .torus L) p.1.val p.2))

end VarianceBound.GrowthRoughness
