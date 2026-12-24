module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.Fluctuation.Frozen.Setting.LogConcaveDensity
public import VarianceBound.GrowthRoughness.Frozen.Stationary.NoiseMarginal

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The single-layer law of (η_t(x))_x used in the transition of `thm:stat(a)`. -/
noncomputable def layerLaw (D : ℕ+) (L : TorusSize) (f : ℝ → ℝ) (hf : LogConcaveDensity f) :
    ProbabilityMeasure (Sites D (.torus L) → ℝ) :=
  letI : NeZero (L : ℕ) := ⟨by have := L.property; omega⟩
  ⟨Measure.pi (fun _ => (noiseMarginal f hf : Measure ℝ)), inferInstance⟩

end VarianceBound.GrowthRoughness
