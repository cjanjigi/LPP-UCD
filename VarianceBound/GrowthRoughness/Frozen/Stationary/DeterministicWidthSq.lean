module

public import VarianceBound.GrowthRoughness.Frozen.Setting.TorusSize
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Width
public import VarianceBound.GrowthRoughness.Frozen.Stationary.DeterministicHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The squared width W̃_L(t)² under the product noise realization in `wt` and
`thm:stat(b)`, from a deterministic initial profile g. -/
noncomputable def deterministicWidthSq {D : ℕ+} {L : TorusSize}
    (g : Sites D (.torus L) → ℝ) (t : ℕ) : (ℕ × Sites D (.torus L) → ℝ) → ℝ :=
  fun z => (width (D := D) (L := L) (deterministicHeight (D := D) (S := .torus L) g t z)) ^ 2

end VarianceBound.GrowthRoughness
