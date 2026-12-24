module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.Height

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The height h_t under the product noise realization with deterministic starting profile g
in `rec`, used in `wt` and `thm:stat(b)`. -/
noncomputable def deterministicHeight {D : ℕ+} {S : Substrate} (g : Sites D S → ℝ) (t : ℕ) :
    (ℕ × Sites D S → ℝ) → Sites D S → ℝ :=
  height (D := D) (S := S) (fun i z => z i) (fun _ => g) t

end VarianceBound.GrowthRoughness
