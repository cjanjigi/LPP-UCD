module

public import VarianceBound.Fluctuation.Frozen.Results.DensityBound
import VarianceBound.Proof.Lc

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace VarianceBound.Fluctuation

universe u

/-- The polynomial upper bound of `thm:lc` on the density of F. -/
theorem lc :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (hd : 2 ≤ d), ∃ C : ℝ≥0, DensityBound.{u} c d hd C :=
by exact VarianceBound.Fluctuation.lc_provider

end VarianceBound.Fluctuation
