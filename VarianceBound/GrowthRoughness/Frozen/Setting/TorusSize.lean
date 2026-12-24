module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The side length L of Λ_L in `sec:results`, with L ≥ 2. -/
abbrev TorusSize := {L : ℕ // 2 ≤ L}

end VarianceBound.GrowthRoughness
