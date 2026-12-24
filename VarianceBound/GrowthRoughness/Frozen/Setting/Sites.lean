module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The sites of Λ in dimension D ≥ 1 in `sec:results`. -/
abbrev Sites (D : ℕ+) : Substrate → Type
  | .infinite => Fin (D : ℕ) → ℤ
  | .torus L => Fin (D : ℕ) → ZMod (L : ℕ)

end VarianceBound.GrowthRoughness
