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

/-- The admissible substrates for a positive m-step density bound in `thm:density`. -/
def DensityWindow (S : Substrate) (m : ℕ+) : Prop :=
  match S with
  | .infinite => True
  | .torus L => (m : ℕ) ≤ L.val

end VarianceBound.GrowthRoughness
