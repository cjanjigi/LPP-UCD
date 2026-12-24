module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The origin of Λ in `steps`. -/
instance sitesZero (D : ℕ+) (S : Substrate) : Zero (Sites D S) :=
  match S with
  | .infinite => inferInstanceAs (Zero (Fin (D : ℕ) → ℤ))
  | .torus L => inferInstanceAs (Zero (Fin (D : ℕ) → ZMod (L : ℕ)))

end VarianceBound.GrowthRoughness
