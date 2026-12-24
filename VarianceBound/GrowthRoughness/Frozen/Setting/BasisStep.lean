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

/-- The basis displacement eᵢ of Λ in `steps`. -/
def basisStep (D : ℕ+) (S : Substrate) (i : Fin (D : ℕ)) : Sites D S :=
  match S with
  | .infinite => Pi.single i (1 : ℤ)
  | .torus L => Pi.single i (1 : ZMod (L : ℕ))

end VarianceBound.GrowthRoughness
