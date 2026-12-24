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

/-- Addition of site displacements on Λ in `rec`. -/
instance sitesAdd (D : ℕ+) (S : Substrate) : Add (Sites D S) :=
  match S with
  | .infinite => inferInstanceAs (Add (Fin (D : ℕ) → ℤ))
  | .torus L => inferInstanceAs (Add (Fin (D : ℕ) → ZMod (L : ℕ)))

end VarianceBound.GrowthRoughness
