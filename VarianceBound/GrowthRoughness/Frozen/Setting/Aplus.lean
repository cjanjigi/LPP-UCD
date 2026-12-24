module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
public import VarianceBound.GrowthRoughness.Frozen.Setting.BasisStep

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The oriented step set A₊ = {0, e₁, …, e_D} in `steps`. -/
noncomputable def Aplus (D : ℕ+) (S : Substrate) : Finset (Sites D S) := by
  classical
  exact insert 0 (Finset.univ.image (basisStep D S))

end VarianceBound.GrowthRoughness
