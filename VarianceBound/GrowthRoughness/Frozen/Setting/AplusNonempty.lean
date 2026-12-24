module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesZero
import VarianceBound.GrowthRoughness.Proofs.Setting.AplusNonempty

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The step set A₊ in `steps` contains the stay step, so the maximum in `rec` is nonempty. -/
theorem Aplus_nonempty (D : ℕ+) (S : Substrate) : (Aplus D S).Nonempty :=
by exact VarianceBound.GrowthRoughness.Aplus_nonempty_provider D S

end VarianceBound.GrowthRoughness
