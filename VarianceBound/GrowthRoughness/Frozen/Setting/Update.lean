module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.AplusNonempty

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- One update in `rec`, with current profile h and fresh noise layer z. -/
noncomputable def update {D : ℕ+} {S : Substrate} (h z : Sites D S → ℝ) :
    Sites D S → ℝ :=
  fun x => z x + (Aplus D S).sup' (Aplus_nonempty D S) (fun a => h (x + a))

end VarianceBound.GrowthRoughness
