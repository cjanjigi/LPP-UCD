module

public import VarianceBound.Fluctuation.Frozen.Results.DecayExponent
public import VarianceBound.Fluctuation.Frozen.Results.HasDensityBound
public import VarianceBound.Fluctuation.Frozen.Results.DensityNormPosFinite
public import VarianceBound.GrowthRoughness.Frozen.Setting.Substrate
public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites
public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
import VarianceBound.GrowthRoughness.Proofs.Setting.PathsFinite

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace VarianceBound.GrowthRoughness

open VarianceBound.Fluctuation

/-- The path maximum in `Hm` is over finitely many length-m paths. -/
theorem paths_finite {D : ℕ+} {S : Substrate} {m : ℕ+} {x : Sites D S} :
    Finite (Paths (D := D) (S := S) m x) :=
by exact VarianceBound.GrowthRoughness.paths_finite_provider (D := D) (S := S) (m := m) (x := x)

end VarianceBound.GrowthRoughness
