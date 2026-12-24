module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Paths
import VarianceBound.GrowthRoughness.Proofs.Setting.PathsFinite

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The path maximum in `Hm` is over finitely many length-m paths. -/
theorem paths_finite {D : ℕ+} {S : Substrate} {m : ℕ+} {x : Sites D S} :
    Finite (Paths (D := D) (S := S) m x) :=
by exact VarianceBound.GrowthRoughness.paths_finite_provider (D := D) (S := S) (m := m) (x := x)

end VarianceBound.GrowthRoughness
