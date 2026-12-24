module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus
import VarianceBound.GrowthRoughness.Proofs.Setting.AplusNonempty

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The step set A₊ in `steps` contains the stay step, so the maximum in `rec` is nonempty. -/
theorem Aplus_nonempty (D : ℕ+) (S : Substrate) : (Aplus D S).Nonempty :=
by exact VarianceBound.GrowthRoughness.Aplus_nonempty_provider D S

end VarianceBound.GrowthRoughness
