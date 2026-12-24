module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Aplus

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The step set A₊ in `steps` contains the stay step, so the maximum in `rec` is nonempty. -/
theorem Aplus_nonempty_provider (D : ℕ+) (S : Substrate) : (Aplus D S).Nonempty := by
  classical
  unfold Aplus
  exact ⟨0, Finset.mem_insert_self ..⟩

end VarianceBound.GrowthRoughness
