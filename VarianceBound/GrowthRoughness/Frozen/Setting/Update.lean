module

public import VarianceBound.GrowthRoughness.Frozen.Setting.SitesAdd
public import VarianceBound.GrowthRoughness.Frozen.Setting.AplusNonempty
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- One update in `rec`, with current profile h and fresh noise layer z. -/
noncomputable def update {D : ℕ+} {S : Substrate} (h z : Sites D S → ℝ) :
    Sites D S → ℝ :=
  fun x => z x + (Aplus D S).sup' (Aplus_nonempty D S) (fun a => h (x + a))

end VarianceBound.GrowthRoughness
