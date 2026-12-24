module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- Addition of site displacements on Λ in `rec`. -/
instance sitesAdd (D : ℕ+) (S : Substrate) : Add (Sites D S) :=
  match S with
  | .infinite => inferInstanceAs (Add (Fin (D : ℕ) → ℤ))
  | .torus L => inferInstanceAs (Add (Fin (D : ℕ) → ZMod (L : ℕ)))

end VarianceBound.GrowthRoughness
