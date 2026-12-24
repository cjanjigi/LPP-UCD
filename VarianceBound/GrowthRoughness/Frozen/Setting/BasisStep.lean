module

public import VarianceBound.GrowthRoughness.Frozen.Setting.Sites

@[expose] public section

namespace VarianceBound.GrowthRoughness

/-- The basis displacement eᵢ of Λ in `steps`. -/
def basisStep (D : ℕ+) (S : Substrate) (i : Fin (D : ℕ)) : Sites D S :=
  match S with
  | .infinite => Pi.single i (1 : ℤ)
  | .torus L => Pi.single i (1 : ZMod (L : ℕ))

end VarianceBound.GrowthRoughness
