module

public import VarianceBound.Fluctuation.Frozen.Setting.Vertex
public import VarianceBound.Fluctuation.Frozen.Setting.G
public import VarianceBound.Fluctuation.Frozen.Setting.VertexZeroLe

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace VarianceBound.Fluctuation

noncomputable section

/-- The point-to-point time G_z = G(0,z) in `G`. -/
noncomputable def Gz {Ω : Type*} {d : ℕ} (ω : (_x : Vertex d) → (_a : Ω) → ℝ) (z : Vertex d) : (_a : Ω) → ℝ :=
  G ω 0 z (Vertex.zero_le z)

end

end VarianceBound.Fluctuation
